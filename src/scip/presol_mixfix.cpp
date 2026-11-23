/* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * */
/** @file presol_mixfix.cpp
 *  @brief original-model mixing certificates, before any presolving round
 *
 *  Uses an event-handler initialization callback, never a presolver-array entry.
 *  SPDX-License-Identifier: Apache-2.0
 */
#include "scip/presol_mixfix.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/mixfix_certificate.hpp"
#include "scip/pub_expr.h"
#include "scip/pub_event.h"
#include "scip/scip_event.h"
#include <chrono>
#include <cstring>
#include <exception>
#include <iomanip>
#include <limits>
#include <sstream>
#include <unordered_map>

namespace {
// The data type has a name of its own: a second C++ definition of
// SCIP_EventhdlrData in the program would break the one-definition rule.
struct MixfixData { SCIP_Bool enabled; };
MixfixData *mixfixData(SCIP_EVENTHDLR *eventhdlr) {
   return reinterpret_cast<MixfixData *>(SCIPeventhdlrGetData(eventhdlr));
}
using namespace mixfix;
Q decimal(double value) {
   if (!std::isfinite(value))
      throw Refusal("nonfinite coefficient");
   std::ostringstream stream;
   stream << std::setprecision(15) << value;
   std::string s = stream.str();
   int exponent = 0;
   auto e = s.find_first_of("eE");
   if (e != std::string::npos) {
      const std::string power = s.substr(e + 1);
      size_t k = 0;
      const bool negativepower = !power.empty() && power[0] == '-';
      if (!power.empty() && (power[0] == '+' || power[0] == '-')) ++k;
      if (k == power.size()) throw Refusal("invalid decimal exponent");
      for (; k < power.size(); ++k) {
         if (power[k] < '0' || power[k] > '9' || exponent > 1000)
            throw Refusal("invalid decimal exponent");
         exponent = 10 * exponent + (power[k] - '0');
      }
      if (exponent > 1000) throw Refusal("decimal exponent limit");
      if (negativepower) exponent = -exponent;
      s.resize(e);
   }
   bool negative = false;
   if (!s.empty() && s[0] == '-') {
      negative = true;
      s.erase(s.begin());
   }
   auto dot = s.find('.');
   if (dot != std::string::npos) {
      exponent -= int(s.size() - dot - 1);
      s.erase(dot, 1);
   }
   I n = 0;
   for (char digit : s) {
      if (digit < '0' || digit > '9')
         throw Refusal("invalid decimal reconstruction");
      n = 10 * n + (digit - '0');
   }
   Q result(n);
   while (exponent > 0) {
      result *= 10;
      --exponent;
   }
   while (exponent < 0) {
      result /= 10;
      ++exponent;
   }
   return negative ? Q(-result) : result;
}
struct Expansion {
   Poly ideal, native;
   Q magnitude = 0;
};
class Capture {
   SCIP *scip;
   Budget &budget;
   std::unordered_map<SCIP_VAR *, int> ids;
   std::vector<Q> magnitude;
   Poly add(const Poly &input, const Poly &b) {
      budget.charge(input.size() + b.size());
      Poly a = input;
      for (const auto &t : b)
         a[t.first] += t.second;
      return a;
   }
   Poly scale(const Poly &input, const Q &q) {
      budget.charge(input.size());
      Poly a = input;
      for (auto &t : a) {
         t.second *= q;
         budget.check(t.second);
      }
      return a;
   }
   Poly multiply(const Poly &a, const Poly &b) {
      budget.charge(a.size() * b.size());
      Poly result;
      for (const auto &x : a)
         for (const auto &y : b) {
            Term t = x.first;
            t.insert(t.end(), y.first.begin(), y.first.end());
            if (t.size() > 2)
               throw Refusal("degree exceeds two");
            std::sort(t.begin(), t.end());
            result[t] += x.second * y.second;
         }
      for (const auto &t : result)
         budget.check(t.second);
      if (result.size() > (1 << 18))
         throw Refusal("term limit");
      return result;
   }
   Expansion expression(SCIP_EXPR *expr, int &visits, int depth = 0) {
      budget.charge();
      if (++visits > 4096 || depth > 128)
         throw Refusal("expression work limit");
      const char *name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
      Expansion out;
      if (std::strcmp(name, "var") == 0) {
         auto it = ids.find(SCIPgetVarExprVar(expr));
         if (it == ids.end())
            throw Refusal("foreign variable");
         out.ideal[{it->second}] = 1;
         out.native = out.ideal;
         out.magnitude = magnitude[it->second];
      } else if (std::strcmp(name, "val") == 0) {
         double v = SCIPgetValueExprValue(expr);
         out.ideal[{}] = decimal(v);
         out.native[{}] = Q(v);
         out.magnitude = absq(Q(v));
      } else if (std::strcmp(name, "sum") == 0) {
         double c = SCIPgetConstantExprSum(expr);
         out.ideal[{}] = decimal(c);
         out.native[{}] = Q(c);
         out.magnitude = absq(Q(c));
         for (int j = 0; j < SCIPexprGetNChildren(expr); ++j) {
            auto child = expression(SCIPexprGetChildren(expr)[j], visits, depth + 1);
            double a = SCIPgetCoefsExprSum(expr)[j];
            out.ideal = add(out.ideal, scale(child.ideal, decimal(a)));
            out.native = add(out.native, scale(child.native, Q(a)));
            out.magnitude += absq(Q(a)) * child.magnitude;
         }
      } else if (std::strcmp(name, "prod") == 0) {
         double a = SCIPgetCoefExprProduct(expr);
         out.ideal[{}] = decimal(a);
         out.native[{}] = Q(a);
         out.magnitude = absq(Q(a));
         for (int j = 0; j < SCIPexprGetNChildren(expr); ++j) {
            auto child = expression(SCIPexprGetChildren(expr)[j], visits, depth + 1);
            out.ideal = multiply(out.ideal, child.ideal);
            out.native = multiply(out.native, child.native);
            out.magnitude *= child.magnitude;
         }
      } else
         throw Refusal("unsupported original expression");
      budget.check(out.magnitude);
      if (out.magnitude > decimal(1e100))
         throw Refusal("evaluation magnitude limit");
      return out;
   }
   void row(Problem &p, const Expansion &input, double lhs, double rhs, int visits) {
      budget.charge(3 * (input.ideal.size() + input.native.size()));
      Expansion expansion = input;
      Row r;
      r.haslower = !SCIPisInfinity(scip, -lhs);
      r.hasupper = !SCIPisInfinity(scip, rhs);
      if (r.haslower)
         r.lower = decimal(lhs);
      if (r.hasupper)
         r.upper = decimal(rhs);
      Q diff = 0, scalevalue = 1;
      if (r.haslower)
         scalevalue = maxq(scalevalue, absq(Q(lhs)));
      if (r.hasupper)
         scalevalue = maxq(scalevalue, absq(Q(rhs)));
      Q termmajorant = 0;
      std::set<Term> terms;
      for (const auto &t : expansion.ideal)
         terms.insert(t.first);
      for (const auto &t : expansion.native)
         terms.insert(t.first);
      for (const auto &t : terms) {
         budget.charge();
         Q bound = 1;
         for (int j : t)
            bound *= magnitude[j];
         Q native = expansion.native[t], ideal = expansion.ideal[t];
         diff += absq(native - ideal) * bound;
         termmajorant += Q(t.size()) * absq(native) * bound;
      }
      scalevalue = maxq(scalevalue, termmajorant);
      Q tau = Q(SCIPfeastol(scip)) + Q(1) / 1000000000000LL;
      Q count = 32 * visits;
      Q rounding = count / (Q(I(1) << 53) - count) * maxq(Q(1), expansion.magnitude) + Q(1) / 1000000000000LL;
      if (rounding > tau * scalevalue)
         throw Refusal("uncertified evaluator error");
      Q sideerror = 0;
      if (r.haslower)
         sideerror = maxq(sideerror, absq(Q(lhs) - r.lower));
      if (r.hasupper)
         sideerror = maxq(sideerror, absq(Q(rhs) - r.upper));
      r.error = (tau * scalevalue + rounding) / (1 - tau) + diff + sideerror + Q(SCIPepsilon(scip));
      for (const auto &t : expansion.ideal)
         if (t.second != 0)
            r.terms.insert(t);
      p.rows.push_back(r);
   }

 public:
   Capture(SCIP *s, Budget &b) : scip(s), budget(b) {}
   Problem run() {
      if (std::numeric_limits<double>::digits != 53 || std::numeric_limits<double>::radix != 2)
         throw Refusal("unsupported floating-point format");
      Problem p;
      int n = SCIPgetNOrigVars(scip), m = SCIPgetNOrigConss(scip);
      if (n > 32768 || m > 32768)
         throw Refusal("model work limit");
      SCIP_VAR **vars = SCIPgetOrigVars(scip);
      bool discrete = false;
      budget.charge(2 * n + m);
      for (int j = 0; j < n; ++j) {
         ids[vars[j]] = j;
         discrete |= SCIPvarGetType(vars[j]) != SCIP_VARTYPE_CONTINUOUS;
      }
      if (!discrete)
         throw Refusal("no discrete columns");
      Q tau = Q(SCIPfeastol(scip)) + Q(1) / 1000000000000LL;
      if (tau <= 0 || tau >= Q(1) / 4)
         throw Refusal("unsupported feasibility tolerance");
      p.delta = tau / (1 - tau) + Q(1) / 1000000000000LL;
      for (int j = 0; j < n; ++j) {
         double lo = SCIPvarGetLbOriginal(vars[j]), hi = SCIPvarGetUbOriginal(vars[j]);
         if (!std::isfinite(lo) || !std::isfinite(hi) || SCIPisInfinity(scip, -lo) ||
             SCIPisInfinity(scip, hi))
            throw Refusal("unbounded declared box");
         p.lower.push_back(Q(lo));
         p.upper.push_back(Q(hi));
         Q a = Q(lo) - tau * maxq(Q(1), absq(Q(lo))) / (1 - tau) - Q(1) / 1000000000000LL;
         Q b = Q(hi) + tau * maxq(Q(1), absq(Q(hi))) / (1 - tau) + Q(1) / 1000000000000LL;
         p.boxlower.push_back(a);
         p.boxupper.push_back(b);
         magnitude.push_back(maxq(absq(a), absq(b)));
         if (SCIPvarGetType(vars[j]) == SCIP_VARTYPE_BINARY ||
             (SCIPvarGetType(vars[j]) == SCIP_VARTYPE_INTEGER && lo == 0 && hi == 1))
            p.binary.insert(j);
      }
      SCIP_CONS **conss = SCIPgetOrigConss(scip);
      for (int i = 0; i < m; ++i) {
         SCIP_CONS *cons = conss[i];
         if (!SCIPconsIsChecked(cons) || SCIPconsIsLocal(cons) || SCIPconsIsModifiable(cons))
            throw Refusal("original premise is unchecked, local, or modifiable");
         const char *name = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
         if (std::strcmp(name, "linear") == 0) {
            Expansion ex;
            int count = SCIPgetNVarsLinear(scip, cons);
            auto vs = SCIPgetVarsLinear(scip, cons);
            auto as = SCIPgetValsLinear(scip, cons);
            std::set<int> seen;
            budget.charge(count);
            for (int k = 0; k < count; ++k) {
               auto it = ids.find(vs[k]);
               if (it == ids.end() || !seen.insert(it->second).second)
                  throw Refusal("repeated or foreign linear column");
               int j = it->second;
               ex.ideal[{j}] = decimal(as[k]);
               ex.native[{j}] = Q(as[k]);
               ex.magnitude += absq(Q(as[k])) * magnitude[j];
            }
            row(p, ex, SCIPgetLhsLinear(scip, cons), SCIPgetRhsLinear(scip, cons), 2 * count + 1);
         } else if (std::strcmp(name, "nonlinear") == 0) {
            int visits = 0;
            auto ex = expression(SCIPgetExprNonlinear(cons), visits);
            row(p, ex, SCIPgetLhsNonlinear(cons), SCIPgetRhsNonlinear(cons), visits);
         } else
            throw Refusal("unsupported original constraint handler");
      }
      return p;
   }
};
bool installCap(SCIP *scip, SCIP_VAR *original, const Q &cap, SCIP_VAR *&target, double &value) {
   target = nullptr;
   if (SCIPgetTransformedVar(scip, original, &target) != SCIP_OKAY || target == nullptr ||
       SCIPvarGetTransVar(original) != target ||
       (SCIPvarGetStatus(target) != SCIP_VARSTATUS_LOOSE && SCIPvarGetStatus(target) != SCIP_VARSTATUS_COLUMN) ||
       SCIPvarGetType(target) != SCIP_VARTYPE_CONTINUOUS) return false;
   value = cap.convert_to<double>();
   if (!std::isfinite(value)) return false;
   if (Q(value) < cap) value = std::nextafter(value, INFINITY);
   if (!std::isfinite(value) || Q(value) < cap) return false;
   double lower = SCIPvarGetLbGlobal(target);
   return std::isfinite(value) && value > lower && !SCIPisEQ(scip, lower, value) &&
          !SCIPisFeasEQ(scip, lower, value) &&
          value < SCIPvarGetUbGlobal(target);
}
/** Intern long exact numbers without changing any certificate arithmetic. */
std::string compactAudit(const std::string& text, Budget& budget)
{
   std::map<std::string, size_t> ids;
   std::vector<std::string> values;
   std::ostringstream body;
   auto digit = [](char c) { return c >= '0' && c <= '9'; };
   for (size_t i = 0; i < text.size();)
   {
      if (!digit(text[i]) && !(text[i] == '-' && i + 1 < text.size() && digit(text[i + 1])))
      {
         body << text[i++];
         continue;
      }
      size_t begin = i++;
      while (i < text.size() && digit(text[i])) ++i;
      if (i + 1 < text.size() && text[i] == '/' && digit(text[i + 1]))
      {
         ++i;
         while (i < text.size() && digit(text[i])) ++i;
      }
      std::string value = text.substr(begin, i - begin);
      if (value.size() <= 32)
         body << value;
      else
      {
         budget.charge();
         auto entry = ids.emplace(value, values.size());
         if (entry.second) values.push_back(value);
         body << '@' << entry.first->second;
      }
   }
   std::ostringstream header;
   header << "mixfix exact certificate\n";
   for (size_t i = 0; i < values.size(); ++i)
      header << "rational id=" << i << " value=" << values[i] << "\n";
   return header.str() + body.str();
}

SCIP_DECL_EVENTFREE(freeMixfix) {
   delete mixfixData(eventhdlr);
   SCIPeventhdlrSetData(eventhdlr, nullptr);
   return SCIP_OKAY;
}
SCIP_DECL_EVENTEXEC(eventMixfix) { return SCIP_OKAY; }
SCIP_DECL_EVENTINIT(initMixfix) {
   // Reoptimization initializes plugins again after clearing the solution
   // store, so the stored-solution guard below cannot see earlier solutions.
   if (!mixfixData(eventhdlr)->enabled || SCIPgetSubscipDepth(scip) > 0 || SCIPisExact(scip) ||
       SCIPisReoptEnabled(scip))
      return SCIP_OKAY;
   const auto start = std::chrono::steady_clock::now();
   bool applicable = false, acted = false;
   try {
      Budget budget;
      SCIP_Real limit = 0;
      SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &limit));
      if (limit < 1e8) {
         double left = std::max(0.0, limit - SCIPgetSolvingTime(scip));
         budget.deadline = start + std::chrono::duration_cast<std::chrono::steady_clock::duration>(
                                       std::chrono::duration<double>(left));
      }
      Capture capture(scip, budget);
      Problem p = capture.run();
      Result proof = Certifier(p, budget).run();
      applicable = !proof.caps.empty() || proof.infeasible;
      if (proof.infeasible) {
         std::ostringstream names;
         for (int j : proof.auditcolumns) {
            SCIP_VAR *var = SCIPgetOrigVars(scip)[j];
            names << "column id=" << j << " name=" << std::quoted(SCIPvarGetName(var))
                  << " type=" << (p.binary.count(j) ? "binary" :
                     SCIPvarGetType(var) == SCIP_VARTYPE_CONTINUOUS ? "continuous" : "integer") << "\n";
         }
         for (int i : proof.auditrows)
            names << "row id=" << i << " name=" << std::quoted(SCIPconsGetName(SCIPgetOrigConss(scip)[i])) << "\n";
         const std::string audit = names.str() + compactAudit(proof.audit, budget);
         const double capacity = proof.capacity.convert_to<double>();
         const double demand = proof.demand.convert_to<double>();
         // An infeasibility proof refuses whenever SCIP holds a solution: one
         // supplied by the user, or kept from an earlier solve of this problem.
         // Nothing between this test and the added row can store a solution.
         if (SCIPgetNSols(scip) > 0)
            throw Refusal("stored solution");
         SCIP_CONS *contradiction = nullptr;
         SCIP_CALL(SCIPcreateConsBasicLinear(scip, &contradiction, "mixfix-certificate", 0,
                                            nullptr, nullptr, 1.0, SCIPinfinity(scip)));
         SCIP_CALL(SCIPaddCons(scip, contradiction));
         SCIP_CALL(SCIPreleaseCons(scip, &contradiction));
         acted = true;
         SCIPinfoMessage(scip, nullptr, "mixfix summary capacity=%.17g demand=%.17g total_records=%d\n",
                         capacity, demand,
                         proof.records);
         SCIPinfoMessage(scip, nullptr, "%s", audit.c_str());
      } else
         for (const auto &cap : proof.caps) {
            SCIP_VAR *original = SCIPgetOrigVars(scip)[cap.first];
            SCIP_VAR *target = nullptr;
            double value = 0;
            if (!installCap(scip, original, cap.second, target, value)) continue;
            SCIP_Bool infeasible = FALSE, tightened = FALSE;
            SCIP_CALL(SCIPtightenVarUb(scip, target, value, FALSE, &infeasible, &tightened));
            if (infeasible)
               throw Refusal("installation conflict without network proof");
            if (tightened) acted = true;
         }
   } catch (const std::exception &reason) {
      SCIPdebugMsg(scip, "mixfix refused: %s\n", reason.what());
   }
   double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
   SCIPinfoMessage(scip, nullptr, "[feature] name=mixfix applicable=%d acted=%d seconds=%.9f\n",
                   int(applicable), int(acted), seconds);
   return SCIP_OKAY;
}
} // namespace
SCIP_RETCODE SCIPincludePresolMixfix(SCIP *scip) {
   SCIP_EVENTHDLR *handler = nullptr;
   auto data = new MixfixData{FALSE};
   SCIP_CALL(SCIPincludeEventhdlrBasic(scip, &handler, "mixfix",
      "original-space mixing certificates before presolving", eventMixfix,
      reinterpret_cast<SCIP_EVENTHDLRDATA *>(data)));
   SCIP_CALL(SCIPsetEventhdlrFree(scip, handler, freeMixfix));
   SCIP_CALL(SCIPsetEventhdlrInit(scip, handler, initMixfix));
   SCIP_CALL(SCIPaddBoolParam(scip, "presolving/mixfix/enabled",
      "certify mixing delivery bounds and network infeasibility", &data->enabled,
      FALSE, FALSE, nullptr, nullptr));
   return SCIP_OKAY;
}
