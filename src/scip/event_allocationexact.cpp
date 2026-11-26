/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */

/**@file   event_allocationexact.cpp
 * @brief  exact optimum of private quadratic allocation models by a search over the openings
 *
 * The class, read exactly from the stored original model (all coefficients are binary64 numbers, read as
 * rationals):
 *
 * - minimization with objective scale 1;
 * - exactly one nonlinear constraint, sum_e q_e x_e^2 - k t + c <= r with q_e > 0, k > 0 and no other term: the cost
 *   epigraph of carrier t, a continuous variable with objective coefficient p > 0, no finite upper bound and no
 *   other occurrence;
 * - every flow x_e occurs in the epigraph only as its square, has objective coefficient 0, lower bound at least 0,
 *   and lies in exactly one demand row sum_e a_e x_e = d_j (a_e, d_j > 0, flows only) and in exactly one link row
 *   alpha_e x_e - beta_e y_i <= 0 (alpha_e, beta_e > 0) with a binary opening y_i, and in no other row;
 * - every other row contains openings only (it is checked at the witness, not used in the bound);
 * - every other variable is fixed and occurs nowhere (an objective constant);
 * - every row is checked and not modifiable, and every opening is an explicit integer variable;
 * - every arc can carry its whole demand: a_e u_e >= d_j with u_e = min(beta_e / alpha_e, own upper bound).
 *
 * At an exactly feasible point with openings b the closed arcs carry no flow, t >= (sum_e q_e x_e^2 + c - r) / k,
 * and each customer's flows minimize sum_e (p q_e / k) x_e^2 over sum_e a_e x_e = d_j no better than
 * d_j^2 / S_j(b), S_j(b) = sum_e a_e^2 k / (p q_e) over the open arcs (Cauchy-Schwarz). So the objective is at
 * least the master value g(b) of allocation_exact.hpp, and the exact search proves m <= g(b) for every b.
 *
 * The witness opens the search's best vector; each customer splits its demand in proportion to a_e / q_e, all
 * arcs but the largest take the binary64 rounding of their share and the largest takes the exact remainder, so
 * the balance holds exactly; the carrier takes the smallest binary64 number at least its least value. Every
 * stored row, bound and integrality requirement is checked exactly at this rational point, and its exact
 * objective v must satisfy m <= v <= m + epsilon. Its binary64 rounding must pass SCIP's check of the original
 * model, and m is published only through the shared guard of optimum_publication.h.
 */

#include "scip/event_allocationexact.h"
#include "scip/allocation_exact.hpp"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "scip/optimum_publication.h"
#include "scip/pub_cons.h"
#include "scip/pub_event.h"
#include "scip/pub_expr.h"
#include "scip/pub_var.h"
#include "scip/struct_event.h"
#include <chrono>
#include <map>
#include <string>
#include <unordered_map>
#include <utility>

namespace
{
using namespace allocationexact;
using Clock = std::chrono::steady_clock;

/** Terms of degree at most two: key (-1, -1) is the constant, (-1, i) a linear term, (i, j) with i <= j a
 *  product. */
using Key = std::pair<int, int>;
using Poly = std::map<Key, Q>;

/** Expression nodes visited while parsing, per original variable: the .nl reader writes four nodes per square
 *  ((c x) x). The cap keeps the gate linear in the model size. */
constexpr long long VISITS_PER_VAR = 8;
/** Expression levels parsed, the root included; the .nl reader writes squfl's epigraph four levels deep. */
constexpr int MAX_DEPTH = 64;
/** Share of the remaining time limit the search may use. */
constexpr double TIME_SHARE = 0.5;

struct State
{
   SCIP_Bool enabled = FALSE;
   bool attempted = false;
};

struct Arc
{
   int flow = -1;                           /**< original variable index */
   int opening = -1;                        /**< opening index */
   Q a = 0, cost = 0;                       /**< demand weight a_e and effective square coefficient p q_e / k */
};

struct Block
{
   Q demand = 0;
   std::vector<Arc> arcs;
};

struct Plan
{
   std::vector<SCIP_VAR*> vars;             /**< original variables */
   std::vector<int> openings;               /**< original index of each opening */
   std::vector<Block> blocks;
   int carrier = -1;
   Q carrierScale = 0;                      /**< k */
   Poly cost;                               /**< the epigraph's terms, carrier included */
   Q costRhs = 0;                           /**< r */
   std::vector<std::pair<int, Q>> fixed;    /**< fixed variables and their values */
   Master master;
};

Q number(double value)
{
   need(std::isfinite(value), "nonfinite coefficient");
   return Q(value);
}

Poly multiply(const Poly& left, const Poly& right)
{
   Poly result;
   for( const auto& l : left )
      for( const auto& r : right )
      {
         std::vector<int> idx;
         for( int i : {l.first.first, l.first.second, r.first.first, r.first.second} )
            if( i >= 0 )
               idx.push_back(i);
         need(idx.size() <= 2, "degree");
         std::sort(idx.begin(), idx.end());
         // The class has squares only; refusing a cross product at once keeps expansions small.
         need(idx.size() < 2 || idx[0] == idx[1], "epigraph product term");
         Key key = idx.empty() ? Key(-1, -1) : idx.size() == 1 ? Key(-1, idx[0]) : Key(idx[0], idx[1]);
         result[key] += l.second * r.second;
      }
   return result;
}

Poly parse(SCIP* scip, SCIP_EXPR* expr, const std::unordered_map<SCIP_VAR*, int>& index, long long& visits,
   int depth = 0)
{
   need(--visits >= 0, "expression size");
   need(depth < MAX_DEPTH, "expression depth");
   Poly poly;
   if( SCIPisExprVar(scip, expr) )
   {
      auto it = index.find(SCIPgetVarExprVar(expr));
      need(it != index.end(), "unknown variable");
      poly[Key(-1, it->second)] = 1;
   }
   else if( SCIPisExprValue(scip, expr) )
      poly[Key(-1, -1)] = number(SCIPgetValueExprValue(expr));
   else if( SCIPisExprSum(scip, expr) )
   {
      poly[Key(-1, -1)] = number(SCIPgetConstantExprSum(expr));
      SCIP_Real* coefs = SCIPgetCoefsExprSum(expr);
      for( int c = 0; c < SCIPexprGetNChildren(expr); ++c )
      {
         const Q coef = number(coefs[c]);
         for( const auto& term : parse(scip, SCIPexprGetChildren(expr)[c], index, visits, depth + 1) )
            poly[term.first] += coef * term.second;
      }
   }
   else if( SCIPisExprProduct(scip, expr) )
   {
      poly[Key(-1, -1)] = number(SCIPgetCoefExprProduct(expr));
      for( int c = 0; c < SCIPexprGetNChildren(expr); ++c )
         poly = multiply(poly, parse(scip, SCIPexprGetChildren(expr)[c], index, visits, depth + 1));
   }
   else if( SCIPisExprPower(scip, expr) && SCIPgetExponentExprPow(expr) == 2.0 )
   {
      Poly base = parse(scip, SCIPexprGetChildren(expr)[0], index, visits, depth + 1);
      poly = multiply(base, base);
   }
   else
      throw Refuse("expression type");
   for( auto it = poly.begin(); it != poly.end(); )
      it = it->second == 0 ? poly.erase(it) : std::next(it);
   return poly;
}

Q evaluate(const Poly& poly, const std::vector<Q>& point)
{
   Q total = 0;
   for( const auto& term : poly )
   {
      Q value = term.second;
      if( term.first.first >= 0 )
         value *= point[term.first.first];
      if( term.first.second >= 0 )
         value *= point[term.first.second];
      total += value;
   }
   return total;
}

/** An opening: an explicit integer variable in [0, 1]. SCIP need not enforce the integrality of an implied integral
 *  variable, so the proof's binary split would not cover all of its feasible points. */
bool binaryVar(SCIP_VAR* var)
{
   return (SCIPvarGetType(var) == SCIP_VARTYPE_BINARY || SCIPvarGetType(var) == SCIP_VARTYPE_INTEGER)
      && !SCIPvarIsImpliedIntegral(var) && SCIPvarGetLbOriginal(var) >= 0.0 && SCIPvarGetUbOriginal(var) <= 1.0;
}

bool continuousVar(SCIP_VAR* var)
{
   return SCIPvarGetType(var) == SCIP_VARTYPE_CONTINUOUS && !SCIPvarIsImpliedIntegral(var);
}

/** Reads the class from the stored original model; any departure refuses. */
Plan capture(SCIP* scip)
{
   need(SCIPgetObjsense(scip) == SCIP_OBJSENSE_MINIMIZE, "objective sense");
   need(SCIPgetOrigObjscale(scip) == 1.0, "objective scale");
   SCIP_CONSHDLR* linear = SCIPfindConshdlr(scip, "linear");
   SCIP_CONSHDLR* nonlinear = SCIPfindConshdlr(scip, "nonlinear");
   const int nconss = SCIPgetNOrigConss(scip);
   SCIP_CONS** conss = SCIPgetOrigConss(scip);
   // Necessary counts, checked before any expression is read: the epigraph, a demand balance and a link; the
   // carrier, a flow and an opening.
   need(nconss >= 3, "row count");
   need(SCIPgetNOrigVars(scip) >= 3, "variable count");
   SCIP_CONS* epigraph = nullptr;
   for( int c = 0; c < nconss; ++c )
   {
      SCIP_CONSHDLR* handler = SCIPconsGetHdlr(conss[c]);
      need(handler == linear || handler == nonlinear, "constraint type");
      // Every row is a premise of the certificate; SCIP's check of a solution skips unchecked rows, and a
      // modifiable row may change.
      need(SCIPconsIsChecked(conss[c]), "unchecked row");
      need(!SCIPconsIsModifiable(conss[c]), "modifiable row");
      if( handler == nonlinear )
      {
         need(epigraph == nullptr, "several nonlinear constraints");
         epigraph = conss[c];
      }
   }
   need(epigraph != nullptr, "no nonlinear constraint");

   Plan plan;
   const int nvars = SCIPgetNOrigVars(scip);
   plan.vars.assign(SCIPgetOrigVars(scip), SCIPgetOrigVars(scip) + nvars);
   std::unordered_map<SCIP_VAR*, int> index;
   for( int v = 0; v < nvars; ++v )
      index[plan.vars[v]] = v;
   std::vector<bool> used(nvars, false);

   // The cost epigraph.
   need(SCIPisInfinity(scip, -SCIPgetLhsNonlinear(epigraph)), "epigraph left side");
   need(!SCIPisInfinity(scip, SCIPgetRhsNonlinear(epigraph)), "epigraph right side");
   long long visits = VISITS_PER_VAR * nvars + 16;
   plan.cost = parse(scip, SCIPgetExprNonlinear(epigraph), index, visits);
   plan.costRhs = number(SCIPgetRhsNonlinear(epigraph));
   std::vector<Q> square(nvars, 0);
   Q constant = 0;
   for( const auto& term : plan.cost )
   {
      const Key& key = term.first;
      if( key.second < 0 )
         constant = term.second;
      else if( key.first < 0 )
      {
         need(plan.carrier < 0 && term.second < 0, "epigraph linear term");
         plan.carrier = key.second;
         plan.carrierScale = -term.second;
      }
      else
      {
         need(key.first == key.second && term.second > 0, "epigraph product term");
         square[key.first] = term.second;
      }
      for( int i : {key.first, key.second} )
         if( i >= 0 )
            used[i] = true;
   }
   need(plan.carrier >= 0, "no carrier");
   SCIP_VAR* carrier = plan.vars[plan.carrier];
   need(square[plan.carrier] == 0, "carrier squared");
   need(continuousVar(carrier), "carrier type");
   need(SCIPisInfinity(scip, SCIPvarGetUbOriginal(carrier)), "carrier upper bound");
   const Q price = number(SCIPvarGetObj(carrier));
   need(price > 0, "carrier price");

   // Rows with flows: demand balances and links.
   std::vector<int> demandRow(nvars, -1), linkOpening(nvars, -1);
   std::vector<Q> linkCap(nvars, 0);
   std::vector<int> openingOf(nvars, -1);
   std::vector<SCIP_CONS*> demandRows, openingRows;
   std::vector<int> seen(nvars, -1);
   for( int c = 0; c < nconss; ++c )
   {
      if( conss[c] == epigraph )
         continue;
      SCIP_CONS* row = conss[c];
      const int n = SCIPgetNVarsLinear(scip, row);
      SCIP_VAR** rowvars = SCIPgetVarsLinear(scip, row);
      SCIP_Real* vals = SCIPgetValsLinear(scip, row);
      int flows = 0, flow = -1, other = -1;
      for( int k = 0; k < n; ++k )
      {
         auto it = index.find(rowvars[k]);
         need(it != index.end(), "unknown variable");
         need(seen[it->second] != c, "repeated variable");
         seen[it->second] = c;
         need(vals[k] != 0.0, "zero coefficient");
         used[it->second] = true;
         if( square[it->second] > 0 )
         {
            ++flows;
            flow = it->second;
         }
         else
            other = it->second;
      }
      const SCIP_Real lhs = SCIPgetLhsLinear(scip, row), rhs = SCIPgetRhsLinear(scip, row);
      if( flows == 0 )
      {
         openingRows.push_back(row);
         continue;
      }
      if( flows == n )
      {
         // A demand balance sum_e a_e x_e = d with a_e and d of one sign.
         need(lhs == rhs && std::isfinite(rhs) && !SCIPisInfinity(scip, std::fabs(rhs)) && rhs != 0.0,
            "demand row");
         const double sign = rhs > 0 ? 1.0 : -1.0;
         for( int k = 0; k < n; ++k )
         {
            need(sign * vals[k] > 0, "demand coefficient sign");
            const int e = index[rowvars[k]];
            need(demandRow[e] < 0, "flow in two demand rows");
            demandRow[e] = int(demandRows.size());
         }
         demandRows.push_back(row);
         continue;
      }
      // A link alpha x - beta y <= 0, possibly stored as beta y - alpha x >= 0.
      need(n == 2 && flows == 1 && other >= 0, "flow row");
      const int fk = rowvars[0] == plan.vars[flow] ? 0 : 1;
      double alpha, beta;
      if( SCIPisInfinity(scip, -lhs) && rhs == 0.0 )
      {
         alpha = vals[fk];
         beta = -vals[1 - fk];
      }
      else if( SCIPisInfinity(scip, rhs) && lhs == 0.0 )
      {
         alpha = -vals[fk];
         beta = vals[1 - fk];
      }
      else
         throw Refuse("link row");
      need(alpha > 0 && beta > 0, "link coefficient sign");
      need(linkOpening[flow] < 0, "flow in two links");
      SCIP_VAR* y = plan.vars[other];
      need(binaryVar(y), "opening type");
      if( openingOf[other] < 0 )
      {
         // Checked here so that a wide model is refused for its openings before the dense data is built.
         need(int(plan.openings.size()) < MAX_OPENINGS, "opening count");
         openingOf[other] = int(plan.openings.size());
         plan.openings.push_back(other);
      }
      linkOpening[flow] = openingOf[other];
      linkCap[flow] = number(beta) / number(alpha);
   }
   need(!plan.openings.empty(), "no opening");
   // Every other row contains openings only.
   for( SCIP_CONS* row : openingRows )
   {
      SCIP_VAR** rowvars = SCIPgetVarsLinear(scip, row);
      for( int k = 0; k < SCIPgetNVarsLinear(scip, row); ++k )
         need(openingOf[index[rowvars[k]]] >= 0, "row outside the class");
   }

   // Variables: flows, openings, the carrier and fixed objective constants.
   Q fixedObjective = 0;
   for( int v = 0; v < nvars; ++v )
   {
      SCIP_VAR* var = plan.vars[v];
      if( v == plan.carrier || openingOf[v] >= 0 )
         continue;
      if( square[v] > 0 )
      {
         need(continuousVar(var), "flow type");
         need(SCIPvarGetObj(var) == 0.0, "flow objective");
         need(SCIPvarGetLbOriginal(var) >= 0.0, "flow lower bound");
         need(demandRow[v] >= 0 && linkOpening[v] >= 0, "flow outside a demand row or link");
         continue;
      }
      const double lb = SCIPvarGetLbOriginal(var), ub = SCIPvarGetUbOriginal(var);
      need(!used[v] && lb == ub && !SCIPisInfinity(scip, std::fabs(lb)), "variable outside the class");
      plan.fixed.emplace_back(v, number(lb));
      fixedObjective += number(SCIPvarGetObj(var)) * number(lb);
   }
   for( int i : plan.openings )
      need(square[i] == 0 && demandRow[i] < 0, "opening outside its role");

   // Blocks and the master problem.
   const int F = int(plan.openings.size()), J = int(demandRows.size());
   need((long long)F * J <= MAX_ENTRIES, "dense data size");
   plan.master.fees.resize(F);
   for( int i = 0; i < F; ++i )
      plan.master.fees[i] = number(SCIPvarGetObj(plan.vars[plan.openings[i]]));
   plan.master.w.assign(J, std::vector<Q>(F, Q(0)));
   plan.blocks.resize(J);
   for( int j = 0; j < J; ++j )
   {
      SCIP_CONS* row = demandRows[j];
      SCIP_VAR** rowvars = SCIPgetVarsLinear(scip, row);
      SCIP_Real* vals = SCIPgetValsLinear(scip, row);
      const Q rhs = number(SCIPgetRhsLinear(scip, row));
      const Q sign = rhs > 0 ? 1 : -1;
      Block& block = plan.blocks[j];
      block.demand = sign * rhs;
      for( int k = 0; k < SCIPgetNVarsLinear(scip, row); ++k )
      {
         Arc arc;
         arc.flow = index[rowvars[k]];
         arc.opening = linkOpening[arc.flow];
         arc.a = sign * number(vals[k]);
         arc.cost = price * square[arc.flow] / plan.carrierScale;
         Q cap = linkCap[arc.flow];
         const double ub = SCIPvarGetUbOriginal(plan.vars[arc.flow]);
         if( !SCIPisInfinity(scip, ub) )
            cap = std::min(cap, number(ub));
         need(arc.a * cap >= block.demand, "an arc cannot carry its whole demand");
         plan.master.w[j][arc.opening] += arc.a * arc.a / arc.cost;
         block.arcs.push_back(arc);
      }
      plan.master.demand2.push_back(block.demand * block.demand);
   }
   // p t >= (p / k) (sum_e q_e x_e^2 + c - r).
   plan.master.constant = number(SCIPgetOrigObjoffset(scip)) + fixedObjective
      + price * (constant - plan.costRhs) / plan.carrierScale;
   return plan;
}

/** The rational witness at the openings of the search, checked exactly; returns its exact objective. */
Q witness(SCIP* scip, const Plan& plan, const std::vector<int>& opened, std::vector<Q>& point)
{
   const int nvars = int(plan.vars.size());
   point.assign(nvars, Q(0));
   std::vector<char> open(plan.openings.size(), 0);
   for( int i : opened )
      open[i] = 1;
   for( size_t i = 0; i < plan.openings.size(); ++i )
      point[plan.openings[i]] = open[i] ? 1 : 0;
   for( const Block& block : plan.blocks )
   {
      std::vector<const Arc*> arcs;
      Q total = 0;
      for( const Arc& arc : block.arcs )
         if( open[arc.opening] )
         {
            arcs.push_back(&arc);
            total += arc.a * arc.a / arc.cost;
         }
      need(!arcs.empty() && total > 0, "closed block");
      std::vector<Q> share(arcs.size());
      size_t last = 0;
      for( size_t e = 0; e < arcs.size(); ++e )
      {
         share[e] = block.demand * arcs[e]->a / (arcs[e]->cost * total);
         if( share[e] > share[last] )
            last = e;
      }
      Q rest = block.demand;
      for( size_t e = 0; e < arcs.size(); ++e )
         if( e != last )
         {
            point[arcs[e]->flow] = Q(share[e].convert_to<double>());
            rest -= arcs[e]->a * point[arcs[e]->flow];
         }
      point[arcs[last]->flow] = rest / arcs[last]->a;
   }
   for( const auto& fix : plan.fixed )
      point[fix.first] = fix.second;
   // The carrier: the smallest binary64 number at least (sum_e q_e x_e^2 + c - r) / k.
   point[plan.carrier] = 0;
   const Q least = (evaluate(plan.cost, point) - plan.costRhs) / plan.carrierScale;
   point[plan.carrier] = Q(up(least));

   // Every stored bound, integrality requirement and row, exactly.
   for( int v = 0; v < nvars; ++v )
   {
      SCIP_VAR* var = plan.vars[v];
      const double lb = SCIPvarGetLbOriginal(var), ub = SCIPvarGetUbOriginal(var);
      need(SCIPisInfinity(scip, -lb) || point[v] >= number(lb), "witness bound");
      need(SCIPisInfinity(scip, ub) || point[v] <= number(ub), "witness bound");
      need(!SCIPvarIsIntegral(var) || denominator(point[v]) == 1, "witness integrality");
   }
   std::unordered_map<SCIP_VAR*, int> index;
   for( int v = 0; v < nvars; ++v )
      index[plan.vars[v]] = v;
   SCIP_CONSHDLR* linear = SCIPfindConshdlr(scip, "linear");
   for( int c = 0; c < SCIPgetNOrigConss(scip); ++c )
   {
      SCIP_CONS* cons = SCIPgetOrigConss(scip)[c];
      Q activity = 0, lhs, rhs;
      bool lower, upper;
      if( SCIPconsGetHdlr(cons) == linear )
      {
         SCIP_VAR** rowvars = SCIPgetVarsLinear(scip, cons);
         SCIP_Real* vals = SCIPgetValsLinear(scip, cons);
         for( int k = 0; k < SCIPgetNVarsLinear(scip, cons); ++k )
            activity += number(vals[k]) * point[index.at(rowvars[k])];
         lower = !SCIPisInfinity(scip, -SCIPgetLhsLinear(scip, cons));
         upper = !SCIPisInfinity(scip, SCIPgetRhsLinear(scip, cons));
         lhs = lower ? number(SCIPgetLhsLinear(scip, cons)) : Q(0);
         rhs = upper ? number(SCIPgetRhsLinear(scip, cons)) : Q(0);
      }
      else
      {
         activity = evaluate(plan.cost, point);
         lower = !SCIPisInfinity(scip, -SCIPgetLhsNonlinear(cons));
         upper = !SCIPisInfinity(scip, SCIPgetRhsNonlinear(cons));
         lhs = lower ? number(SCIPgetLhsNonlinear(cons)) : Q(0);
         rhs = upper ? number(SCIPgetRhsNonlinear(cons)) : Q(0);
      }
      need((!lower || activity >= lhs) && (!upper || activity <= rhs), "witness row");
   }
   Q value = number(SCIPgetOrigObjoffset(scip));
   for( int v = 0; v < nvars; ++v )
      value += number(SCIPvarGetObj(plan.vars[v])) * point[v];
   return value;
}

/** Largest binary64 number at most an exact value. */
double lowerDouble(const Q& value)
{
   return down(value);
}

struct Attempt
{
   bool applicable = false, stored = false, closed = false;
   long long nodes = 0;
   double bound = NAN, value = NAN;
   std::string reason;
};

/** Frees an original solution on every exit. */
struct SolGuard
{
   SCIP* scip;
   SCIP_SOL* sol = nullptr;
   ~SolGuard()
   {
      if( sol != nullptr )
         (void)SCIPfreeSol(scip, &sol);
   }
};

SCIP_RETCODE attempt(SCIP* scip, Attempt& record)
{
   const Clock::time_point start = Clock::now();
   SolGuard guard{scip};
   try
   {
      need(scip_fp::binary64Environment(), "arithmetic mode");
      Plan plan = capture(scip);
      record.applicable = true;
      Instance instance(plan.master);

      // The search may use a share of the remaining time; the node cap governs without a time limit.
      SCIP_Real limit = 0.0;
      SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &limit));
      Clock::time_point deadline = Clock::time_point::max();
      if( !SCIPisInfinity(scip, limit) )
      {
         const double left = std::max(0.0, limit - SCIPgetSolvingTime(scip));
         deadline = Clock::now() + std::chrono::duration_cast<Clock::duration>(
            std::chrono::duration<double>(TIME_SHARE * left));
      }
      auto stopped = [&]() { return Clock::now() >= deadline || SCIPisStopped(scip); };
      Result result = instance.search(stopped);
      record.nodes = result.nodes;
      const Q m = result.lower;
      record.bound = down(m);

      std::vector<Q> point;
      const Q v = witness(scip, plan, result.opened, point);
      record.value = up(v);
      const Q epsilon = scip_optimum::publicationEpsilon(scip);
      need(m <= v && v - m <= epsilon, "witness gap");

      // m in transformed units without the transformed offset, the units of the shared guard.
      const double scale = SCIPgetTransObjscale(scip), offset = SCIPgetTransObjoffset(scip);
      need(std::isfinite(scale) && scale > 0 && std::isfinite(offset), "transformed objective");
      const Q internal = (m - number(SCIPgetOrigObjoffset(scip))) / Q(scale) - Q(offset);
      // Closing removes the points SCIP accepts within its tolerances below the optimum.
      need(SCIPallowWeakDualReds(scip), "dual reductions off");
      need(scip_optimum::incumbentsCompatible(scip, internal), "stored solution below the optimum");
      need(!SCIPisStopped(scip), "solve stopped");

      SCIP_CALL(SCIPcreateOrigSol(scip, &guard.sol, nullptr));
      for( size_t k = 0; k < point.size(); ++k )
         SCIP_CALL(SCIPsetSolVal(scip, guard.sol, plan.vars[k], point[k].convert_to<double>()));
      SCIP_Bool feasible = FALSE;
      SCIP_CALL(SCIPcheckSolOrig(scip, guard.sol, &feasible, FALSE, TRUE));
      need(feasible, "witness check");
      SCIP_Bool stored = FALSE;
      SCIP_CALL(SCIPtrySol(scip, guard.sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
      record.stored = stored;
      // SCIP keeps an equal solution stored before instead of the witness; it is the witness only if its values
      // are exactly the witness's.
      SCIP_SOL* best = scip_optimum::bestWithValues(scip, guard.sol);
      need(!SCIPisStopped(scip), "solve stopped");
      need(scip_optimum::publicationAllowed(scip, internal, best, best != nullptr), "optimum guard");
      // The installed bound L and the upper bound U are binary64 numbers. Once the root is cut off, SCIP reports
      // both as its retransform of U, and closes on L by its own epsilon. Both must lie within epsilon of m and of
      // the witness, in transformed units and as SCIP reports them in original units.
      const double lower = lowerDouble(internal), upper = SCIPgetUpperbound(scip);
      need(publishedBoundsWithin(lower, upper, scale, SCIPretransformObj(scip, lower),
         SCIPretransformObj(scip, upper), SCIPgetSolOrigObj(scip, best), m, epsilon), "published bound precision");
      SCIP_CALL(SCIPupdateLocalLowerbound(scip, lower));
      record.closed = true;
   }
   catch( const Refuse& refusal )
   {
      record.reason = refusal.what();
   }
   catch( const std::exception& error )
   {
      record.reason = std::string("error: ") + error.what();
   }
   const double seconds = std::chrono::duration<double>(Clock::now() - start).count();
   SCIPinfoMessage(scip, nullptr, "[allocationexact] nodes=%lld bound=%.17g value=%.17g stored=%d closed=%d reason=%s\n",
      record.nodes, record.bound, record.value, int(record.stored), int(record.closed),
      record.reason.empty() ? "none" : record.reason.c_str());
   SCIPinfoMessage(scip, nullptr, "[feature] name=allocationexact applicable=%d acted=%d seconds=%.9f\n",
      int(record.applicable), int(record.stored || record.closed), seconds);
   return SCIP_OKAY;
}

SCIP_DECL_EVENTEXEC(execAllocationexact)
{
   return SCIP_OKAY;
}

/** The state of the built-in handler; nullptr without it, also if another handler holds its name. */
State* stateOf(SCIP* scip)
{
   SCIP_EVENTHDLR* handler = SCIPfindEventhdlr(scip, "allocationexact");
   return handler == nullptr || handler->eventexec != execAllocationexact ? nullptr
      : reinterpret_cast<State*>(SCIPeventhdlrGetData(handler));
}

SCIP_DECL_EVENTFREE(freeAllocationexact)
{
   delete reinterpret_cast<State*>(SCIPeventhdlrGetData(eventhdlr));
   SCIPeventhdlrSetData(eventhdlr, nullptr);
   return SCIP_OKAY;
}

SCIP_DECL_EVENTINIT(initAllocationexact)
{
   reinterpret_cast<State*>(SCIPeventhdlrGetData(eventhdlr))->attempted = false;
   return SCIP_OKAY;
}

/** A solve that never reached the root reports that the feature did nothing. */
SCIP_DECL_EVENTEXIT(exitAllocationexact)
{
   State* state = reinterpret_cast<State*>(SCIPeventhdlrGetData(eventhdlr));
   if( state->enabled && !state->attempted && SCIPgetSubscipDepth(scip) == 0 )
      SCIPinfoMessage(scip, nullptr, "[feature] name=allocationexact applicable=0 acted=0 seconds=0\n");
   state->attempted = false;
   return SCIP_OKAY;
}
}

extern "C" SCIP_Bool SCIPallocationExactIsBuiltin(SCIP_EVENTHDLR* eventhdlr)
{
   return eventhdlr != nullptr && eventhdlr->eventexec == execAllocationexact;
}

extern "C" SCIP_Bool SCIPallocationExactActive(SCIP* scip)
{
   State* state = stateOf(scip);
   if( state == nullptr || !state->enabled )
      return FALSE;
   try
   {
      (void)capture(scip);
   }
   catch( const Refuse& )
   {
      return FALSE;
   }
   catch( ... )
   {
      // Not a refusal of the model (for example memory): the root attempt may still capture it.
   }
   return TRUE;
}

extern "C" SCIP_RETCODE SCIPexecuteAllocationExactRoot(SCIP* scip)
{
   State* state = stateOf(scip);
   if( state == nullptr || !state->enabled || state->attempted )
      return SCIP_OKAY;
   if( SCIPgetSubscipDepth(scip) > 0 || SCIPisExact(scip) || SCIPisReoptEnabled(scip)
      || SCIPgetNActivePricers(scip) > 0 || SCIPgetNActiveBenders(scip) > 0 || SCIPinProbing(scip)
      || SCIPinDive(scip) )
      return SCIP_OKAY;
   state->attempted = true;
   Attempt record;
   return attempt(scip, record);
}

extern "C" SCIP_RETCODE SCIPincludeEventhdlrAllocationexact(SCIP* scip)
{
   State* state = new State;
   SCIP_EVENTHDLR* handler = nullptr;
   SCIP_CALL(SCIPincludeEventhdlrBasic(scip, &handler, "allocationexact",
      "exact optimum of private quadratic allocation by a search over the openings", execAllocationexact,
      reinterpret_cast<SCIP_EVENTHDLRDATA*>(state)));
   SCIP_CALL(SCIPsetEventhdlrFree(scip, handler, freeAllocationexact));
   SCIP_CALL(SCIPsetEventhdlrInit(scip, handler, initAllocationexact));
   SCIP_CALL(SCIPsetEventhdlrExit(scip, handler, exitAllocationexact));
   SCIP_CALL(SCIPaddBoolParam(scip, "constraints/allocationexact/enabled",
      "prove and publish the exact optimum of private quadratic allocation models at the root",
      &state->enabled, FALSE, FALSE, nullptr, nullptr));
   return SCIP_OKAY;
}
