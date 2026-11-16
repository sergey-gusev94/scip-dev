/* Stored-data shared-service expression grammar. SPDX-License-Identifier: Apache-2.0 */
#ifndef SCIP_SHARED_SERVICE_STRUCTURE_HPP
#define SCIP_SHARED_SERVICE_STRUCTURE_HPP
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/cons_setppc.h"
#include "scip/cons_varbound.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "scip/pub_lp.h"
#include "scip/sepa_sharedservice.h"
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <chrono>
#include <cmath>
#include <cstring>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

namespace service_structure {
using Q = boost::multiprecision::cpp_rational;
struct VarLess {
   bool operator()(SCIP_VAR *a, SCIP_VAR *b) const {
      return SCIPvarGetIndex(a) < SCIPvarGetIndex(b);
   }
};
using Key = std::vector<SCIP_VAR *>;
struct KeyLess {
   bool operator()(const Key &a, const Key &b) const {
      return std::lexicographical_compare(a.begin(), a.end(), b.begin(), b.end(), VarLess());
   }
};
using Poly = std::map<Key, Q, KeyLess>;
struct Decline {};
struct Budget {};
inline Key mon(SCIP_VAR *a, SCIP_VAR *b) {
   Key k{a, b};
   std::sort(k.begin(), k.end(), VarLess());
   return k;
}
inline Q get(const Poly &p, const Key &k) {
   auto i = p.find(k);
   return i == p.end() ? Q(0) : i->second;
}
inline bool binary(SCIP_VAR *v) {
   return (SCIPvarGetType(v) == SCIP_VARTYPE_BINARY ||
           SCIPvarGetType(v) == SCIP_VARTYPE_INTEGER) && SCIPvarGetLbGlobal(v) >= 0.0 &&
          SCIPvarGetUbGlobal(v) <= 1.0;
}
struct RationalPoly {
   Poly n, d;
};
struct Parser {
   int visits = 0, ops = 0;
   bool timed = false;
   int nexttimecheck = 0;
   std::chrono::steady_clock::time_point deadline;
   void charge(int n = 1) {
      if (n < 0 || n > 200000 - ops)
         throw Budget();
      ops += n;
      if (timed && ops >= nexttimecheck) {
         nexttimecheck = ops + 128;
         if (std::chrono::steady_clock::now() >= deadline)
            throw Budget();
      }
      if (ops > 200000)
         throw Budget();
   }
   Poly clean(Poly p) {
      charge((int)p.size());
      for (auto i = p.begin(); i != p.end();) {
         if (i->second == 0)
            i = p.erase(i);
         else {
            if (i->first.size() > 2)
               throw Decline();
            auto n = numerator(i->second);
            if (n < 0)
               n = -n;
            if ((n != 0 && boost::multiprecision::msb(n) > 2048) ||
                boost::multiprecision::msb(denominator(i->second)) > 2048)
               throw Budget();
            ++i;
         }
      }
      if (p.size() > 32)
         throw Decline();
      return p;
   }
   Poly add(Poly a, const Poly &b) {
      for (const auto &t : b)
         a[t.first] += t.second;
      return clean(a);
   }
   Poly scale(Poly a, const Q &b) {
      for (auto &t : a)
         t.second *= b;
      return clean(a);
   }
   Poly mul(const Poly &a, const Poly &b) {
      charge((int)(a.size() * b.size()));
      Poly p;
      for (const auto &x : a)
         for (const auto &y : b) {
            Key k = x.first;
            k.insert(k.end(), y.first.begin(), y.first.end());
            std::sort(k.begin(), k.end(), VarLess());
            p[k] += x.second * y.second;
         }
      return clean(p);
   }
   bool positive(const Poly &p) {
      if (get(p, {}) <= 0)
         return false;
      for (const auto &t : p)
         if (!t.first.empty() &&
             (t.first.size() != 1 || t.second <= 0 || SCIPvarGetLbGlobal(t.first[0]) < 0.0))
            return false;
      return true;
   }
   RationalPoly expr(SCIP *scip, SCIP_EXPR *e, int depth = 0) {
      if (++visits > 100000)
         throw Budget();
      if (depth > 128)
         throw Decline();
      if (SCIPisExprVar(scip, e))
         return {{{{SCIPgetVarExprVar(e)}, Q(1)}}, {{{}, Q(1)}}};
      if (SCIPisExprValue(scip, e) && !std::isfinite(SCIPgetValueExprValue(e)))
         throw Decline();
      if (SCIPisExprValue(scip, e))
         return {{{{}, Q(SCIPgetValueExprValue(e))}}, {{{}, Q(1)}}};
      int nc = SCIPexprGetNChildren(e);
      auto ch = SCIPexprGetChildren(e);
      if (SCIPisExprSum(scip, e)) {
         RationalPoly p{{{{}, Q(SCIPgetConstantExprSum(e))}}, {{{}, Q(1)}}};
         auto co = SCIPgetCoefsExprSum(e);
         for (int i = 0; i < nc; ++i) {
            auto q = expr(scip, ch[i], depth + 1);
            p = {add(mul(p.n, q.d), scale(mul(q.n, p.d), Q(co[i]))), mul(p.d, q.d)};
         }
         return p;
      }
      if (SCIPisExprProduct(scip, e)) {
         RationalPoly p{{{{}, Q(SCIPgetCoefExprProduct(e))}}, {{{}, Q(1)}}};
         for (int i = 0; i < nc; ++i) {
            auto q = expr(scip, ch[i], depth + 1);
            p = {mul(p.n, q.n), mul(p.d, q.d)};
         }
         return p;
      }
      if (SCIPisExprPower(scip, e) && nc == 1) {
         auto p = expr(scip, ch[0], depth + 1);
         double exponent = SCIPgetExponentExprPow(e);
         if (exponent == 1.0)
            return p;
         if (exponent == 2.0)
            return {mul(p.n, p.n), mul(p.d, p.d)};
         if (exponent == -1.0 && positive(p.n))
            return {p.d, p.n};
      }
      throw Decline();
   }
};
} // namespace service_structure
#endif
