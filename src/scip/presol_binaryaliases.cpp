/* Copyright (c) 2026. Licensed under the Apache License, Version 2.0. */

/** @file presol_binaryaliases.cpp
 *  @brief certified binary endpoint aliases and strict quadratic domination
 *
 *  All arithmetic used to decide a reduction is enclosed with SCIP intervals.
 *  The disabled plugin returns before inspecting the model. Endpoint aliases
 *  preserve feasibility; strict domination is used only on an unconstrained
 *  binary cube with a free objective carrier and permitted dual reductions.
 *
 *  For s_i=2*x_i-1 and F=c+sum a_i*x_i+sum q_ij*x_i*x_j,
 *  4F=K+sum H_i*s_i+sum q_ij*s_i*s_j, H_i=2*a_i+sum_j q_ij.
 *  Flipping s_i proves s_i=-sign(H_i) if |H_i|>sum_j |q_ij|,
 *  and s_i=-sign(q_ij)*s_j if |q_ij|>|H_i|+sum_{k!=j}|q_ik|.
 *  The strict interval tests imply these inequalities for the exact source
 *  coefficients. Substitution repeats them on successively smaller graphs.
 *
 *  Accepted points are only near-binary: |x_i - round(x_i)| <= iota, the
 *  integrality allowance (feastol). An endpoint relation is used only if it
 *  holds at the rounded binary point of every accepted point: the smallest
 *  other coefficient exceeds the row's allowance plus iota * sum |a_j|. The
 *  strict tests are run on fields and couplings widened by the spin magnitudes
 *  |s_i| in [1-2*iota, 1+2*iota], with a slack for SCIP's row and objective
 *  evaluation errors, so at the magnitudes of every accepted point the best
 *  sign pattern satisfies every relation. Both routes are judged at rounded
 *  binary coordinates: points whose binaries are not exactly 0 or 1 can still
 *  be removed, and their objective advantage over the kept points is not
 *  bounded in general (as for any fixing of an integer variable).
 */

#include "scip/presol_binaryaliases.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/premise_lp.h"
#include "scip/intervalarith.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include "scip/pub_var.h"

#include <algorithm>
#include <cmath>
#include <cstring>
#include <map>
#include <new>
#include <vector>

namespace
{
constexpr double INTERVAL_INFINITY = 1e100;
constexpr int MAX_VARIABLES = 2048;
constexpr int MAX_TERMS = 60000;
constexpr int MAX_WORK = 4000000;
struct Refusal {};
using Interval = SCIP_INTERVAL;
using Monomial = std::vector<int>;
using Polynomial = std::map<Monomial, Interval>;

Interval point(double value)
{
   if( !std::isfinite(value) || std::fabs(value) >= INTERVAL_INFINITY )
      throw Refusal();
   Interval result;
   SCIPintervalSet(&result, value);
   return result;
}
Interval checked(Interval value)
{
   if( !std::isfinite(value.inf) || !std::isfinite(value.sup)
      || value.inf <= -INTERVAL_INFINITY || value.sup >= INTERVAL_INFINITY )
      throw Refusal();
   return value;
}
Interval add(Interval lhs, Interval rhs)
{
   Interval result;
   SCIPintervalAdd(INTERVAL_INFINITY, &result, lhs, rhs);
   return checked(result);
}
Interval mul(Interval lhs, Interval rhs)
{
   Interval result;
   SCIPintervalMul(INTERVAL_INFINITY, &result, lhs, rhs);
   return checked(result);
}
Interval scaled(Interval value, double scale)
{
   return mul(value, point(scale));
}
Interval quot(Interval lhs, Interval rhs)
{
   Interval result;
   SCIPintervalDiv(INTERVAL_INFINITY, &result, lhs, rhs);
   return checked(result);
}
double absupper(Interval value)
{
   return std::max(std::fabs(value.inf), std::fabs(value.sup));
}
double abslower(Interval value)
{
   if( value.inf > 0.0 )
      return value.inf;
   if( value.sup < 0.0 )
      return -value.sup;
   return 0.0;
}
void charge(int& work, int amount = 1)
{
   if( amount > MAX_WORK - work )
      throw Refusal();
   work += amount;
}
/* Integrality allowance of SCIP's check, padded for its floating-point
 * comparison. Refuses settings whose acceptance the margins do not cover. */
Interval integralityAllowance(SCIP* scip)
{
   double feastol = SCIPfeastol(scip);
   if( !(feastol >= 0.0 && feastol <= 1e-3) )
      throw Refusal();
   /* SCIP's integrality test adds feastol before flooring. Enclose
    * the absolute rounding error in that addition near one. */
   return add(add(point(feastol), point(std::ldexp(feastol, -30))), point(std::ldexp(1.0, -52)));
}
/* gamma_n = n u / (1 - n u), u = 2^-53, for sums of n terms. */
Interval gamma(int n)
{
   Interval nu = mul(point(static_cast<double>(n)), point(std::ldexp(1.0, -53)));
   return quot(nu, add(point(1.0), scaled(nu, -1.0)));
}
bool fullbinary(SCIP_VAR* var)
{
   SCIP_VARTYPE type = SCIPvarGetType(var);
   return (type == SCIP_VARTYPE_BINARY || type == SCIP_VARTYPE_INTEGER)
      && SCIPvarGetLbGlobal(var) == 0.0 && SCIPvarGetUbGlobal(var) == 1.0;
}

/* Default handlers without constraint objects have known owners below. A
 * custom handler can enforce an arbitrary restriction outside getConss. */
bool hasSupportedImplicitHandlers(SCIP* scip, int& work)
{
   const char* supported[] = {"integral", "fixedvar", "components", "countsols",
      "benders", "benderslp", "exactsol"};
   for( int i = 0; i < SCIPgetNConshdlrs(scip); ++i )
   {
      charge(work);
      SCIP_CONSHDLR* handler = SCIPgetConshdlrs(scip)[i];
      if( SCIPconshdlrNeedsCons(handler) )
         continue;
      const char* name = SCIPconshdlrGetName(handler);
      bool known = false;
      for( const char* candidate : supported )
         known = known || std::strcmp(name, candidate) == 0;
      if( !known )
         return false;
      if( std::strcmp(name, "countsols") == 0 )
      {
         SCIP_Bool counting = FALSE;
         if( SCIPgetBoolParam(scip, "constraints/countsols/active", &counting) != SCIP_OKAY || counting )
            return false;
      }
   }
   return true;
}

/* Validate children even when their multiplier or power is zero. Unsupported
 * syntax may carry a domain restriction, so cancellation never admits it. */
int polynomialDegree(SCIP_EXPR* expr, int& work, int depth)
{
   charge(work);
   if( depth > 128 )
      throw Refusal();
   const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
   int nchildren = SCIPexprGetNChildren(expr);
   SCIP_EXPR** children = SCIPexprGetChildren(expr);
   if( std::strcmp(name, "var") == 0 )
      return 1;
   if( std::strcmp(name, "val") == 0 )
   {
      (void) point(SCIPgetValueExprValue(expr));
      return 0;
   }
   if( std::strcmp(name, "sum") == 0 )
   {
      (void) point(SCIPgetConstantExprSum(expr));
      int degree = 0;
      for( int i = 0; i < nchildren; ++i )
      {
         (void) point(SCIPgetCoefsExprSum(expr)[i]);
         degree = std::max(degree, polynomialDegree(children[i], work, depth + 1));
      }
      return degree;
   }
   if( std::strcmp(name, "prod") == 0 )
   {
      (void) point(SCIPgetCoefExprProduct(expr));
      int degree = 0;
      for( int i = 0; i < nchildren; ++i )
         degree += polynomialDegree(children[i], work, depth + 1);
      if( degree > 3 )
         throw Refusal();
      return degree;
   }
   if( std::strcmp(name, "pow") == 0 && nchildren == 1 )
   {
      int degree = polynomialDegree(children[0], work, depth + 1);
      double exponent = SCIPgetExponentExprPow(expr);
      if( exponent < 0.0 || exponent > 3.0 || exponent != std::floor(exponent)
         || degree * exponent > 3.0 )
         throw Refusal();
      return degree * static_cast<int>(exponent);
   }
   throw Refusal();
}

bool polynomialModel(SCIP* scip, int& work)
{
   /* Inspect retained original syntax as well: transformation may simplify a
    * zero multiple while the original expression still carries its domain. */
   for( int original = 0; original < 2; ++original )
   {
      int nconss = original ? SCIPgetNOrigConss(scip) : SCIPgetNConss(scip);
      SCIP_CONS** conss = original ? SCIPgetOrigConss(scip) : SCIPgetConss(scip);
      for( int c = 0; c < nconss; ++c )
      {
         charge(work);
         SCIP_CONS* cons = conss[c];
         const char* name = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
         if( std::strcmp(name, "nonlinear") == 0 )
            (void) polynomialDegree(SCIPgetExprNonlinear(cons), work, 0);
         else if( std::strcmp(name, "linear") != 0 )
            return false;
      }
   }
   return true;
}

struct Relation
{
   SCIP_VAR* first;
   SCIP_VAR* second;                    /* NULL means a fixing */
   int sign;                           /* spin_first = sign * spin_second */
};

/* For a_s x_s + sum a_i x_i = rhs, if the two selector targets are
 * exactly the minimum and maximum box activities, every other variable
 * must be its corresponding endpoint. Rounded equality tests are forbidden. */
std::vector<Relation> endpointAliases(SCIP* scip, int& work)
{
   std::vector<Relation> proposals;
   if( SCIPgetNVars(scip) > MAX_VARIABLES + 1 )
      return proposals;
   for( int c = 0; c < SCIPgetNConss(scip); ++c )
   {
      charge(work);
      SCIP_CONS* cons = SCIPgetConss(scip)[c];
      if( !SCIPconsIsActive(cons) || !SCIPconsIsEnabled(cons) || SCIPconsIsDeleted(cons)
         || SCIPconsIsModifiable(cons) || SCIPconsIsLocal(cons)
         || !SCIPconsIsEnforced(cons) || !SCIPconsIsChecked(cons)
         || std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "linear") != 0 )
         continue;
      double rhs = SCIPgetRhsLinear(scip, cons);
      if( rhs != SCIPgetLhsLinear(scip, cons) || !std::isfinite(rhs)
         || SCIPisInfinity(scip, std::fabs(rhs)) )
         continue;
      int nvars = SCIPgetNVarsLinear(scip, cons);
      if( nvars < 2 || nvars > MAX_VARIABLES )
         continue;
      SCIP_VAR** vars = SCIPgetVarsLinear(scip, cons);
      double* values = SCIPgetValsLinear(scip, cons);
      charge(work, nvars);
      if( !SCIPpremiseRowLPStable(scip, nvars, values) )
         continue;
      std::map<SCIP_VAR*, Interval> coefficients;
      bool eligible = true;
      Interval rawmagnitude = point(0.0);
      for( int i = 0; i < nvars; ++i )
      {
         charge(work);
         rawmagnitude = add(rawmagnitude, point(std::fabs(values[i])));
         if( !SCIPvarIsActive(vars[i]) || !fullbinary(vars[i])
            || !coefficients.emplace(vars[i], point(values[i])).second )
         {
            eligible = false;
            break;
         }
      }
      if( !eligible )
         continue;
      Interval magnitude = point(0.0);
      int nparticipants = 0;
      for( const auto& term : coefficients )
      {
         if( term.second.inf != term.second.sup )
            eligible = false;
         else if( term.second.inf != 0.0 )
            ++nparticipants;
         magnitude = add(magnitude, point(absupper(term.second)));
      }
      /* Ordinary two-variable affine equalities already belong to the linear
       * handler. This rule exposes the distinct multiway endpoint inference. */
      if( !eligible || magnitude.inf != magnitude.sup || nparticipants < 3 )
         continue;
      for( const auto& selector : coefficients )
      {
         /* An endpoint selector must carry exactly half the row's total
          * absolute coefficient weight. Most binary equalities decline here. */
         if( selector.second.inf == 0.0 || 2.0 * absupper(selector.second) != magnitude.inf )
            continue;
         charge(work, static_cast<int>(coefficients.size()));
         Interval low = point(0.0);
         Interval high = point(0.0);
         for( const auto& term : coefficients )
         {
            if( term.first == selector.first )
               continue;
            low = add(low, point(std::min(0.0, term.second.inf)));
            high = add(high, point(std::max(0.0, term.second.sup)));
            if( term.second.inf != term.second.sup )
               eligible = false;
         }
         if( !eligible || low.inf != low.sup || high.inf != high.sup || low.inf >= high.inf )
            continue;
         Interval targetone = add(point(rhs), scaled(selector.second, -1.0));
         if( targetone.inf != targetone.sup )
            continue;
         bool zerolow = rhs == low.inf && targetone.inf == high.inf;
         bool zerohigh = rhs == high.inf && targetone.inf == low.inf;
         if( !zerolow && !zerohigh )
            continue;
         /* Rounding argument: at the rounded binary point of an accepted
          * point the row misses rhs by at most the row allowance plus
          * iota * sum |a_j|, while any violated endpoint misses it by at least
          * the smallest other coefficient. The allowance also covers drift
          * of a maintained activity bound. At redundancy deletion the
          * rounded point lies in the node's binary box. */
         Interval iota = integralityAllowance(scip);
         double smallest = INTERVAL_INFINITY;
         for( const auto& term : coefficients )
            if( term.first != selector.first && term.second.inf != 0.0 )
               smallest = std::min(smallest, absupper(term.second));
         Interval box = add(point(1.0), scaled(iota, 2.0));
         Interval activity = mul(rawmagnitude, box);
         Interval scale = point(std::max({1.0, std::fabs(rhs), activity.sup}));
         Interval allowance = quot(mul(iota, scale), add(point(1.0), scaled(iota, -1.0)));
         allowance = add(allowance, point(SCIPepsilon(scip)));
         allowance = add(allowance, mul(gamma(2 * nvars + 4), activity));
         allowance = add(allowance, point(std::ldexp(1.0, -1000)));
         Interval slack = add(allowance, mul(iota, magnitude));
         /* SCIP clamps a linear activity at its infinity value; stay far below. */
         if( activity.sup >= 0.25 * SCIPinfinity(scip) )
            continue;
         if( !(smallest > slack.sup) )
            continue;
         for( const auto& term : coefficients )
         {
            if( term.first == selector.first || term.second.inf == 0.0 )
               continue;
            bool same = (term.second.inf > 0.0) == zerolow;
            proposals.push_back({term.first, selector.first, same ? 1 : -1});
         }
         if( !proposals.empty() )
            return proposals;
      }
   }
   return proposals;
}

void accumulate(Polynomial& polynomial, const Monomial& term, Interval value, int& work)
{
   charge(work);
   auto it = polynomial.find(term);
   if( it == polynomial.end() )
      polynomial.emplace(term, value);
   else
      it->second = add(it->second, value);
   if( polynomial.size() > MAX_TERMS )
      throw Refusal();
}
Polynomial multiply(const Polynomial& lhs, const Polynomial& rhs, int carrier, int& work)
{
   Polynomial result;
   for( const auto& left : lhs )
      for( const auto& right : rhs )
      {
         Monomial term = left.first;
         term.insert(term.end(), right.first.begin(), right.first.end());
         std::sort(term.begin(), term.end());
         for( size_t i = 1; i < term.size(); )
         {
            if( term[i] == term[i-1] )
            {
               /* x^2 = x holds only at exact binaries. At near-binary
                * accepted points it changes the objective in ways the flip
                * tests do not pay, so the strict route refuses it. */
               (void) carrier;
               throw Refusal();
            }
            else
               ++i;
         }
         if( term.size() > 2 )
            throw Refusal();
         accumulate(result, term, mul(left.second, right.second), work);
      }
   return result;
}
Polynomial capture(SCIP_EXPR* expr, const std::map<SCIP_VAR*, int>& indices, int carrier, int& work, int depth)
{
   charge(work);
   if( depth > 128 )
      throw Refusal();
   const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
   int nchildren = SCIPexprGetNChildren(expr);
   SCIP_EXPR** children = SCIPexprGetChildren(expr);
   Polynomial result;
   if( std::strcmp(name, "var") == 0 )
   {
      auto it = indices.find(SCIPgetVarExprVar(expr));
      if( it == indices.end() )
         throw Refusal();
      result.emplace(Monomial{it->second}, point(1.0));
   }
   else if( std::strcmp(name, "val") == 0 )
      result.emplace(Monomial{}, point(SCIPgetValueExprValue(expr)));
   else if( std::strcmp(name, "sum") == 0 )
   {
      result.emplace(Monomial{}, point(SCIPgetConstantExprSum(expr)));
      for( int i = 0; i < nchildren; ++i )
      {
         Polynomial child = capture(children[i], indices, carrier, work, depth + 1);
         Interval coefficient = point(SCIPgetCoefsExprSum(expr)[i]);
         for( const auto& term : child )
            accumulate(result, term.first, mul(term.second, coefficient), work);
      }
   }
   else if( std::strcmp(name, "prod") == 0 )
   {
      result.emplace(Monomial{}, point(SCIPgetCoefExprProduct(expr)));
      for( int i = 0; i < nchildren; ++i )
      {
         Polynomial child = capture(children[i], indices, carrier, work, depth + 1);
         result = multiply(result, child, carrier, work);
      }
   }
   else if( std::strcmp(name, "pow") == 0 && nchildren == 1 )
   {
      Polynomial child = capture(children[0], indices, carrier, work, depth + 1);
      double exponent = SCIPgetExponentExprPow(expr);
      if( exponent < 0.0 || exponent > 2.0 || exponent != std::floor(exponent) )
         throw Refusal();
      result.emplace(Monomial{}, point(1.0));
      for( int i = 0; i < static_cast<int>(exponent); ++i )
         result = multiply(result, child, carrier, work);
   }
   else
      throw Refusal();
   return result;
}

/* Upper bound on |value| of every node of the stored tree, with absolute
 * coefficients and no cancellation, and the number of floating-point
 * operations SCIP performs on it. Then |fl(row) - row| <= gamma_ops * bound
 * (standard forward-error bound for trees of + and *). A pow node is admitted
 * only where capture admits it: SCIP evaluates it with libm pow, but every
 * square of a variable term is refused below (x^2 = x collapse), so only
 * constant powers remain, whose value capture reads exactly. */
Interval treeMagnitude(SCIP_EXPR* expr, SCIP_VAR* carrier, Interval carriermag, Interval binarymag,
   long& ops, int& work, int depth)
{
   charge(work);
   if( depth > 128 )
      throw Refusal();
   const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
   int nchildren = SCIPexprGetNChildren(expr);
   SCIP_EXPR** children = SCIPexprGetChildren(expr);
   if( std::strcmp(name, "var") == 0 )
      return SCIPgetVarExprVar(expr) == carrier ? carriermag : binarymag;
   if( std::strcmp(name, "val") == 0 )
      return point(std::fabs(SCIPgetValueExprValue(expr)));
   if( std::strcmp(name, "sum") == 0 )
   {
      Interval total = point(std::fabs(SCIPgetConstantExprSum(expr)));
      for( int i = 0; i < nchildren; ++i )
         total = add(total, mul(point(std::fabs(SCIPgetCoefsExprSum(expr)[i])),
            treeMagnitude(children[i], carrier, carriermag, binarymag, ops, work, depth + 1)));
      ops += 2L * nchildren + 1;
      return total;
   }
   if( std::strcmp(name, "prod") == 0 )
   {
      Interval total = point(std::fabs(SCIPgetCoefExprProduct(expr)));
      for( int i = 0; i < nchildren; ++i )
         total = mul(total, treeMagnitude(children[i], carrier, carriermag, binarymag, ops, work, depth + 1));
      ops += nchildren + 1;
      return total;
   }
   if( std::strcmp(name, "pow") == 0 && nchildren == 1 )
   {
      double exponent = SCIPgetExponentExprPow(expr);
      if( exponent < 0.0 || exponent > 2.0 || exponent != std::floor(exponent) )
         throw Refusal();
      Interval base = treeMagnitude(children[0], carrier, carriermag, binarymag, ops, work, depth + 1);
      Interval total = point(1.0);
      for( int i = 0; i < static_cast<int>(exponent); ++i )
         total = mul(total, base);
      ops += 2;
      return total;
   }
   throw Refusal();
}

/* The carrier is free and its only row is an equality or a correctly oriented
 * epigraph. Thus every binary assignment is feasible and its best carrier
 * value gives exactly the captured binary objective. */
std::vector<Relation> quadraticDominance(SCIP* scip, int& work)
{
   std::vector<Relation> proposals;
   if( !SCIPallowStrongDualReds(scip) || SCIPgetNConss(scip) != 1 || SCIPgetNCliques(scip) != 0
      || SCIPgetNFixedVars(scip) != 0 || SCIPgetNOrigVars(scip) > MAX_VARIABLES + 1
      || SCIPgetNVars(scip) < 3 || SCIPgetNVars(scip) > MAX_VARIABLES + 1 )
      return proposals;
   SCIP_CONS* cons = SCIPgetConss(scip)[0];
   if( !SCIPconsIsActive(cons) || !SCIPconsIsEnabled(cons) || SCIPconsIsDeleted(cons)
      || SCIPconsIsModifiable(cons) || SCIPconsIsLocal(cons)
      || !SCIPconsIsEnforced(cons) || !SCIPconsIsChecked(cons)
      || std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "nonlinear") != 0 )
      return proposals;
   /* The fixedvar handler can retain original bounds on inactive aggregate
    * variables without an explicit row. The guard above excludes those owners;
    * retained original domain holes are an additional unsupported restriction. */
   for( int i = 0; i < SCIPgetNOrigVars(scip); ++i )
   {
      charge(work);
      if( SCIPvarGetHolelistOriginal(SCIPgetOrigVars(scip)[i]) != nullptr )
         return proposals;
   }
   std::vector<SCIP_VAR*> binaries;
   SCIP_VAR* carriervar = nullptr;
   for( int i = 0; i < SCIPgetNVars(scip); ++i )
   {
      SCIP_VAR* var = SCIPgetVars(scip)[i];
      if( SCIPvarGetHolelistGlobal(var) != nullptr || SCIPvarGetHolelistLocal(var) != nullptr
         || SCIPvarGetLbLocal(var) != SCIPvarGetLbGlobal(var) || SCIPvarGetUbLocal(var) != SCIPvarGetUbGlobal(var)
         || SCIPvarGetNVlbs(var) > 0 || SCIPvarGetNVubs(var) > 0
         || SCIPvarGetNImpls(var, FALSE) > 0 || SCIPvarGetNImpls(var, TRUE) > 0
         || SCIPvarGetNCliques(var, FALSE) > 0 || SCIPvarGetNCliques(var, TRUE) > 0 )
         return proposals;
      if( fullbinary(var) )
         binaries.push_back(var);
      else if( carriervar == nullptr && SCIPvarGetType(var) == SCIP_VARTYPE_CONTINUOUS
         && SCIPvarGetImplType(var) == SCIP_IMPLINTTYPE_NONE
         && SCIPisInfinity(scip, -SCIPvarGetLbGlobal(var))
         && SCIPisInfinity(scip, SCIPvarGetUbGlobal(var)) && SCIPvarGetObj(var) != 0.0 )
         carriervar = var;
      else
         return proposals;
   }
   if( carriervar == nullptr || binaries.size() < 2 || !hasSupportedImplicitHandlers(scip, work) )
      return proposals;
   int carrier = static_cast<int>(binaries.size());
   std::map<SCIP_VAR*, int> indices;
   for( int i = 0; i < carrier; ++i )
      indices.emplace(binaries[i], i);
   indices.emplace(carriervar, carrier);
   if( !polynomialModel(scip, work) )
      return proposals;
   Polynomial polynomial = capture(SCIPgetExprNonlinear(cons), indices, carrier, work, 0);
   auto carrierterm = polynomial.find(Monomial{carrier});
   if( carrierterm == polynomial.end() || carrierterm->second.inf != carrierterm->second.sup
      || carrierterm->second.inf == 0.0 )
      return proposals;
   double a = carrierterm->second.inf;
   double obj = SCIPvarGetObj(carriervar); /* transformed objective is minimized */
   double lhs = SCIPgetLhsNonlinear(cons);
   double rhs = SCIPgetRhsNonlinear(cons);
   bool equality = lhs == rhs && !SCIPisInfinity(scip, std::fabs(lhs));
   bool upper = SCIPisInfinity(scip, -lhs) && !SCIPisInfinity(scip, rhs) && ((a < 0.0) == (obj > 0.0));
   bool lower = SCIPisInfinity(scip, rhs) && !SCIPisInfinity(scip, -lhs) && ((a > 0.0) == (obj > 0.0));
   if( !equality && !upper && !lower )
      return proposals;
   Interval factor;
   SCIPintervalDiv(INTERVAL_INFINITY, &factor, point(-obj), point(a));
   factor = checked(factor);
   std::vector<Interval> fields(carrier, point(0.0));
   std::vector<std::map<int, Interval>> edges(carrier);
   for( const auto& term : polynomial )
   {
      if( term.first.empty() || term.first == Monomial{carrier} )
         continue;
      if( term.first.back() == carrier )
         return proposals;
      Interval coefficient = mul(term.second, factor);
      if( term.first.size() == 1 )
         fields[term.first[0]] = add(fields[term.first[0]], scaled(coefficient, 2.0));
      else
      {
         int i = term.first[0];
         int j = term.first[1];
         edges[i].emplace(j, coefficient);
         edges[j].emplace(i, coefficient);
         fields[i] = add(fields[i], coefficient);
         fields[j] = add(fields[j], coefficient);
      }
   }
   for( int i = 0; i < carrier; ++i )
      fields[i] = add(fields[i], point(2.0 * SCIPvarGetObj(binaries[i])));
   /* In spins s = 2x - 1 an accepted point has |s_i| = m_i in
    * [1-2*iota, 1+2*iota]. For fixed magnitudes the objective is an exact
    * Ising objective in the signs, with fields H_i m_i and couplings
    * q_ij m_i m_j; substitution keeps that form because sign^2 = 1. Widen
    * every coefficient over all magnitudes, so each strict test, and with it
    * every relation, holds at the best sign pattern of every accepted point. */
   Interval iota = integralityAllowance(scip);
   Interval spin = add(point(1.0), mul(iota, Interval{-2.0, 2.0}));
   Interval spin2 = mul(spin, spin);
   /* A flip changes F by at least half the test's gap. The compared kept
    * point must itself be accepted: give its carrier 2 E_row more exact slack
    * in the row (E_row bounds SCIP's evaluation error of the stored tree), at
    * an objective cost of |factor| * 2 E_row, and pay SCIP's objective
    * evaluation error E_obj at both points. So every test must beat
    * 4 (|factor| E_row + E_obj). The carrier's magnitude comes from its row. */
   SCIP_EXPR* root = SCIPgetExprNonlinear(cons);
   long ops = 0;
   Interval rowside = point(std::fabs(equality || upper ? rhs : lhs));
   Interval polymag = treeMagnitude(root, carriervar, point(0.0), spin, ops, work, 0);
   /* The pad 1 covers the row's acceptance tolerance plus its evaluation
    * error; both are checked below. */
   Interval carriermag = quot(add(add(rowside, polymag), point(1.0)), point(std::fabs(a)));
   ops = 0;
   Interval rowmag = treeMagnitude(root, carriervar, carriermag, spin, ops, work, 0);
   if( ops > MAX_WORK )
      throw Refusal();
   Interval rowerror = add(mul(gamma(static_cast<int>(ops) + 1), rowmag), point(std::ldexp(1.0, -1000)));
   if( !(add(rowerror, iota).sup <= 1.0) )
      throw Refusal();
   /* The kept point's carrier must be a binary64 value: rounding it costs at
    * most |obj| * ulp(carrier) in the objective. On an equality row the
    * carrier must also have a binary64 value inside the accepted window. */
   Interval carrierulp = mul(carriermag, point(std::ldexp(1.0, -51)));
   if( equality && !(add(mul(carrierulp, point(std::fabs(a))), scaled(rowerror, 2.0)).sup < iota.inf) )
      throw Refusal();
   Interval objmag = mul(point(std::fabs(obj)), carriermag);
   for( int i = 0; i < carrier; ++i )
      objmag = add(objmag, mul(point(std::fabs(SCIPvarGetObj(binaries[i]))), spin));
   Interval objerror = add(mul(gamma(SCIPgetNVars(scip) + 1), objmag), point(std::ldexp(1.0, -1000)));
   objerror = add(objerror, mul(point(std::fabs(obj)), carrierulp));
   Interval slack = scaled(add(mul(point(absupper(factor)), rowerror), objerror), 4.0);
   for( int i = 0; i < carrier; ++i )
   {
      fields[i] = mul(fields[i], spin);
      for( auto& edge : edges[i] )
         edge.second = mul(edge.second, spin2);
   }
   std::vector<bool> active(carrier, true);
   while( true )
   {
      int selected = -1;
      int target = -1;
      int sign = 0;
      for( int i = 0; i < carrier && selected < 0; ++i )
      {
         if( !active[i] )
            continue;
         Interval total = slack;
         for( const auto& edge : edges[i] )
         {
            charge(work);
            total = add(total, point(absupper(edge.second)));
         }
         if( abslower(fields[i]) > total.sup )
         {
            selected = i;
            sign = fields[i].inf > 0.0 ? -1 : 1;
            break;
         }
         for( const auto& edge : edges[i] )
         {
            charge(work);
            /* total encloses the sum of these exact binary64 bounds, so
             * outward subtraction of this exact summand safely omits it. */
            Interval remainder = add(total, point(-absupper(edge.second)));
            remainder = add(remainder, point(absupper(fields[i])));
            if( abslower(edge.second) > remainder.sup )
            {
               selected = i;
               target = edge.first;
               sign = edge.second.inf > 0.0 ? -1 : 1;
               break;
            }
         }
      }
      if( selected < 0 )
         break;
      /* Keep pendant bonds as internal proof lemmas, but leave those variables
       * to ordinary solving. Every later relation still holds at every
       * minimizer of the initial captured cube, so this subset is sufficient. */
      if( target < 0 || edges[selected].size() != 1 )
         proposals.push_back({binaries[selected], target < 0 ? nullptr : binaries[target], sign});
      active[selected] = false;
      if( target >= 0 )
      {
         fields[target] = add(fields[target], scaled(fields[selected], sign));
         edges[target].erase(selected);
      }
      for( const auto& edge : edges[selected] )
      {
         int k = edge.first;
         edges[k].erase(selected);
         if( k == target )
            continue;
         Interval contribution = scaled(edge.second, sign);
         if( target < 0 )
            fields[k] = add(fields[k], contribution);
         else
         {
            auto it = edges[target].find(k);
            Interval value = it == edges[target].end() ? contribution : add(it->second, contribution);
            edges[target][k] = value;
            edges[k][target] = value;
         }
      }
      edges[selected].clear();
   }
   return proposals;
}

SCIP_RETCODE applyRelations(SCIP* scip, const std::vector<Relation>& relations,
   int* nfixedvars, int* naggrvars, SCIP_RESULT* result)
{
   for( const Relation& relation : relations )
   {
      SCIP_Bool infeasible = FALSE;
      SCIP_Bool changed = FALSE;
      if( relation.second == nullptr )
      {
         SCIP_CALL( SCIPfixVar(scip, relation.first, relation.sign > 0 ? 1.0 : 0.0, &infeasible, &changed) );
         if( changed )
            ++*nfixedvars;
      }
      else
      {
         SCIP_Bool redundant = FALSE;
         SCIP_CALL( SCIPaggregateVars(scip, relation.first, relation.second, 1.0,
            relation.sign > 0 ? -1.0 : 1.0, relation.sign > 0 ? 0.0 : 1.0,
            &infeasible, &redundant, &changed) );
         if( changed )
            ++*naggrvars;
      }
      if( infeasible )
      {
         *result = SCIP_CUTOFF;
         return SCIP_OKAY;
      }
      if( changed )
         *result = SCIP_SUCCESS;
   }
   return SCIP_OKAY;
}
} // namespace

struct BinaryAliasesData
{
   SCIP_Bool enabled;
};

static SCIP_DECL_PRESOLCOPY(presolCopyBinaryaliases)
{
   SCIP_CALL( SCIPincludePresolBinaryaliases(scip) );
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLFREE(presolFreeBinaryaliases)
{
   BinaryAliasesData* data = reinterpret_cast<BinaryAliasesData*>(SCIPpresolGetData(presol));
   delete data;
   SCIPpresolSetData(presol, nullptr);
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXEC(presolExecBinaryaliases)
{
   auto* data = reinterpret_cast<BinaryAliasesData*>(SCIPpresolGetData(presol));
   *result = SCIP_DIDNOTRUN;
   if( !data->enabled )
      return SCIP_OKAY;
   if( !SCIPintervalHasRoundingControl() || SCIPisExact(scip) || SCIPdoNotAggr(scip) || SCIPisStopped(scip)
      || SCIPgetNActivePricers(scip) > 0 || SCIPgetNActiveBenders(scip) > 0 )
      return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   try
   {
      int work = 0;
      std::vector<Relation> relations = endpointAliases(scip, work);
      if( !relations.empty() )
      {
         if( polynomialModel(scip, work) )
            SCIP_CALL( applyRelations(scip, relations, nfixedvars, naggrvars, result) );
      }
      else
      {
         relations = quadraticDominance(scip, work);
         SCIP_CALL( applyRelations(scip, relations, nfixedvars, naggrvars, result) );
      }
   }
   catch( const Refusal& )
   {
      /* No reduction is published until all recognition/arithmetic completes. */
   }
   catch( const std::bad_alloc& )
   {
      return SCIP_NOMEMORY;
   }
   return SCIP_OKAY;
}

SCIP_RETCODE SCIPincludePresolBinaryaliases(SCIP* scip)
{
   SCIP_PRESOL* presol = nullptr;
   auto* data = new(std::nothrow) BinaryAliasesData{FALSE};
   if( data == nullptr )
      return SCIP_NOMEMORY;
   /* The exact Boolean presolvers need every original variable active.
    * A successful tightening rules out strict domination, which needs a free
    * carrier. If they decline, aliases can still run in the same fast round. */
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, "binaryaliases",
      "binary endpoint aliases and strict quadratic domination", 99999990, 1,
      SCIP_PRESOLTIMING_FAST, presolExecBinaryaliases, reinterpret_cast<SCIP_PRESOLDATA*>(data)) );
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, presolCopyBinaryaliases) );
   SCIP_CALL( SCIPsetPresolFree(scip, presol, presolFreeBinaryaliases) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/binaryaliases/enabled",
      "enable certified binary endpoint aliases and strict quadratic domination", &data->enabled,
      TRUE, TRUE, nullptr, nullptr) );
   return SCIP_OKAY;
}
