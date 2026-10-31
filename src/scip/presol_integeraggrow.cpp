/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */

/** @file presol_integeraggrow.cpp
 *  @brief Optional affine consequences of exact integer-aggregate quadratic rows.
 *
 * A convex rank-one quadratic sublevel in declared integer variables is an
 * interval on a primitive integer aggregate. The source row is retained.
 * Other variables, constraints, objective and implicit owners are unrestricted.
 */
#include "scip/presol_integeraggrow.h"
#include "scip/scip.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include "scip/pub_var.h"
#include <algorithm>
#include <cmath>
#include <cstring>
#include <map>
#include <new>
#include <string>
#include <vector>

#if defined(SCIP_WITH_INTEGERAGGROW) || defined(SCIP_WITH_BOOST)
#define INTEGERAGGROW_AVAILABLE
#include <boost/multiprecision/cpp_int.hpp>
namespace
{
using Z = boost::multiprecision::cpp_int;
using Q = boost::multiprecision::cpp_rational;
using Key = std::vector<int>;
using Poly = std::map<Key, Q>;
constexpr int MAX_VARS = 128;
constexpr int MAX_TERMS = 10000;
constexpr int MAX_BITS = 2048;
constexpr int MAX_WORK = 1000000;
struct Refusal {};
struct Budget
{
   SCIP* scip;
   int work = 0;
   bool exhausted = false;
   explicit Budget(SCIP* owner) : scip(owner) {}
   void step()
   {
      if( exhausted || ++work > MAX_WORK || (work % 256 == 0 && SCIPisStopped(scip)) )
      {
         exhausted = true;
         throw Refusal();
      }
   }
   Z integer(const Z& value)
   {
      step();
      Z magnitude = value < 0 ? -value : value;
      if( magnitude != 0 && boost::multiprecision::msb(magnitude) >= MAX_BITS ) throw Refusal();
      return value;
   }
   Q rational(const Q& value)
   {
      integer(numerator(value)); integer(denominator(value));
      return value;
   }
   Q source(double value)
   {
      if( !std::isfinite(value) ) throw Refusal();
      return rational(Q(value));
   }
};

Z gcd(Z a, Z b, Budget& budget)
{
   if( a < 0 ) a = -a;
   if( b < 0 ) b = -b;
   while( b != 0 ) { budget.step(); Z r = a % b; a = b; b = r; }
   return a;
}
Z lcm(const Z& a, const Z& b, Budget& budget)
{
   return budget.integer((a / gcd(a, b, budget)) * b);
}
Z floordiv(const Z& a, const Z& b)
{
   Z result = a / b;
   if( a < 0 && a % b != 0 ) --result;
   return result;
}
Z ceildiv(const Z& a, const Z& b) { return -floordiv(-a, b); }

void accumulate(Poly& result, const Key& key, const Q& amount, Budget& budget)
{
   Q value = budget.rational(result[key] + amount);
   if( value == 0 ) result.erase(key); else result[key] = value;
   if( result.size() > MAX_TERMS ) throw Refusal();
}
Poly multiply(const Poly& a, const Poly& b, Budget& budget)
{
   Poly result;
   for( const auto& left : a ) for( const auto& right : b )
   {
      budget.step();
      Key key(left.first);
      key.insert(key.end(), right.first.begin(), right.first.end());
      if( key.size() > 2 ) throw Refusal();
      std::sort(key.begin(), key.end());
      accumulate(result, key, budget.rational(left.second * right.second), budget);
   }
   return result;
}

struct PolynomialRow
{
   std::vector<SCIP_VAR*> vars;
   std::map<SCIP_VAR*, int> indices;
   Poly terms;
};

Poly parse(SCIP_EXPR* expr, PolynomialRow& row, Budget& budget, bool original, int depth = 0)
{
   budget.step();
   if( depth > 64 ) throw Refusal();
   const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
   int nchildren = SCIPexprGetNChildren(expr);
   SCIP_EXPR** children = SCIPexprGetChildren(expr);
   Poly result;
   if( std::strcmp(name, "val") == 0 )
      accumulate(result, {}, budget.source(SCIPgetValueExprValue(expr)), budget);
   else if( std::strcmp(name, "var") == 0 )
   {
      SCIP_VAR* var = SCIPgetVarExprVar(expr);
      SCIP_VARTYPE type = SCIPvarGetType(var);
      if( (type != SCIP_VARTYPE_BINARY && type != SCIP_VARTYPE_INTEGER)
         || (!original && !SCIPvarIsActive(var)) ) throw Refusal();
      auto found = row.indices.find(var);
      int index;
      if( found == row.indices.end() )
      {
         if( row.vars.size() >= MAX_VARS ) throw Refusal();
         index = static_cast<int>(row.vars.size());
         row.indices[var] = index;
         row.vars.push_back(var);
      }
      else index = found->second;
      result[{index}] = 1;
   }
   else if( std::strcmp(name, "sum") == 0 )
   {
      accumulate(result, {}, budget.source(SCIPgetConstantExprSum(expr)), budget);
      for( int i = 0; i < nchildren; ++i )
      {
         /* Eagerly validate the child even when its coefficient is zero. */
         Poly child = parse(children[i], row, budget, original, depth + 1);
         Q coefficient = budget.source(SCIPgetCoefsExprSum(expr)[i]);
         for( const auto& term : child )
            accumulate(result, term.first, budget.rational(coefficient * term.second), budget);
      }
   }
   else if( std::strcmp(name, "prod") == 0 )
   {
      result[{}] = budget.source(SCIPgetCoefExprProduct(expr));
      for( int i = 0; i < nchildren; ++i )
      {
         Poly child = parse(children[i], row, budget, original, depth + 1);
         result = multiply(result, child, budget);
      }
   }
   else if( std::strcmp(name, "pow") == 0 && nchildren == 1 )
   {
      Poly child = parse(children[0], row, budget, original, depth + 1);
      double exponent = SCIPgetExponentExprPow(expr);
      if( exponent != 0.0 && exponent != 1.0 && exponent != 2.0 ) throw Refusal();
      result[{}] = 1;
      for( int i = 0; i < static_cast<int>(exponent); ++i ) result = multiply(result, child, budget);
   }
   else throw Refusal();
   return result;
}

Q coefficient(const Poly& terms, const Key& key)
{
   auto found = terms.find(key);
   return found == terms.end() ? Q(0) : found->second;
}

struct Cut
{
   std::vector<SCIP_VAR*> vars;
   std::vector<double> weights;
   double lower = 0.0;
   double upper = 0.0;
   bool empty = false;
};

double exportInteger(const Z& value)
{
   /* Every integer in this range has an exact binary64 representation. */
   static const Z largest = Z(1) << 53;
   if( value < -largest || value > largest ) throw Refusal();
   return value.convert_to<double>();
}

Cut derive(const PolynomialRow& row, int direction, double side, Budget& budget)
{
   const int n = static_cast<int>(row.vars.size());
   if( n == 0 ) throw Refusal();
   std::vector<std::vector<Q>> matrix(n, std::vector<Q>(n));
   std::vector<Q> linear(n);
   int pivot = -1;
   for( int i = 0; i < n; ++i )
   {
      linear[i] = budget.rational(direction * coefficient(row.terms, {i}));
      for( int j = i; j < n; ++j )
      {
         Q value = budget.rational(direction * coefficient(row.terms, {i, j}));
         matrix[i][j] = matrix[j][i] = budget.rational(i == j ? value : value / 2);
      }
      if( matrix[i][i] > 0 && pivot < 0 ) pivot = i;
   }
   if( pivot < 0 ) throw Refusal();
   const Q scale = matrix[pivot][pivot];
   std::vector<Q> factor(n);
   Z denominatorScale = 1;
   for( int i = 0; i < n; ++i )
   {
      factor[i] = budget.rational(matrix[pivot][i] / scale);
      denominatorScale = lcm(denominatorScale, denominator(factor[i]), budget);
   }
   for( int i = 0; i < n; ++i )
   {
      if( linear[i] != budget.rational(linear[pivot] * factor[i]) ) throw Refusal();
      for( int j = i; j < n; ++j )
         if( matrix[i][j] != budget.rational(scale * factor[i] * factor[j]) ) throw Refusal();
   }
   std::vector<Z> weights(n);
   Z divisor = 0;
   for( int i = 0; i < n; ++i )
   {
      weights[i] = budget.integer(numerator(factor[i]) * (denominatorScale / denominator(factor[i])));
      divisor = gcd(divisor, weights[i], budget);
   }
   if( divisor == 0 ) throw Refusal();
   const Q quantum = budget.rational(Q(divisor) / Q(denominatorScale));
   Q a = budget.rational(scale * quantum * quantum);
   Q b = budget.rational(linear[pivot] * quantum);
   Q c = budget.rational(direction * (coefficient(row.terms, {}) - budget.source(side)));
   Z common = lcm(lcm(denominator(a), denominator(b), budget), denominator(c), budget);
   Z ai = budget.integer(numerator(a) * (common / denominator(a)));
   Z bi = budget.integer(numerator(b) * (common / denominator(b)));
   Z ci = budget.integer(numerator(c) * (common / denominator(c)));
   Z discriminant = budget.integer(bi * bi - 4 * ai * ci);
   Cut cut;
   if( discriminant < 0 ) { cut.empty = true; return cut; }
   /* (2*a*t+b)^2 <= D iff its integer absolute value is <= floor(sqrt(D)). */
   Z root = sqrt(discriminant);
   budget.step();
   Z lower = budget.integer(ceildiv(-bi - root, 2 * ai));
   Z upper = budget.integer(floordiv(-bi + root, 2 * ai));
   if( lower > upper ) { cut.empty = true; return cut; }
   cut.lower = exportInteger(lower);
   cut.upper = exportInteger(upper);
   for( int i = 0; i < n; ++i ) if( weights[i] != 0 )
   {
      cut.vars.push_back(row.vars[i]);
      cut.weights.push_back(exportInteger(weights[i] / divisor));
   }
   return cut;
}

bool ownsRow(SCIP_CONS* cons)
{
   return SCIPconsIsActive(cons) && SCIPconsIsEnabled(cons) && !SCIPconsIsDeleted(cons)
      && SCIPconsIsEnforced(cons) && SCIPconsIsChecked(cons)
      && !SCIPconsIsLocal(cons) && !SCIPconsIsModifiable(cons)
      && std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "nonlinear") == 0;
}
} // namespace
#endif

struct IntegeraggrowData { SCIP_Bool enabled = FALSE; bool ran = false; };

static SCIP_DECL_PARAMCHGD(checkIntegeraggrowAvailable)
{
#ifndef INTEGERAGGROW_AVAILABLE
   if( SCIPparamGetBool(param) )
   {
      auto* data = reinterpret_cast<IntegeraggrowData*>(SCIPparamGetData(param));
      data->enabled = FALSE;
      SCIPerrorMessage("Integer aggregate-row cuts require Boost >= 1.68 headers at build time (Makefile: BOOST=true).\n");
      return SCIP_INVALIDCALL;
   }
#endif
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLCOPY(copyIntegeraggrow)
{
   SCIP_CALL( SCIPincludePresolIntegeraggrow(scip) );
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLFREE(freeIntegeraggrow)
{
   delete reinterpret_cast<IntegeraggrowData*>(SCIPpresolGetData(presol));
   SCIPpresolSetData(presol, nullptr);
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLINIT(initIntegeraggrow)
{
   reinterpret_cast<IntegeraggrowData*>(SCIPpresolGetData(presol))->ran = false;
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXEC(execIntegeraggrow)
{
   auto* data = reinterpret_cast<IntegeraggrowData*>(SCIPpresolGetData(presol));
   *result = SCIP_DIDNOTRUN;
   if( !data->enabled ) return SCIP_OKAY;
#ifdef INTEGERAGGROW_AVAILABLE
   if( data->ran || SCIPisExact(scip) || SCIPisStopped(scip) ) return SCIP_OKAY;
   data->ran = true;
   *result = SCIP_DIDNOTFIND;

   /* The parser requires binary or integer variables, including implied-integral ones. Check both
    * problem spaces because the original expression is validated before parsing the current row.
    */
   if( SCIPgetNBinVars(scip) == 0 && SCIPgetNIntVars(scip) == 0
      && SCIPgetNBinImplVars(scip) == 0 && SCIPgetNIntImplVars(scip) == 0
      && SCIPgetNOrigBinVars(scip) == 0 && SCIPgetNOrigIntVars(scip) == 0
      && SCIPgetNOrigBinImplVars(scip) == 0 && SCIPgetNOrigIntImplVars(scip) == 0 )
      return SCIP_OKAY;

   try
   {
      Budget budget(scip);
      std::map<SCIP_CONS*, SCIP_CONS*> originals;
      for( int i = 0; i < SCIPgetNOrigConss(scip); ++i )
      {
         budget.step();
         SCIP_CONS* transformed = nullptr;
         SCIP_CALL( SCIPgetTransformedCons(scip, SCIPgetOrigConss(scip)[i], &transformed) );
         if( transformed != nullptr ) originals[transformed] = SCIPgetOrigConss(scip)[i];
      }
      /* Copy the array: adding a cut may reallocate SCIP's constraint array. */
      int nsource = SCIPgetNConss(scip);
      if( nsource == 0 ) return SCIP_OKAY;
      if( nsource > MAX_WORK - budget.work ) throw Refusal();
      std::vector<SCIP_CONS*> sources(SCIPgetConss(scip), SCIPgetConss(scip) + nsource);
      for( SCIP_CONS* cons : sources )
      {
         budget.step();
         if( !ownsRow(cons) ) continue;
         try
         {
            auto original = originals.find(cons);
            if( original != originals.end() )
            {
               if( std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(original->second)), "nonlinear") != 0 )
                  throw Refusal();
               PolynomialRow source;
               (void) parse(SCIPgetExprNonlinear(original->second), source, budget, true);
            }
            PolynomialRow row;
            row.terms = parse(SCIPgetExprNonlinear(cons), row, budget, false);
            Cut cut;
            bool found = false;
            if( !SCIPisInfinity(scip, SCIPgetRhsNonlinear(cons)) )
            {
               try { cut = derive(row, 1, SCIPgetRhsNonlinear(cons), budget); found = true; }
               catch( const Refusal& ) {}
            }
            if( !found && !SCIPisInfinity(scip, -SCIPgetLhsNonlinear(cons)) )
            {
               cut = derive(row, -1, SCIPgetLhsNonlinear(cons), budget); found = true;
            }
            if( !found || budget.exhausted || SCIPisStopped(scip) ) continue;
            SCIP_CONS* affine = nullptr;
            std::string name = std::string("integeraggrow_") + SCIPconsGetName(cons);
            SCIP_CALL( SCIPcreateConsBasicLinear(scip, &affine, name.c_str(), static_cast<int>(cut.vars.size()),
               cut.vars.data(), cut.weights.data(), cut.empty ? 1.0 : cut.lower,
               cut.empty ? SCIPinfinity(scip) : cut.upper) );
            SCIP_RETCODE addretcode = SCIPaddCons(scip, affine);
            /* The local capture belongs to us even if adding the constraint fails. */
            SCIP_CALL( SCIPreleaseCons(scip, &affine) );
            SCIP_CALL( addretcode );
            ++*naddconss;
            *result = SCIP_SUCCESS;
         }
         catch( const Refusal& ) { if( budget.exhausted ) break; }
      }
   }
   catch( const Refusal& ) {}
   catch( const std::bad_alloc& ) { return SCIP_NOMEMORY; }
#endif
   return SCIP_OKAY;
}

SCIP_RETCODE SCIPincludePresolIntegeraggrow(SCIP* scip)
{
   SCIP_PRESOL* presol = nullptr;
   auto* data = new(std::nothrow) IntegeraggrowData;
   if( data == nullptr ) return SCIP_NOMEMORY;
   SCIP_RETCODE retcode = SCIPincludePresolBasic(scip, &presol, "integeraggrow", "exact integer-aggregate quadratic row cuts",
      200000000, 1, SCIP_PRESOLTIMING_FAST, execIntegeraggrow, reinterpret_cast<SCIP_PRESOLDATA*>(data));
   if( retcode != SCIP_OKAY )
   {
      delete data;
      return retcode;
   }
   SCIP_CALL( SCIPsetPresolFree(scip, presol, freeIntegeraggrow) );
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, copyIntegeraggrow) );
   SCIP_CALL( SCIPsetPresolInit(scip, presol, initIntegeraggrow) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/integeraggrow/enabled", "add exact integer-aggregate quadratic row cuts",
      &data->enabled, TRUE, FALSE, checkIntegeraggrowAvailable, reinterpret_cast<SCIP_PARAMDATA*>(data)) );
   return SCIP_OKAY;
}
