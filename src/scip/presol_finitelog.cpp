/** @file presol_finitelog.cpp
 *  @brief redundant finite-image formulations for affine integer logarithms
 *
 * The original nonlinear expressions remain authoritative. Each formulation
 * links a one-hot image selector to its exact affine integer argument and a
 * log-value variable to the original logarithm. Rational series give outward
 * table bounds without assumptions about libm logarithm accuracy.
 */
#include "scip/presol_finitelog.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_sum.h"
#include "scip/expr_var.h"
#ifdef SCIP_WITH_FINITELOG
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <map>
#include <new>
#include <set>
#include <string>
#include <vector>

using boost::multiprecision::cpp_int;
using boost::multiprecision::cpp_rational;
namespace
{
using Q = cpp_rational;
struct Refusal {};
constexpr int MAXNODES = 2048;
constexpr int MAXGROUPS = 8;
constexpr int MAXBITS = 8192;
constexpr int MAXIMAGE = 32;
constexpr long long MAXCOEF = 1048576;

void stopped(SCIP* scip)
{
   if( scip != nullptr && SCIPisStopped(scip) ) throw Refusal();
}

void check(const Q& q)
{
   cpp_int a = numerator(q);
   if( a < 0 ) a = -a;
   if( (a != 0 && boost::multiprecision::msb(a) >= MAXBITS)
      || boost::multiprecision::msb(denominator(q)) >= MAXBITS ) throw Refusal();
}
Q exact(double x)
{
   if( !std::isfinite(x) ) throw Refusal();
   if( x == 0.0 ) return Q(0);
   int exponent;
   double mantissa = std::frexp(x, &exponent);
   long long bits = static_cast<long long>(std::ldexp(mantissa, 53));
   Q q(bits);
   exponent -= 53;
   if( exponent >= 0 ) q *= cpp_int(1) << exponent;
   else q /= cpp_int(1) << -exponent;
   return q;
}
long long integer(const Q& q, long long bound)
{
   if( denominator(q) != 1 || q < -bound || q > bound ) throw Refusal();
   return numerator(q).convert_to<long long>();
}
long long gcd(long long a, long long b)
{
   a = std::abs(a); b = std::abs(b);
   while( b != 0 ) { long long r = a % b; a = b; b = r; }
   return a;
}
/** For 1 <= x <= 2, the positive atanh series has the stated geometric tail. */
std::pair<Q,Q> logReduced(const Q& x, SCIP* scip)
{
   Q z = (x - 1) / (x + 1);
   Q square = z * z;
   Q power = z;
   Q sum = 0;
   for( int j = 0; j < 24; ++j )
   {
      stopped(scip);
      sum += power / (2*j+1);
      power *= square;
      check(sum); check(power);
   }
   Q lower = 2 * sum;
   Q upper = lower + 2 * power / (49 * (1-square));
   check(upper);
   return {lower, upper};
}
std::pair<double,double> logBounds(Q x, SCIP* scip)
{
   if( x <= 0 ) throw Refusal();
   int k = 0;
   while( x < 1 ) { x *= 2; if( --k < -128 ) throw Refusal(); }
   while( x >= 2 ) { x /= 2; if( ++k > 128 ) throw Refusal(); }
   auto m = logReduced(x, scip);
   static const auto two = logReduced(Q(2), scip);
   Q lo = m.first + k * (k >= 0 ? two.first : two.second);
   Q hi = m.second + k * (k >= 0 ? two.second : two.first);
   double lower = lo.convert_to<double>();
   double upper = hi.convert_to<double>();
   while( exact(lower) > lo ) lower = std::nextafter(lower, -INFINITY);
   while( exact(upper) < hi ) upper = std::nextafter(upper, INFINITY);
   if( !std::isfinite(lower) || !std::isfinite(upper) ) throw Refusal();
   return {lower, upper};
}
struct Affine
{
   Q constant = 0;
   std::map<SCIP_VAR*,Q> coefs;
};
Affine affine(SCIP* scip, SCIP_EXPR* expr, int& work, int depth)
{
   stopped(scip);
   if( ++work > MAXNODES || depth > 64 ) throw Refusal();
   Affine a;
   if( SCIPisExprValue(scip, expr) ) a.constant = exact(SCIPgetValueExprValue(expr));
   else if( SCIPisExprVar(scip, expr) ) a.coefs[SCIPgetVarExprVar(expr)] = 1;
   else if( SCIPisExprSum(scip, expr) )
   {
      a.constant = exact(SCIPgetConstantExprSum(expr));
      for( int i = 0; i < SCIPexprGetNChildren(expr); ++i )
      {
         Affine b = affine(scip, SCIPexprGetChildren(expr)[i], work, depth+1);
         Q scale = exact(SCIPgetCoefsExprSum(expr)[i]);
         a.constant += scale * b.constant;
         for( const auto& term : b.coefs ) a.coefs[term.first] += scale * term.second;
      }
   }
   else if( SCIPisExprProduct(scip, expr) )
   {
      Q scale = exact(SCIPgetCoefExprProduct(expr));
      bool variable = false;
      a.constant = 1;
      // Consume every child before simplifying a zero multiplier.
      for( int i = 0; i < SCIPexprGetNChildren(expr); ++i )
      {
         Affine b = affine(scip, SCIPexprGetChildren(expr)[i], work, depth+1);
         if( b.coefs.empty() ) scale *= b.constant;
         else
         {
            if( variable ) throw Refusal();
            a = b; variable = true;
         }
         check(scale);
      }
      a.constant *= scale;
      for( auto& term : a.coefs ) term.second *= scale;
   }
   else throw Refusal();
   check(a.constant);
   for( auto it = a.coefs.begin(); it != a.coefs.end(); )
   {
      check(it->second);
      if( it->second == 0 ) it = a.coefs.erase(it); else ++it;
   }
   if( a.coefs.size() > 16 ) throw Refusal();
   return a;
}
/** Admit the complete affine-plus-weighted-log source, rather than adding
 * selectors opportunistically inside an unrelated nonlinear model. */
void checkSource(SCIP* scip, SCIP_EXPR* expr, int& work, int depth)
{
   stopped(scip);
   if( ++work > MAXNODES || depth > 64 ) throw Refusal();
   if( SCIPisExprValue(scip, expr) || SCIPisExprVar(scip, expr) ) return;
   if( std::string(SCIPexprhdlrGetName(SCIPexprGetHdlr(expr))) == "log" )
   {
      (void) affine(scip, SCIPexprGetChildren(expr)[0], work, depth+1);
      return;
   }
   if( SCIPisExprProduct(scip, expr) )
   {
      int nonconstant = 0;
      for( int i = 0; i < SCIPexprGetNChildren(expr); ++i )
         nonconstant += !SCIPisExprValue(scip, SCIPexprGetChildren(expr)[i]);
      if( nonconstant > 1 ) throw Refusal();
   }
   else if( !SCIPisExprSum(scip, expr) ) throw Refusal();
   for( int i = 0; i < SCIPexprGetNChildren(expr); ++i )
      checkSource(scip, SCIPexprGetChildren(expr)[i], work, depth+1);
}
struct Plan
{
   SCIP_EXPR* logexpr;
   std::vector<SCIP_VAR*> vars;
   std::vector<double> link;
   std::vector<long long> values;
   std::vector<double> lower;
   std::vector<double> upper;
   long long offset;
};
Plan makePlan(SCIP* scip, SCIP_EXPR* expr, int& work, std::map<Q,std::pair<double,double>>& cache)
{
   stopped(scip);
   Affine a = affine(scip, SCIPexprGetChildren(expr)[0], work, 0);
   if( a.coefs.empty() ) throw Refusal();
   // Binary64 coefficients have power-of-two denominators, so the largest
   // denominator is a common denominator without a rounded division.
   cpp_int denom = denominator(a.constant);
   for( const auto& term : a.coefs ) denom = std::max(denom, denominator(term.second));
   if( boost::multiprecision::msb(denom) > 128 ) throw Refusal();
   std::vector<long long> coeffs;
   long long divisor = 0;
   for( const auto& term : a.coefs )
   {
      long long value = integer(term.second * denom, MAXCOEF);
      divisor = gcd(divisor, value); coeffs.push_back(value);
   }
   if( divisor == 0 ) throw Refusal();
   Plan plan;
   plan.logexpr = expr;
   std::set<long long> reachable{0};
   size_t v = 0;
   for( const auto& term : a.coefs )
   {
      stopped(scip);
      SCIP_VAR* var = term.first;
      if( SCIPvarGetType(var) != SCIP_VARTYPE_BINARY && SCIPvarGetType(var) != SCIP_VARTYPE_INTEGER )
         throw Refusal();
      long long lb = integer(exact(SCIPvarGetLbGlobal(var)), MAXCOEF);
      long long ub = integer(exact(SCIPvarGetUbGlobal(var)), MAXCOEF);
      if( ub < lb || ub - lb > 16 ) throw Refusal();
      long long coef = coeffs[v++] / divisor;
      plan.vars.push_back(var); plan.link.push_back(static_cast<double>(coef));
      std::set<long long> next;
      for( long long old : reachable )
         for( long long x = lb; x <= ub; ++x )
         {
            next.insert(old + coef*x);
            if( next.size() > MAXIMAGE ) throw Refusal();
         }
      reachable.swap(next);
   }
   if( reachable.size() <= 1 ) throw Refusal();
   plan.offset = *reachable.begin();
   // The native integer-log secant code requires a positive box lower bound.
   // Keep domain-hole and tiny-scale cases on the ordinary solver path.
   if( a.constant + Q(divisor)*plan.offset/denom < 1 ) throw Refusal();
   for( long long t : reachable )
   {
      stopped(scip);
      Q arg = a.constant + Q(divisor)*t/denom;
      if( arg <= 0 ) continue;
      auto entry = cache.find(arg);
      if( entry == cache.end() ) entry = cache.emplace(arg, logBounds(arg, scip)).first;
      auto bounds = entry->second;
      plan.values.push_back(t-plan.offset);
      plan.lower.push_back(bounds.first); plan.upper.push_back(bounds.second);
   }
   // Empty positive images are left to the original domain propagator.
   if( plan.values.empty() ) throw Refusal();
   return plan;
}
/** Release completed captures on native errors and C++ exceptions. Failed
 * constructor outputs remain constructor-owned; nonnull alone is not a capture.
 * Objects added to SCIP retain the problem's separate capture. */
struct InstallResources
{
   SCIP* scip;
   SCIP_VAR* selector = nullptr;
   SCIP_VAR* value = nullptr;
   SCIP_EXPR* varexpr = nullptr;
   SCIP_EXPR* equality = nullptr;
   SCIP_CONS* cons = nullptr;
   explicit InstallResources(SCIP* solver) : scip(solver) {}
   ~InstallResources()
   {
      if( cons != nullptr ) SCIP_CALL_ABORT( SCIPreleaseCons(scip, &cons) );
      if( equality != nullptr ) SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &equality) );
      if( varexpr != nullptr ) SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &varexpr) );
      if( value != nullptr ) SCIP_CALL_ABORT( SCIPreleaseVar(scip, &value) );
      if( selector != nullptr ) SCIP_CALL_ABORT( SCIPreleaseVar(scip, &selector) );
   }
};
SCIP_RETCODE addLinear(SCIP* scip, const std::string& name,
   const std::vector<SCIP_VAR*>& vars, const std::vector<double>& coefs, double lhs, double rhs)
{
   InstallResources owned(scip);
   SCIP_CONS* created = nullptr;
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &created, name.c_str(), static_cast<int>(vars.size()),
      const_cast<SCIP_VAR**>(vars.data()), const_cast<double*>(coefs.data()), lhs, rhs) );
   owned.cons = created;
   return SCIPaddCons(scip, owned.cons);
}
SCIP_RETCODE install(SCIP* scip, const Plan& p, int id)
{
   InstallResources owned(scip);
   std::string prefix = "finitelog_" + std::to_string(id) + "_";
   std::vector<SCIP_VAR*> selectors;
   for( size_t i = 0; i < p.values.size(); ++i )
   {
      std::string name = prefix + "image_" + std::to_string(i);
      SCIP_VAR* created = nullptr;
      SCIP_CALL( SCIPcreateVarBasic(scip, &created, name.c_str(), 0, 1, 0, SCIP_VARTYPE_BINARY) );
      owned.selector = created;
      SCIP_CALL( SCIPaddVar(scip, owned.selector) );
      selectors.push_back(owned.selector);
      SCIP_CALL( SCIPreleaseVar(scip, &owned.selector) );
   }
   std::string name = prefix + "value";
   SCIP_VAR* createdvalue = nullptr;
   SCIP_CALL( SCIPcreateVarBasic(scip, &createdvalue, name.c_str(),
      *std::min_element(p.lower.begin(), p.lower.end()), *std::max_element(p.upper.begin(), p.upper.end()),
      0, SCIP_VARTYPE_CONTINUOUS) );
   owned.value = createdvalue;
   SCIP_CALL( SCIPaddVar(scip, owned.value) );
   std::vector<double> ones(selectors.size(), 1.0);
   SCIP_CALL( addLinear(scip, prefix+"one", selectors, ones, 1, 1) );
   std::vector<SCIP_VAR*> vars = p.vars;
   std::vector<double> coefs = p.link;
   vars.insert(vars.end(), selectors.begin(), selectors.end());
   for( long long t : p.values ) coefs.push_back(-static_cast<double>(t));
   SCIP_CALL( addLinear(scip, prefix+"link", vars, coefs,
      static_cast<double>(p.offset), static_cast<double>(p.offset)) );
   vars = selectors; vars.push_back(owned.value);
   coefs.clear(); for( double bound : p.lower ) coefs.push_back(-bound); coefs.push_back(1);
   SCIP_CALL( addLinear(scip, prefix+"lower", vars, coefs, 0, SCIPinfinity(scip)) );
   coefs.clear(); for( double bound : p.upper ) coefs.push_back(-bound); coefs.push_back(1);
   SCIP_CALL( addLinear(scip, prefix+"upper", vars, coefs, -SCIPinfinity(scip), 0) );
   SCIP_EXPR* children[2];
   double weights[2] = {1, -1};
   SCIP_EXPR* createdvar = nullptr;
   SCIP_CALL( SCIPcreateExprVar(scip, &createdvar, owned.value, nullptr, nullptr) );
   owned.varexpr = createdvar;
   children[0] = p.logexpr; children[1] = owned.varexpr;
   SCIP_EXPR* createdequality = nullptr;
   SCIP_CALL( SCIPcreateExprSum(scip, &createdequality, 2, children, weights, 0, nullptr, nullptr) );
   owned.equality = createdequality;
   SCIP_CONS* createdcons = nullptr;
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &createdcons, (prefix+"original").c_str(), owned.equality, 0, 0) );
   owned.cons = createdcons;
   SCIP_CALL( SCIPaddCons(scip, owned.cons) );
   return SCIP_OKAY;
}
} // namespace

struct SCIP_PresolData
{
   SCIP_Bool enabled;
   SCIP_Bool done;
};
static SCIP_DECL_PRESOLCOPY(copyFinitelog)
{
   SCIP_CALL( SCIPincludePresolFinitelog(scip) );
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLFREE(freeFinitelog)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   SCIPfreeBlockMemory(scip, &data);
   SCIPpresolSetData(presol, nullptr);
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLINIT(initFinitelog)
{
   SCIPpresolGetData(presol)->done = FALSE;
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXEC(execFinitelog) try
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   *result = SCIP_DIDNOTRUN;
   if( !data->enabled ) return SCIP_OKAY;
   if( data->done || SCIPisStopped(scip) ) return SCIP_OKAY;
   data->done = TRUE;
   if( SCIPisReoptEnabled(scip) || SCIPgetNActivePricers(scip) > 0 || SCIPgetNActiveBenders(scip) > 0
      || SCIPgetNVars(scip) > 128 || SCIPgetNConss(scip) > 128 ) return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   std::vector<Plan> plans;
   std::set<SCIP_EXPR*> seen;
   std::map<Q,std::pair<double,double>> cache;
   int work = 0;
   // Complete all source and arithmetic checks before adding any formulation.
   try
   {
      std::vector<SCIP_EXPR*> stack;
      for( int c = 0; c < SCIPgetNConss(scip); ++c )
      {
         stopped(scip);
         SCIP_CONS* cons = SCIPgetConss(scip)[c];
         if( SCIPconsIsModifiable(cons) ) return SCIP_OKAY;
         if( std::string(SCIPconshdlrGetName(SCIPconsGetHdlr(cons))) == "nonlinear" )
         {
            checkSource(scip, SCIPgetExprNonlinear(cons), work, 0);
            stack.push_back(SCIPgetExprNonlinear(cons));
         }
      }
      while( !stack.empty() )
      {
         stopped(scip);
         SCIP_EXPR* expr = stack.back(); stack.pop_back();
         if( !seen.insert(expr).second ) continue;
         if( ++work > MAXNODES ) throw Refusal();
         if( std::string(SCIPexprhdlrGetName(SCIPexprGetHdlr(expr))) == "log" )
         {
            plans.push_back(makePlan(scip, expr, work, cache));
            if( plans.size() > MAXGROUPS ) throw Refusal();
         }
         for( int i = 0; i < SCIPexprGetNChildren(expr); ++i )
            stack.push_back(SCIPexprGetChildren(expr)[i]);
      }
   }
   catch( const Refusal& ) { return SCIP_OKAY; }
   if( SCIPisStopped(scip) ) return SCIP_OKAY;
   int installed = 0;
   for( size_t i = 0; i < plans.size(); ++i )
   {
      // Complete a started formulation atomically; each has at most32 selectors.
      if( SCIPisStopped(scip) ) break;
      SCIP_CALL( install(scip, plans[i], static_cast<int>(i)) );
      *naddconss += 5;
      ++installed;
   }
   if( installed > 0 )
   {
      SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, nullptr,
         "finite log images: added %d exact image links and outward log tables\n", installed);
      *result = SCIP_SUCCESS;
   }
   return SCIP_OKAY;
}
catch( const std::bad_alloc& )
{
   return SCIP_NOMEMORY;
}
SCIP_RETCODE SCIPincludePresolFinitelog(SCIP* scip)
{
   SCIP_PRESOL* presol = nullptr;
   SCIP_PRESOLDATA* data = nullptr;
   SCIP_CALL( SCIPallocBlockMemory(scip, &data) );
   data->enabled = FALSE; data->done = FALSE;
   SCIP_RETCODE retcode = SCIPincludePresolBasic(scip, &presol, "finitelog", "bounded affine integer log images",
      9000001, 1, SCIP_PRESOLTIMING_FAST, execFinitelog, data);
   if( retcode != SCIP_OKAY )
   {
      SCIPfreeBlockMemory(scip, &data);
      return retcode;
   }
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, copyFinitelog) );
   SCIP_CALL( SCIPsetPresolFree(scip, presol, freeFinitelog) );
   SCIP_CALL( SCIPsetPresolInit(scip, presol, initFinitelog) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/finitelog/enabled",
      "add redundant finite-image tables for bounded affine integer logarithms", &data->enabled,
      FALSE, FALSE, nullptr, nullptr) );
   return SCIP_OKAY;
}

#else
/** Keep ordinary builds usable when the optional exact arithmetic is absent. */
static SCIP_DECL_PARAMCHGD(paramChgdFinitelogUnavailable)
{
   if( SCIPparamGetBool(param) )
   {
      SCIPerrorMessage("finite log images require Boost headers; rebuild with Boost support\n");
      SCIP_CALL( SCIPsetBoolParam(scip, SCIPparamGetName(param), FALSE) );
      return SCIP_INVALIDCALL;
   }
   return SCIP_OKAY;
}
SCIP_RETCODE SCIPincludePresolFinitelog(SCIP* scip)
{
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/finitelog/enabled",
      "add finite affine integer log images (requires Boost)", nullptr, FALSE, FALSE,
      paramChgdFinitelogUnavailable, nullptr) );
   return SCIP_OKAY;
}
#endif
