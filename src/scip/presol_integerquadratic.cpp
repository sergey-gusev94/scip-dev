/**@file presol_integerquadratic.cpp
 * @brief Exact small integer quadratic optimization by bounded LDL sphere enumeration.
 *
 * The only reduction fixes integer coordinates to a checked globally optimal
 * feasible point. An incomplete search, unsupported source, or arithmetic/work
 * cap produces no reduction. Source binary64 numbers are exact dyadic rationals.
 * The solver accepts points within its feasibility tolerance, so a row test that
 * cannot separate exact feasibility from a clear violation also refuses.
 */
#include "scip/presol_integerquadratic.h"
#ifdef SCIP_WITH_INTEGERQUADRATIC
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/optimum_publication.h"
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <limits>
#include <map>
#include <new>
#include <string>
#include <vector>
#if defined(__GLIBC__)
#include <gnu/libc-version.h>
#endif
#if defined(__x86_64__)
#include <xmmintrin.h>
#endif

namespace
{
using Integer = boost::multiprecision::cpp_int;
using Rational = boost::multiprecision::cpp_rational;
using Key = std::vector<int>;
using Polynomial = std::map<Key, Rational>;
struct Decline {};

/** A copied plugin keeps its provenance even in a fresh depth-zero problem. */
struct IntegerquadraticData
{
   bool copied = false;
};

/** All arithmetic is bounded, including source expansion. */
struct Work
{
   unsigned operations = 0;
   SCIP* scip = nullptr;
   void tick()
   {
      if( ++operations > 200000 ) throw Decline();
      if( scip != nullptr && operations % 256 == 0 && SCIPisStopped(scip) ) throw Decline();
   }
   Rational checked(const Rational& value)
   {
      tick();
      Integer num = numerator(value);
      if( num < 0 ) num = -num;
      if( (num != 0 && boost::multiprecision::msb(num) >= 4096)
         || boost::multiprecision::msb(denominator(value)) >= 4096 ) throw Decline();
      return value;
   }
};

/** frexp preserves every finite binary64 coefficient, including subnormals. */
Rational exact(double value, Work& work)
{
   if( !std::isfinite(value) ) throw Decline();
   if( value == 0.0 ) return 0;
   int exponent;
   double mantissa = std::frexp(value, &exponent);
   Integer num = static_cast<long long>(std::ldexp(mantissa, 53));
   exponent -= 53;
   return work.checked(exponent >= 0 ? Rational(num << exponent) : Rational(num, Integer(1) << -exponent));
}

void add(Polynomial& target, const Key& key, const Rational& value, Work& work)
{
   Rational updated = work.checked(target[key] + value);
   if( updated == 0 ) target.erase(key);
   else target[key] = updated;
   if( target.size() > 78 ) throw Decline();
}

Polynomial scale(const Polynomial& source, const Rational& coefficient, Work& work)
{
   Polynomial result;
   for( const auto& term : source ) add(result, term.first, work.checked(term.second * coefficient), work);
   return result;
}

Polynomial product(const Polynomial& lhs, const Polynomial& rhs, Work& work)
{
   Polynomial result;
   for( const auto& a : lhs ) for( const auto& b : rhs )
   {
      if( a.first.size() + b.first.size() > 2 ) throw Decline();
      Key key = a.first;
      key.insert(key.end(), b.first.begin(), b.first.end());
      std::sort(key.begin(), key.end());
      add(result, key, work.checked(a.second * b.second), work);
   }
   return result;
}

/** Parse every operand even when multiplied by zero: hidden domains may not disappear. */
Polynomial capture(SCIP* scip, SCIP_EXPR* expression, const std::vector<SCIP_VAR*>& variables, Work& work, int depth=0)
{
   work.tick();
   if( depth > 64 ) throw Decline();
   Polynomial result;
   if( SCIPisExprValue(scip, expression) ) add(result, {}, exact(SCIPgetValueExprValue(expression), work), work);
   else if( SCIPisExprVar(scip, expression) )
   {
      auto found = std::find(variables.begin(), variables.end(), SCIPgetVarExprVar(expression));
      if( found == variables.end() ) throw Decline();
      add(result, {static_cast<int>(found-variables.begin())}, 1, work);
   }
   else if( SCIPisExprSum(scip, expression) )
   {
      add(result, {}, exact(SCIPgetConstantExprSum(expression), work), work);
      for( int i=0; i<SCIPexprGetNChildren(expression); ++i )
      {
         Polynomial child = capture(scip, SCIPexprGetChildren(expression)[i], variables, work, depth+1);
         Rational coefficient = exact(SCIPgetCoefsExprSum(expression)[i], work);
         for( const auto& term : child ) add(result, term.first, work.checked(coefficient*term.second), work);
      }
   }
   else if( SCIPisExprProduct(scip, expression) )
   {
      add(result, {}, exact(SCIPgetCoefExprProduct(expression), work), work);
      for( int i=0; i<SCIPexprGetNChildren(expression); ++i )
      {
         Polynomial child = capture(scip, SCIPexprGetChildren(expression)[i], variables, work, depth+1);
         result = product(result, child, work);
      }
   }
   else if( SCIPisExprPower(scip, expression) )
   {
      double exponent = SCIPgetExponentExprPow(expression);
      if( exponent != 0.0 && exponent != 1.0 && exponent != 2.0 ) throw Decline();
      Polynomial child = capture(scip, SCIPexprGetChildren(expression)[0], variables, work, depth+1);
      if( exponent == 0.0 ) add(result, {}, 1, work);
      else result = exponent == 1.0 ? child : product(child, child, work);
   }
   else throw Decline();
   return result;
}

Rational evaluate(const Polynomial& poly, const std::vector<Rational>& point, Work& work)
{
   Rational result = 0;
   for( const auto& term : poly )
   {
      Rational value = term.second;
      for( int i : term.first ) value = work.checked(value * point[i]);
      result = work.checked(result + value);
   }
   return result;
}

long long floorInteger(const Rational& value)
{
   Integer quotient = numerator(value) / denominator(value);
   if( value < 0 && numerator(value) % denominator(value) != 0 ) --quotient;
   if( quotient < -2000000 || quotient > 2000000 ) throw Decline();
   return quotient.convert_to<long long>();
}

struct CapturedRow
{
   Polynomial polynomial;
   double lhs, rhs;
};

/** The same grammar owns both original capture and live transformed validation. */
CapturedRow captureRow(SCIP* scip, SCIP_CONS* cons, const std::vector<SCIP_VAR*>& variables, Work& work)
{
   if( SCIPconsIsModifiable(cons) || SCIPconsIsLocal(cons) ) throw Decline();
   CapturedRow result;
   const char* name=SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
   if( std::string(name)=="nonlinear" )
   {
      result.polynomial=capture(scip,SCIPgetExprNonlinear(cons),variables,work);
      result.lhs=SCIPgetLhsNonlinear(cons); result.rhs=SCIPgetRhsNonlinear(cons);
   }
   else if( std::string(name)=="linear" )
   {
      result.lhs=SCIPgetLhsLinear(scip,cons); result.rhs=SCIPgetRhsLinear(scip,cons);
      for( int j=0; j<SCIPgetNVarsLinear(scip,cons); ++j )
      {
         auto found=std::find(variables.begin(),variables.end(),SCIPgetVarsLinear(scip,cons)[j]);
         if( found==variables.end() ) throw Decline();
         add(result.polynomial,{static_cast<int>(found-variables.begin())},exact(SCIPgetValsLinear(scip,cons)[j],work),work);
      }
   }
   else throw Decline();
   return result;
}

/** Binary64 arithmetic with round-to-nearest and gradual underflow. */
bool standardRowArithmetic()
{
#if defined(__x86_64__) && !defined(__FAST_MATH__)
   return std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53
      && FLT_EVAL_METHOD==0 && std::fegetround()==FE_TONEAREST && (_mm_getcsr() & 0xe040)==0;
#else
   return false;
#endif
}

/** Same glibc pow premise as integer-energy. */
bool powLibrary()
{
#if defined(__GLIBC__)
   unsigned major=0, minor=0;
   return std::sscanf(gnu_get_libc_version(),"%u.%u",&major,&minor)==2 && major==2 && minor>=34 && minor<=39;
#else
   return false;
#endif
}

/** Bounds on the exact magnitude and the binary64 evaluation error on a box. */
struct Enclosure
{
   Rational magnitude, error;
};

const Rational UNIT(1, Integer(1) << 53);
const Rational TINY(1, Integer(1) << 1074);

/** Round up to keep the rationals small across a long chain of operations. */
Rational roundUp(const Rational& value, Work& work)
{
   double upper=value.convert_to<double>();
   while( exact(upper,work)<value ) upper=std::nextafter(upper,INFINITY);
   return exact(upper,work);
}

Enclosure accumulate(const Enclosure& a, const Enclosure& b, bool multiply, Work& work,
   const Rational& unit=UNIT)
{
   Rational magnitude, propagation, computed;
   if( multiply )
   {
      magnitude=a.magnitude*b.magnitude;
      propagation=a.magnitude*b.error+b.magnitude*a.error+a.error*b.error;
      computed=magnitude+propagation;
   }
   else
   {
      magnitude=a.magnitude+b.magnitude;
      propagation=a.error+b.error;
      computed=magnitude+propagation;
   }
   if( computed>Rational(std::numeric_limits<double>::max())/2 ) throw Decline();
   return {roundUp(magnitude,work),roundUp(propagation+unit*computed+TINY,work)};
}

Enclosure rowConstant(double value, Work& work)
{
   return {abs(exact(value,work)),0};
}

Enclosure rowCoordinate(SCIP_VAR* var, const std::vector<SCIP_VAR*>& variables,
   const std::vector<Rational>& box, Work& work)
{
   work.tick();
   auto found=std::find(variables.begin(),variables.end(),var);
   if( found==variables.end() ) throw Decline();
   return {box[found-variables.begin()],0};
}

/** Follow the original handler's sum and product order before collecting any terms. */
Enclosure expressionError(SCIP* scip, SCIP_EXPR* expr, const std::vector<SCIP_VAR*>& variables,
   const std::vector<Rational>& box, Work& work, int depth=0)
{
   work.tick();
   if( depth>64 ) throw Decline();
   if( SCIPisExprValue(scip,expr) ) return rowConstant(SCIPgetValueExprValue(expr),work);
   if( SCIPisExprVar(scip,expr) ) return rowCoordinate(SCIPgetVarExprVar(expr),variables,box,work);
   SCIP_EXPR** children=SCIPexprGetChildren(expr);
   if( SCIPisExprPower(scip,expr) )
   {
      Enclosure base=expressionError(scip,children[0],variables,box,work,depth+1);
      double exponent=SCIPgetExponentExprPow(expr);
      if( exponent==0.0 ) return {1,0};
      if( !powLibrary() ) throw Decline();
      if( exponent==1.0 ) return accumulate(base,{1,0},true,work,64*UNIT);
      if( exponent==2.0 ) return accumulate(base,base,true,work,64*UNIT);
      throw Decline();
   }
   bool sum=SCIPisExprSum(scip,expr);
   if( !sum && !SCIPisExprProduct(scip,expr) ) throw Decline();
   Enclosure result=rowConstant(sum ? SCIPgetConstantExprSum(expr) : SCIPgetCoefExprProduct(expr),work);
   for( int i=0; i<SCIPexprGetNChildren(expr); ++i )
   {
      Enclosure child=expressionError(scip,children[i],variables,box,work,depth+1);
      if( sum ) child=accumulate(rowConstant(SCIPgetCoefsExprSum(expr)[i],work),child,true,work);
      result=accumulate(result,child,!sum,work);
   }
   return result;
}

Rational rowEvaluationError(SCIP* scip, SCIP_CONS* cons, const std::vector<SCIP_VAR*>& variables,
   const std::vector<Rational>& box, Work& work)
{
   if( std::string(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)))=="nonlinear" )
      return expressionError(scip,SCIPgetExprNonlinear(cons),variables,box,work).error;
   Enclosure result{0,0};
   for( int j=0; j<SCIPgetNVarsLinear(scip,cons); ++j )
   {
      Enclosure term=accumulate(rowConstant(SCIPgetValsLinear(scip,cons)[j],work),
         rowCoordinate(SCIPgetVarsLinear(scip,cons)[j],variables,box,work),true,work);
      result=accumulate(result,term,false,work);
   }
   // SCIP clamps linear activity at its infinity value before comparing it to the side.
   if( result.magnitude+result.error >= exact(SCIPinfinity(scip),work) ) throw Decline();
   return result.error;
}

/** One side of a source row: activity <= side. */
struct SidedRow
{
   Polynomial activity;
   Rational side;
   Rational evaluationerror;
};

/** Bounds how far a row of degree at most two, all that capture admits, can move
 *  when each coordinate of the point shifts by at most shift. */
Rational shiftBound(const Polynomial& activity, const std::vector<Rational>& point, const Rational& shift, Work& work)
{
   Rational bound=0;
   for( const auto& term : activity )
   {
      if( term.first.empty() ) continue;
      Rational moved=shift;
      if( term.first.size()==2 )
         moved=work.checked(shift*(abs(point[term.first[0]])+abs(point[term.first[1]])+shift));
      bound=work.checked(bound+abs(term.second)*moved);
   }
   return bound;
}

struct Source
{
   std::vector<SCIP_VAR*> variables;
   std::vector<long long> lower, upper;
   Polynomial objective;
   std::vector<SidedRow> rows;
   Rational feastol, integrality;
   std::vector<Polynomial> sourceinequalities; // Includes both sides and the carrier row.
   SCIP_VAR* carrier=nullptr;
   Polynomial carrierbody;
   Rational carriercoefficient, carrierrhs;
};

/** A proof over explicit rows cannot own arbitrary rowless constraint semantics. */
void requireOrdinaryHandlers(SCIP* scip,Work& work)
{
   for( int i=0; i<SCIPgetNConshdlrs(scip); ++i )
   {
      work.tick();
      SCIP_CONSHDLR* handler=SCIPgetConshdlrs(scip)[i];
      if( SCIPconshdlrNeedsCons(handler) ) continue;
      std::string name=SCIPconshdlrGetName(handler);
      // Native integrality, fixed variables and ordinary decomposition checks
      // add no unknown feasibility oracle to the supported explicit source.
      if( name!="integral" && name!="fixedvar" && name!="components" && name!="countsols"
         && name!="benders" && name!="benderslp" && name!="exactsol" ) throw Decline();
      if( name=="countsols" )
      {
         SCIP_Bool counting;
         if( SCIPgetBoolParam(scip,"constraints/countsols/active",&counting)!=SCIP_OKAY || counting ) throw Decline();
      }
   }
}

/** The exclusion margin assumes SCIP's default row checks. */
void requireDefaultRowChecks(SCIP* scip)
{
   SCIP_Bool checkrelmaxabs;
   if( SCIPgetBoolParam(scip,"constraints/linear/checkrelmaxabs",&checkrelmaxabs)!=SCIP_OKAY || checkrelmaxabs ) throw Decline();
}

/** The binary64 point nearest to the box, on the outside integer's side, that SCIP's integrality check
 *  accepts as that integer. Its rounding can accept a point beyond outside + feastol, so first step toward
 *  the box while integrality holds, otherwise retreat until it holds. */
double acceptedNeighbor(SCIP* scip,long long outside,double towardbox)
{
   const double middle=static_cast<double>(outside)+towardbox/2;
   double point=static_cast<double>(outside)+std::copysign(SCIPfeastol(scip),towardbox);
   if( SCIPisFeasIntegral(scip,point) )
   {
      for( int step=0; step<64; ++step )
      {
         const double next=std::nextafter(point,towardbox*HUGE_VAL);
         if( (towardbox>0 ? next>=middle : next<=middle) || !SCIPisFeasIntegral(scip,next) )
            break;
         point=next;
      }
   }
   else
      for( int step=0; step<64 && !SCIPisFeasIntegral(scip,point); ++step )
         point=std::nextafter(point,-towardbox*HUGE_VAL);
   return point;
}

/** SCIP compares bounds relatively, feastol * max(1, |x|, |b|), and the original check keeps declared
 *  fractional bounds: it can accept points next to the integer outside the searched box. Such points are not
 *  exactly feasible, so the exact-optimum exception would allow the fixing; refuse anyway, so that the search
 *  covers every integer neighborhood SCIP accepts. Bound checks are monotone, so the integral-within-
 *  tolerance point closest to the box decides. */
void requireSearchedRange(SCIP* scip,double lb,double ub,long long lower,long long upper)
{
   if( (!SCIPisInfinity(scip,-lb) && SCIPisFeasGE(scip,acceptedNeighbor(scip,lower-1,1.0),lb))
      || (!SCIPisInfinity(scip,ub) && SCIPisFeasLE(scip,acceptedNeighbor(scip,upper+1,-1.0),ub)) )
      throw Decline();
}

/** Supports a direct linear objective or one free continuous objective carrier. */
Source source(SCIP* scip, Work& work)
{
   Source result;
   result.feastol = exact(SCIPfeastol(scip),work);
   int count = SCIPgetNOrigVars(scip);
   if( !standardRowArithmetic() || SCIPisExact(scip) || count < 1 || count > 11 || SCIPgetNOrigConss(scip) > 24 || SCIPgetNActivePricers(scip) != 0
      || SCIPgetNActiveBenders(scip) != 0 ) throw Decline();
   requireDefaultRowChecks(scip);
   requireOrdinaryHandlers(scip,work);
   SCIP_VAR* carrier = nullptr;
   for( int i=0; i<count; ++i )
   {
      SCIP_VAR* variable = SCIPgetOrigVars(scip)[i];
      if( SCIPvarGetHolelistOriginal(variable)!=nullptr ) throw Decline();
      if( SCIPvarGetType(variable) == SCIP_VARTYPE_CONTINUOUS )
      {
         if( carrier != nullptr || SCIPvarGetObj(variable) == 0.0
            || SCIPvarGetImplType(variable)!=SCIP_IMPLINTTYPE_NONE
            || !SCIPisInfinity(scip, -SCIPvarGetLbOriginal(variable))
            || !SCIPisInfinity(scip, SCIPvarGetUbOriginal(variable)) ) throw Decline();
         carrier = variable;
      }
      else
      {
         if( SCIPvarGetType(variable) != SCIP_VARTYPE_INTEGER && SCIPvarGetType(variable) != SCIP_VARTYPE_BINARY ) throw Decline();
         double lb = SCIPvarGetLbOriginal(variable), ub = SCIPvarGetUbOriginal(variable);
         if( !std::isfinite(lb) || !std::isfinite(ub) || lb < -1000000 || ub > 1000000
            || std::ceil(lb) > std::floor(ub) ) throw Decline();
         result.variables.push_back(variable);
         result.lower.push_back(static_cast<long long>(std::ceil(lb)));
         result.upper.push_back(static_cast<long long>(std::floor(ub)));
         requireSearchedRange(scip,lb,ub,result.lower.back(),result.upper.back());
      }
   }
   int n = static_cast<int>(result.variables.size());
   if( n < 1 || n > 10 ) throw Decline();
   std::vector<SCIP_VAR*> all = result.variables;
   if( carrier != nullptr ) all.push_back(carrier);
   long long largest=0;
   for( int i=0; i<n; ++i )
      largest=std::max({largest,std::abs(result.lower[i]),std::abs(result.upper[i])});
   /* An accepted integer value x satisfies x - floor(x + tau) <= tau in
    * binary64, so its distance to an integer is at most iota. */
   result.integrality=result.feastol*(1+2*UNIT)+UNIT*(largest+1);
   std::vector<Rational> box;
   for( int i=0; i<n; ++i )
      box.push_back(std::max(std::abs(result.lower[i]),std::abs(result.upper[i]))+result.integrality);
   Rational sign = SCIPgetObjsense(scip) == SCIP_OBJSENSE_MINIMIZE ? 1 : -1;
   add(result.objective, {}, work.checked(sign*exact(SCIPgetOrigObjoffset(scip),work)), work);
   for( int i=0; i<n; ++i ) add(result.objective, {i}, work.checked(sign*exact(SCIPvarGetObj(all[i]),work)), work);
   result.carrier=carrier;
   bool carrierfound = carrier == nullptr;
   for( int i=0; i<SCIPgetNOrigConss(scip); ++i )
   {
      SCIP_CONS* cons = SCIPgetOrigConss(scip)[i];
      CapturedRow captured=captureRow(scip,cons,all,work);
      Polynomial poly=captured.polynomial;
      double lhs=captured.lhs,rhs=captured.rhs;
      if( !SCIPisInfinity(scip,rhs) )
      {
         Polynomial inequality=poly; add(inequality,{},-exact(rhs,work),work);
         result.sourceinequalities.push_back(inequality);
      }
      if( !SCIPisInfinity(scip,-lhs) )
      {
         Polynomial inequality=scale(poly,-1,work); add(inequality,{},exact(lhs,work),work);
         result.sourceinequalities.push_back(inequality);
      }
      bool hascarrier = false;
      for( const auto& term : poly ) if( std::find(term.first.begin(),term.first.end(),n) != term.first.end() ) hascarrier = true;
      if( hascarrier )
      {
         if( carrierfound || carrier == nullptr || poly.count({n}) == 0 ) throw Decline();
         for( const auto& term : poly ) if( term.first.size() == 2
            && std::find(term.first.begin(),term.first.end(),n) != term.first.end() ) throw Decline();
         // Orient a one-sided carrier row to <=. Equalities and ranged rows decline.
         if( SCIPisInfinity(scip,-lhs) && !SCIPisInfinity(scip,rhs) ) {}
         else if( !SCIPisInfinity(scip,-lhs) && SCIPisInfinity(scip,rhs) )
         { poly = scale(poly,-1,work); rhs = -lhs; }
         else throw Decline();
         Rational coefficient = poly.at({n});
         Rational factor = work.checked(-sign*exact(SCIPvarGetObj(carrier),work)/coefficient);
         if( factor <= 0 ) throw Decline();
         poly.erase({n});
         result.carrierbody=poly;
         result.carriercoefficient=coefficient;
         result.carrierrhs=exact(rhs,work);
         add(poly, {}, -result.carrierrhs, work);
         Polynomial normalized = scale(poly,factor,work);
         for( const auto& term : normalized ) add(result.objective,term.first,term.second,work);
         carrierfound = true;
      }
      else
      {
         if( SCIPisInfinity(scip,rhs) && SCIPisInfinity(scip,-lhs) ) continue;
         Rational error=rowEvaluationError(scip,cons,result.variables,box,work);
         if( !SCIPisInfinity(scip,rhs) ) result.rows.push_back({poly,exact(rhs,work),error});
         if( !SCIPisInfinity(scip,-lhs) ) result.rows.push_back({scale(poly,-1,work),work.checked(-exact(lhs,work)),error});
      }
   }
   if( !carrierfound ) throw Decline();
   return result;
}

/** Complete enumeration of every feasible point with objective strictly below an incumbent. */
std::vector<Rational> minimize(const Source& input, Work& work)
{
   int n=static_cast<int>(input.variables.size());
   std::vector<std::vector<Rational>> matrix(n,std::vector<Rational>(n,0));
   std::vector<std::vector<Rational>> lower(n,std::vector<Rational>(n,0));
   std::vector<Rational> linear(n,0), diagonal(n), center(n), temporary(n);
   for( const auto& term : input.objective )
   {
      if( term.first.size() == 1 ) linear[term.first[0]] += term.second;
      else if( term.first.size() == 2 )
      {
         int i=term.first[0],j=term.first[1];
         if( i==j ) matrix[i][i] += term.second;
         else { matrix[i][j] += term.second/2; matrix[j][i] += term.second/2; }
      }
   }
   for( int k=0; k<n; ++k )
   {
      Rational pivot=matrix[k][k];
      for( int j=0; j<k; ++j ) pivot=work.checked(pivot-lower[k][j]*lower[k][j]*diagonal[j]);
      if( pivot <= 0 ) throw Decline();
      diagonal[k]=pivot; lower[k][k]=1;
      for( int i=k+1; i<n; ++i )
      {
         Rational value=matrix[i][k];
         for( int j=0; j<k; ++j ) value=work.checked(value-lower[i][j]*lower[k][j]*diagonal[j]);
         lower[i][k]=work.checked(value/pivot);
      }
   }
   // Solve A*z=-b/2 using L, D, L^T.
   for( int i=0; i<n; ++i )
   {
      Rational value=-linear[i]/2;
      for( int j=0; j<i; ++j ) value=work.checked(value-lower[i][j]*temporary[j]);
      temporary[i]=value;
   }
   for( int i=0; i<n; ++i ) temporary[i]=work.checked(temporary[i]/diagonal[i]);
   for( int i=n-1; i>=0; --i )
   {
      Rational value=temporary[i];
      for( int j=i+1; j<n; ++j ) value=work.checked(value-lower[j][i]*center[j]);
      center[i]=value;
   }
   Rational continuous=evaluate(input.objective,center,work);
   // Exactly satisfied: accept. Otherwise exclude only what the solver cannot accept.
   // It takes a coordinate within the integrality allowance of the integer and a row
   // within feastol*magnitude (the relative SCIPisFeasLE, the widest default row check),
   // with slack for the comparison arithmetic. Include movement and evaluation error
   // both in the violation and in the magnitude used by the comparison.
   auto feasible = [&](const std::vector<Rational>& point)
   {
      bool withinmargin=false;
      for( const auto& row : input.rows )
      {
         Rational activity=evaluate(row.activity,point,work);
         if( activity<=row.side ) continue;
         Rational error=shiftBound(row.activity,point,input.integrality,work)+row.evaluationerror;
         Rational magnitude=std::max({Rational(1),Rational(abs(activity)+error),Rational(abs(row.side))});
         Rational margin=work.checked(2*input.feastol*magnitude+error+TINY);
         if( work.checked(activity-row.side) > margin ) return false;
         withinmargin=true;
      }
      if( withinmargin ) throw Decline();
      return true;
   };
   std::vector<Rational> point(n), winner;
   Rational best;
   // Vertices of the center's adjacent integer cell, clipped to the box.
   std::vector<std::vector<long long>> choices(n);
   for( int i=0; i<n; ++i )
   {
      long long below=floorInteger(center[i]);
      choices[i].push_back(std::max(input.lower[i],std::min(input.upper[i],below)));
      long long above=std::max(input.lower[i],std::min(input.upper[i],below+1));
      if( above != choices[i][0] ) choices[i].push_back(above);
   }
   unsigned combinations=1;
   for( const auto& choice : choices ) combinations*=static_cast<unsigned>(choice.size());
   for( unsigned mask=0; mask<combinations; ++mask )
   {
      unsigned rest=mask;
      for( int i=0; i<n; ++i ) { point[i]=choices[i][rest%choices[i].size()]; rest/=static_cast<unsigned>(choices[i].size()); }
      if( feasible(point) )
      {
         Rational value=evaluate(input.objective,point,work);
         winner=point; best=value; break;
      }
   }
   if( winner.empty() ) throw Decline();
   unsigned nodes=0;
   auto visit = [&](auto&& self,int k,const Rational& used) -> void
   {
      work.tick();
      if( k<0 )
      {
         Rational value=evaluate(input.objective,point,work);
         if( value != continuous+used ) throw Decline(); // Independent arithmetic identity.
         if( value<best && feasible(point) ) { best=value; winner=point; }
         return;
      }
      Rational localcenter=center[k];
      for( int i=k+1; i<n; ++i ) localcenter=work.checked(localcenter-lower[i][k]*(point[i]-center[i]));
      long long left=std::min(input.upper[k],floorInteger(localcenter));
      long long right=std::max(input.lower[k],left+1);
      if( left<input.lower[k] ) left=input.lower[k]-1;
      bool leftdone=left<input.lower[k],rightdone=right>input.upper[k];
      while( !leftdone || !rightdone )
      {
         if( ++nodes>16384 ) throw Decline();
         bool takeleft=rightdone || (!leftdone && Rational(left)-localcenter >= localcenter-Rational(right));
         long long value=takeleft ? left-- : right++;
         Rational displacement=work.checked(Rational(value)-localcenter);
         Rational cost=work.checked(diagonal[k]*displacement*displacement);
         if( used+cost>=best-continuous )
         {
            if( takeleft ) leftdone=true; else rightdone=true;
         }
         else { point[k]=value; self(self,k-1,work.checked(used+cost)); }
         leftdone=leftdone || left<input.lower[k]; rightdone=rightdone || right>input.upper[k];
      }
   };
   visit(visit,n-1,0);
   if( !feasible(winner) || evaluate(input.objective,winner,work)!=best ) throw Decline();
   return winner;
}

/** Keep the explicit floating replay away from native invalid/range values.
 *  This is a conservative finite-arithmetic guard, not a bit-identical native
 *  expression evaluator or a replacement for the exact polynomial proof. */
double finiteReplay(double value)
{
   if( !std::isfinite(value) || std::fabs(value)>=SCIP_INVALID ) throw Decline();
   return value;
}

/** Look up a declared coordinate without evaluating any variable/plugin callback. */
double replayCoordinate(SCIP_VAR* variable,const std::vector<SCIP_VAR*>& variables,
   const std::vector<double>& point,Work& work)
{
   for( size_t i=0; i<variables.size(); ++i )
   {
      work.tick();
      if( variables[i]==variable ) return point[i];
   }
   throw Decline();
}

/** Replay actual supported AST children, even under a zero multiplier/power.
 *  Charge each node and edge before recursion; no pending-child buffer grows
 *  ahead of the shared work cap. No expression-handler callbacks are invoked. */
double replayExpression(SCIP* scip,SCIP_EXPR* expression,const std::vector<SCIP_VAR*>& variables,
   const std::vector<double>& point,Work& work,int depth=0)
{
   work.tick();
   if( depth>64 ) throw Decline();
   int nchildren=SCIPexprGetNChildren(expression);
   SCIP_EXPR** children=SCIPexprGetChildren(expression);
   if( SCIPisExprValue(scip,expression) )
   {
      if( nchildren!=0 ) throw Decline();
      return finiteReplay(SCIPgetValueExprValue(expression));
   }
   if( SCIPisExprVar(scip,expression) )
   {
      if( nchildren!=0 ) throw Decline();
      return replayCoordinate(SCIPgetVarExprVar(expression),variables,point,work);
   }
   if( SCIPisExprSum(scip,expression) )
   {
      double value=finiteReplay(SCIPgetConstantExprSum(expression));
      for( int i=0; i<nchildren; ++i )
      {
         double coefficient=finiteReplay(SCIPgetCoefsExprSum(expression)[i]);
         work.tick();
         double child=replayExpression(scip,children[i],variables,point,work,depth+1);
         double term=finiteReplay(coefficient*child);
         value=finiteReplay(value+term);
      }
      return value;
   }
   if( SCIPisExprProduct(scip,expression) )
   {
      double value=finiteReplay(SCIPgetCoefExprProduct(expression));
      for( int i=0; i<nchildren; ++i )
      {
         work.tick();
         double child=replayExpression(scip,children[i],variables,point,work,depth+1);
         value=finiteReplay(value*child);
      }
      return value;
   }
   if( SCIPisExprPower(scip,expression) && nchildren==1 )
   {
      double exponent=SCIPgetExponentExprPow(expression);
      if( exponent!=0.0 && exponent!=1.0 && exponent!=2.0 ) throw Decline();
      work.tick();
      double base=replayExpression(scip,children[0],variables,point,work,depth+1);
      return exponent==0.0 ? 1.0 : (exponent==1.0 ? base : finiteReplay(base*base));
   }
   throw Decline();
}

/** Inspect retained original and live rows at the same converted point.
 *  These scalar feasibility comparisons are pure numeric SCIP APIs; arbitrary
 *  conshdlr checking, native expression evaluation and solution callbacks are
 *  deliberately not part of this publication boundary. */
void replayRows(SCIP* scip,SCIP_CONS** constraints,int nconstraints,
   const std::vector<SCIP_VAR*>& variables,const std::vector<double>& point,Work& work)
{
   for( int i=0; i<nconstraints; ++i )
   {
      work.tick();
      SCIP_CONS* cons=constraints[i];
      std::string handler=SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      double value=0.0,lhs,rhs;
      if( handler=="nonlinear" )
      {
         value=replayExpression(scip,SCIPgetExprNonlinear(cons),variables,point,work);
         lhs=SCIPgetLhsNonlinear(cons); rhs=SCIPgetRhsNonlinear(cons);
      }
      else if( handler=="linear" )
      {
         lhs=SCIPgetLhsLinear(scip,cons); rhs=SCIPgetRhsLinear(scip,cons);
         for( int j=0; j<SCIPgetNVarsLinear(scip,cons); ++j )
         {
            work.tick();
            double coefficient=finiteReplay(SCIPgetValsLinear(scip,cons)[j]);
            double coordinate=replayCoordinate(SCIPgetVarsLinear(scip,cons)[j],variables,point,work);
            double term=finiteReplay(coefficient*coordinate);
            value=finiteReplay(value+term);
         }
      }
      else throw Decline();
      if( !std::isfinite(lhs) || !std::isfinite(rhs)
         || (!SCIPisInfinity(scip,-lhs) && !SCIPisFeasGE(scip,value,lhs))
         || (!SCIPisInfinity(scip,rhs) && !SCIPisFeasLE(scip,value,rhs)) ) throw Decline();
   }
}

/** The exact winner must also admit a finite, numerically feasible raw replay. */
void replayWitness(SCIP* scip,const std::vector<SCIP_VAR*>& original,
   const std::vector<SCIP_VAR*>& transformed,const std::vector<Rational>& fullpoint,Work& work)
{
   std::vector<double> point;
   for( size_t i=0; i<fullpoint.size(); ++i )
   {
      work.tick();
      double value=finiteReplay(fullpoint[i].convert_to<double>());
      point.push_back(value);
      double bounds[6]={SCIPvarGetLbOriginal(original[i]),SCIPvarGetUbOriginal(original[i]),
         SCIPvarGetLbGlobal(transformed[i]),SCIPvarGetUbGlobal(transformed[i]),
         SCIPvarGetLbLocal(transformed[i]),SCIPvarGetUbLocal(transformed[i])};
      for( int pair=0; pair<3; ++pair )
      {
         work.tick();
         double lb=bounds[2*pair],ub=bounds[2*pair+1];
         if( !std::isfinite(lb) || !std::isfinite(ub)
            || (!SCIPisInfinity(scip,-lb) && !SCIPisFeasGE(scip,value,lb))
            || (!SCIPisInfinity(scip,ub) && !SCIPisFeasLE(scip,value,ub)) ) throw Decline();
      }
   }
   replayRows(scip,SCIPgetOrigConss(scip),SCIPgetNOrigConss(scip),original,point,work);
   replayRows(scip,SCIPgetConss(scip),SCIPgetNConss(scip),transformed,point,work);
}

/** Original optimality alone cannot fix a point excluded by a changed live model.
 *  Returns the transformed variables, carrier last, and the exact witness in fullpoint. */
std::vector<SCIP_VAR*> validateLive(SCIP* scip,const Source& input,const std::vector<Rational>& winner,Work& work,
   std::vector<Rational>& fullpoint)
{
   if( input.carrier==nullptr || SCIPgetNConss(scip)>24 || SCIPgetNCliques(scip)!=0 ) throw Decline();
   requireOrdinaryHandlers(scip,work);
   std::vector<SCIP_VAR*> original=input.variables;
   original.push_back(input.carrier);
   std::vector<SCIP_VAR*> transformed(original.size());
   fullpoint=winner;
   fullpoint.push_back(work.checked((input.carrierrhs-evaluate(input.carrierbody,winner,work))/input.carriercoefficient));
   for( size_t i=0; i<original.size(); ++i )
   {
      if( SCIPgetTransformedVar(scip,original[i],&transformed[i])!=SCIP_OKAY ) throw Decline();
      SCIP_VARTYPE type=SCIPvarGetType(transformed[i]);
      if( (i<input.variables.size() && type!=SCIP_VARTYPE_INTEGER && type!=SCIP_VARTYPE_BINARY)
         || (i==input.variables.size() && (type!=SCIP_VARTYPE_CONTINUOUS
            || SCIPvarGetImplType(transformed[i])!=SCIP_IMPLINTTYPE_NONE))
         || SCIPvarGetHolelistGlobal(transformed[i])!=nullptr
         || SCIPvarGetHolelistLocal(transformed[i])!=nullptr ) throw Decline();
      // These native domain relations need not have explicit constraint rows.
      if( SCIPvarGetNVlbs(transformed[i])!=0 || SCIPvarGetNVubs(transformed[i])!=0
         || (SCIPvarIsActive(transformed[i]) && (SCIPvarGetNImpls(transformed[i],FALSE)!=0
            || SCIPvarGetNImpls(transformed[i],TRUE)!=0)) ) throw Decline();
      SCIP_VARSTATUS status=SCIPvarGetStatus(transformed[i]);
      if( status!=SCIP_VARSTATUS_LOOSE && status!=SCIP_VARSTATUS_COLUMN && status!=SCIP_VARSTATUS_FIXED ) throw Decline();
      double lb=SCIPvarGetLbGlobal(transformed[i]),ub=SCIPvarGetUbGlobal(transformed[i]);
      // A live expansion of an original box would invalidate the original proof.
      if( lb<SCIPvarGetLbOriginal(original[i]) || ub>SCIPvarGetUbOriginal(original[i]) ) throw Decline();
      double locallb=SCIPvarGetLbLocal(transformed[i]),localub=SCIPvarGetUbLocal(transformed[i]);
      if( i<input.variables.size() )
      {
         requireSearchedRange(scip,lb,ub,input.lower[i],input.upper[i]);
         requireSearchedRange(scip,locallb,localub,input.lower[i],input.upper[i]);
      }
      if( (!SCIPisInfinity(scip,-lb) && fullpoint[i]<exact(lb,work))
         || (!SCIPisInfinity(scip,ub) && fullpoint[i]>exact(ub,work))
         || (!SCIPisInfinity(scip,-locallb) && fullpoint[i]<exact(locallb,work))
         || (!SCIPisInfinity(scip,localub) && fullpoint[i]>exact(localub,work)) ) throw Decline();
   }
   // Require the live objective to be a positive scaling of the signed source
   // objective on unfixed coordinates. Offsets and fixed coordinates are constant.
   Rational sign=SCIPgetObjsense(scip)==SCIP_OBJSENSE_MINIMIZE ? 1 : -1;
   Rational ratio=work.checked(exact(SCIPvarGetObj(transformed.back()),work)/exact(SCIPvarGetObj(input.carrier),work));
   if( ratio*sign<=0 ) throw Decline();
   for( size_t i=0; i<original.size(); ++i )
      if( SCIPvarGetStatus(transformed[i])!=SCIP_VARSTATUS_FIXED
         && exact(SCIPvarGetObj(transformed[i]),work)!=ratio*exact(SCIPvarGetObj(original[i]),work) ) throw Decline();
   for( int i=0; i<SCIPgetNVars(scip); ++i )
      if( std::find(transformed.begin(),transformed.end(),SCIPgetVars(scip)[i])==transformed.end() ) throw Decline();
   for( int i=0; i<SCIPgetNFixedVars(scip); ++i )
      if( std::find(transformed.begin(),transformed.end(),SCIPgetFixedVars(scip)[i])==transformed.end() ) throw Decline();
   std::vector<Polynomial> liveinequalities;
   for( int i=0; i<SCIPgetNConss(scip); ++i )
   {
      SCIP_CONS* cons=SCIPgetConss(scip)[i];
      if( !SCIPconsIsActive(cons) || !SCIPconsIsEnabled(cons) || SCIPconsIsDeleted(cons)
         || !SCIPconsIsChecked(cons) || !SCIPconsIsEnforced(cons) ) throw Decline();
      CapturedRow row=captureRow(scip,cons,transformed,work);
      if( !SCIPisInfinity(scip,row.rhs) )
      {
         Polynomial inequality=row.polynomial; add(inequality,{},-exact(row.rhs,work),work);
         liveinequalities.push_back(inequality);
      }
      if( !SCIPisInfinity(scip,-row.lhs) )
      {
         Polynomial inequality=scale(row.polynomial,-1,work); add(inequality,{},exact(row.lhs,work),work);
         liveinequalities.push_back(inequality);
      }
      Rational value=evaluate(row.polynomial,fullpoint,work);
      if( (!SCIPisInfinity(scip,-row.lhs) && value<exact(row.lhs,work))
         || (!SCIPisInfinity(scip,row.rhs) && value>exact(row.rhs,work)) ) throw Decline();
   }
   // The live feasible set must be contained in the region proved above.
   // Exact canonical row retention detects deletion and in-place weakening;
   // point feasibility alone would not establish this direction of authority.
   for( const auto& inequality : input.sourceinequalities )
      if( std::find(liveinequalities.begin(),liveinequalities.end(),inequality)==liveinequalities.end() ) throw Decline();
   replayWitness(scip,original,transformed,fullpoint,work);
   return transformed;
}

/** The exact optimum in transformed units without offset: fixed coordinates sit in the offset. */
Rational transformedMinimum(const std::vector<SCIP_VAR*>& transformed,const std::vector<Rational>& fullpoint,Work& work)
{
   Rational minimum=0;
   for( size_t i=0; i<transformed.size(); ++i )
      if( SCIPvarGetStatus(transformed[i])!=SCIP_VARSTATUS_FIXED )
         minimum=work.checked(minimum+exact(SCIPvarGetObj(transformed[i]),work)*fullpoint[i]);
   return minimum;
}

static SCIP_DECL_PRESOLEXEC(presolExecIntegerquadratic)
{ /*lint --e{715}*/
   SCIP_Bool enabled;
   SCIP_CALL( SCIPgetBoolParam(scip,"presolving/integerquadratic/enabled",&enabled) );
   *result=SCIP_DIDNOTRUN;
   if( !enabled ) return SCIP_OKAY;
   auto* data=reinterpret_cast<IntegerquadraticData*>(SCIPpresolGetData(presol));
   if( data==nullptr || data->copied || SCIPgetSubscipDepth(scip)>0 ) return SCIP_OKAY;
   if( nrounds != 0 || !SCIPallowStrongDualReds(scip) ) return SCIP_OKAY;
   *result=SCIP_DIDNOTFIND;
   std::vector<Rational> winner;
   Source input;
   Work work;
   work.scip=scip;
   std::vector<SCIP_VAR*> transformed;
   std::vector<Rational> fullpoint;
   Rational minimum;
   try
   {
      input=source(scip,work);
      winner=minimize(input,work);
      transformed=validateLive(scip,input,winner,work,fullpoint);
      minimum=transformedMinimum(transformed,fullpoint,work);
   }
   catch( const Decline& ) { return SCIP_OKAY; }
   if( SCIPisStopped(scip) ) return SCIP_OKAY;
   // Fixing at the exact winner removes points SCIP accepts within its tolerances. This is the
   // exact-optimum exception: a natively checked witness, stored as the best solution, within the
   // objective epsilon of the exact optimum, and no stored solution below it.
   SCIP_SOL* sol=nullptr;
   SCIP_CALL( SCIPcreateSol(scip,&sol,nullptr) );
   for( size_t i=0; i<transformed.size(); ++i )
      SCIP_CALL_FINALLY( SCIPsetSolVal(scip,sol,transformed[i],fullpoint[i].convert_to<double>()),
         (void)SCIPfreeSol(scip,&sol) );
   SCIP_Bool feasible=FALSE;
   SCIP_CALL_FINALLY( SCIPcheckSolOrig(scip,sol,&feasible,FALSE,TRUE),(void)SCIPfreeSol(scip,&sol) );
   if( !feasible || SCIPisStopped(scip) || !scip_optimum::incumbentsCompatible(scip,minimum) )
   {
      SCIP_CALL( SCIPfreeSol(scip,&sol) );
      return SCIP_OKAY;
   }
   SCIP_Bool stored=FALSE;
   SCIP_CALL_FINALLY( SCIPtrySol(scip,sol,FALSE,TRUE,TRUE,TRUE,TRUE,&stored),(void)SCIPfreeSol(scip,&sol) );
   SCIP_SOL* witness=scip_optimum::bestWithValues(scip,sol);
   SCIP_CALL( SCIPfreeSol(scip,&sol) );
   if( SCIPisStopped(scip) || !scip_optimum::publicationAllowed(scip,minimum,witness,witness!=nullptr) ) return SCIP_OKAY;
   for( size_t i=0; i<input.variables.size(); ++i )
   {
      SCIP_Bool infeasible,fixed;
      SCIP_CALL( SCIPfixVar(scip,transformed[i],winner[i].convert_to<double>(),&infeasible,&fixed) );
      if( infeasible ) { *result=SCIP_CUTOFF; return SCIP_OKAY; }
      *nfixedvars+=fixed;
   }
   // End the solve on the stored witness: no solution better than the cutoff exists. A continuing search
   // on the carrier could accept another point beyond the objective band.
   *result=SCIP_CUTOFF;
   SCIPinfoMessage(scip,nullptr,"integerquadratic: exact optimum certified; fixed %u integer coordinates (%u rational operations)\n",
      static_cast<unsigned>(winner.size()),work.operations);
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLCOPY(presolCopyIntegerquadratic)
{ /*lint --e{715}*/
   SCIP_CALL( SCIPincludePresolIntegerquadratic(scip) );
   auto* data=reinterpret_cast<IntegerquadraticData*>(SCIPpresolGetData(SCIPfindPresol(scip,"integerquadratic")));
   data->copied=true;
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLFREE(presolFreeIntegerquadratic)
{ /*lint --e{715}*/
   delete reinterpret_cast<IntegerquadraticData*>(SCIPpresolGetData(presol));
   SCIPpresolSetData(presol,nullptr);
   return SCIP_OKAY;
}
} // namespace

SCIP_RETCODE SCIPincludePresolIntegerquadratic(SCIP* scip)
{
   SCIP_PRESOL* presol=nullptr;
   auto* data=new(std::nothrow) IntegerquadraticData;
   if( data==nullptr ) return SCIP_NOMEMORY;
   SCIP_RETCODE retcode=SCIPincludePresolBasic(scip,&presol,"integerquadratic",
      "exact small bounded integer quadratic optimization",10000000,1,SCIP_PRESOLTIMING_FAST,
      presolExecIntegerquadratic,reinterpret_cast<SCIP_PRESOLDATA*>(data));
   if( retcode!=SCIP_OKAY ) { delete data; return retcode; }
   SCIP_CALL( SCIPsetPresolFree(scip,presol,presolFreeIntegerquadratic) );
   SCIP_CALL( SCIPsetPresolCopy(scip,presol,presolCopyIntegerquadratic) );
   SCIP_CALL( SCIPaddBoolParam(scip,"presolving/integerquadratic/enabled",
      "enable exact bounded integer SPD quadratic optimization",nullptr,FALSE,TRUE,nullptr,nullptr) );
   return SCIP_OKAY;
}

#else
/** Preserve builds without Boost; an explicitly requested unsupported feature fails. */
static SCIP_DECL_PARAMCHGD(paramChgdIntegerquadraticUnavailable)
{
   (void)scip;
   if( SCIPparamGetBool(param) )
   {
      SCIPerrorMessage("integerquadratic requires Boost headers; rebuild with Boost support\n");
      SCIP_CALL( SCIPsetBoolParam(scip,SCIPparamGetName(param),FALSE) );
      return SCIP_INVALIDCALL;
   }
   return SCIP_OKAY;
}
SCIP_RETCODE SCIPincludePresolIntegerquadratic(SCIP* scip)
{
   SCIP_CALL( SCIPaddBoolParam(scip,"presolving/integerquadratic/enabled",
      "enable exact bounded integer SPD quadratic optimization (requires Boost)",nullptr,FALSE,FALSE,
      paramChgdIntegerquadraticUnavailable,nullptr) );
   return SCIP_OKAY;
}
#endif
