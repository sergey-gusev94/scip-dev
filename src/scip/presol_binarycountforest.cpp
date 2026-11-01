/**@file presol_binarycountforest.cpp
 * @brief Exact binary quadratic optimization on interaction-count forests.
 *
 * The only reduction fixes integer coordinates to a checked globally optimal
 * feasible point. An incomplete search, unsupported source, or arithmetic/work
 * cap produces no reduction. Source binary64 numbers are exact dyadic rationals.
 */
#include "scip/presol_binarycountforest.h"
#ifdef SCIP_WITH_BINARYCOUNTFOREST
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <cmath>
#include <map>
#include <new>
#include <string>
#include <vector>

namespace
{
using Integer = boost::multiprecision::cpp_int;
using Rational = boost::multiprecision::cpp_rational;
using Key = std::vector<int>;
using Polynomial = std::map<Key, Rational>;
struct Decline {};

/** All arithmetic is bounded, including source expansion. */
struct Work
{
   unsigned operations = 0;
   unsigned types = 0;
   SCIP* scip = nullptr;
   void tick()
   {
      if( ++operations > 262144 ) throw Decline();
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
   Integer checkedInteger(const Integer& value)
   {
      tick();
      Integer magnitude=value<0 ? -value : value;
      if( magnitude!=0 && boost::multiprecision::msb(magnitude)>=4096 ) throw Decline();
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
   if( target.size() > 8400 ) throw Decline();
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

/** Keep native witness arithmetic finite without invoking feasibility callbacks. */
double rawChecked(double value,Work& work)
{
   work.tick();
   if( !std::isfinite(value) || std::fabs(value)>=SCIP_INVALID ) throw Decline();
   return value;
}

/** Replay every raw child, including children later erased by zero or cancellation.
 *
 * The arithmetic order matches the stock sum, product and power evaluators.
 * This numerical admission check supplements the exact polynomial proof; it
 * must not replace that proof or treat rounded equality as mathematical equality.
 */
double rawValue(SCIP* scip,SCIP_EXPR* expression,const std::vector<SCIP_VAR*>& variables,
   const std::vector<double>& point,Work& work,int depth=0)
{
   work.tick();
   if( depth>64 ) throw Decline();
   if( SCIPisExprValue(scip,expression) ) return rawChecked(SCIPgetValueExprValue(expression),work);
   if( SCIPisExprVar(scip,expression) )
   {
      auto found=std::find(variables.begin(),variables.end(),SCIPgetVarExprVar(expression));
      if( found==variables.end() ) throw Decline();
      return point[static_cast<size_t>(found-variables.begin())];
   }
   if( SCIPisExprSum(scip,expression) )
   {
      double value=rawChecked(SCIPgetConstantExprSum(expression),work);
      for( int i=0; i<SCIPexprGetNChildren(expression); ++i )
      {
         double child=rawValue(scip,SCIPexprGetChildren(expression)[i],variables,point,work,depth+1);
         double term=rawChecked(SCIPgetCoefsExprSum(expression)[i]*child,work);
         value=rawChecked(value+term,work);
      }
      return value;
   }
   if( SCIPisExprProduct(scip,expression) )
   {
      double value=rawChecked(SCIPgetCoefExprProduct(expression),work);
      for( int i=0; i<SCIPexprGetNChildren(expression); ++i )
      {
         double child=rawValue(scip,SCIPexprGetChildren(expression)[i],variables,point,work,depth+1);
         value=rawChecked(value*child,work);
      }
      return value;
   }
   if( SCIPisExprPower(scip,expression) )
   {
      double exponent=SCIPgetExponentExprPow(expression);
      if( exponent!=0.0 && exponent!=1.0 && exponent!=2.0 ) throw Decline();
      double child=rawValue(scip,SCIPexprGetChildren(expression)[0],variables,point,work,depth+1);
      return rawChecked(std::pow(child,exponent),work);
   }
   throw Decline();
}

void validateRawRow(SCIP* scip,SCIP_CONS* cons,const std::vector<SCIP_VAR*>& variables,
   const std::vector<double>& point,Work& work)
{
   double value=0.0,lhs,rhs;
   std::string name=SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
   if( name=="nonlinear" )
   {
      value=rawValue(scip,SCIPgetExprNonlinear(cons),variables,point,work);
      lhs=SCIPgetLhsNonlinear(cons); rhs=SCIPgetRhsNonlinear(cons);
   }
   else if( name=="linear" )
   {
      lhs=SCIPgetLhsLinear(scip,cons); rhs=SCIPgetRhsLinear(scip,cons);
      for( int i=0; i<SCIPgetNVarsLinear(scip,cons); ++i )
      {
         auto found=std::find(variables.begin(),variables.end(),SCIPgetVarsLinear(scip,cons)[i]);
         if( found==variables.end() ) throw Decline();
         double term=rawChecked(SCIPgetValsLinear(scip,cons)[i]*point[static_cast<size_t>(found-variables.begin())],work);
         value=rawChecked(value+term,work);
      }
   }
   else throw Decline();
   if( (!SCIPisInfinity(scip,-lhs) && SCIPisFeasLT(scip,value,lhs))
      || (!SCIPisInfinity(scip,rhs) && SCIPisFeasGT(scip,value,rhs)) ) throw Decline();
}

struct CapturedRow
{
   Polynomial polynomial;
   double lhs, rhs;
};

/** The same grammar owns both original capture and live transformed validation. */
CapturedRow captureRow(SCIP* scip, SCIP_CONS* cons, const std::vector<SCIP_VAR*>& variables, Work& work)
{
   if( SCIPconsIsModifiable(cons) || SCIPconsIsLocal(cons) || SCIPconsIsDeleted(cons)
      || !SCIPconsIsChecked(cons) || !SCIPconsIsEnforced(cons) ) throw Decline();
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

struct Source
{
   std::vector<SCIP_VAR*> variables;
   std::vector<long long> lower, upper;
   Polynomial objective;
   std::vector<Polynomial> rows; // Every retained row is <= 0.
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

/** Supports one free continuous objective carrier and full binary source domains. */
Source source(SCIP* scip, Work& work)
{
   Source result;
   int count = SCIPgetNOrigVars(scip);
   if( SCIPisExact(scip) || count < 1 || count > 129 || SCIPgetNOrigConss(scip) > 24 || SCIPgetNActivePricers(scip) != 0
      || SCIPgetNActiveBenders(scip) != 0 ) throw Decline();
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
         if( SCIPvarGetType(variable) != SCIP_VARTYPE_BINARY && SCIPvarGetType(variable) != SCIP_VARTYPE_INTEGER ) throw Decline();
         double lb = SCIPvarGetLbOriginal(variable), ub = SCIPvarGetUbOriginal(variable);
         if( lb != 0.0 || ub != 1.0 ) throw Decline();
         result.variables.push_back(variable);
         result.lower.push_back(static_cast<long long>(std::ceil(lb)));
         result.upper.push_back(static_cast<long long>(std::floor(ub)));
      }
   }
   int n = static_cast<int>(result.variables.size());
   if( n < 1 || n > 128 ) throw Decline();
   std::vector<SCIP_VAR*> all = result.variables;
   if( carrier != nullptr ) all.push_back(carrier);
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
         if( !SCIPisInfinity(scip,rhs) )
         {
            Polynomial row=poly; add(row,{},-exact(rhs,work),work); result.rows.push_back(row);
         }
         if( !SCIPisInfinity(scip,-lhs) )
         {
            Polynomial row=scale(poly,-1,work); add(row,{},exact(lhs,work),work); result.rows.push_back(row);
         }
      }
   }
   if( !carrierfound || carrier == nullptr ) throw Decline();
   return result;
}

/** Clear denominators once; all message arithmetic then uses exact integers. */
Integer gcd(Integer a,Integer b,Work& work)
{
   while( b!=0 ) { work.tick(); Integer remainder=a%b; a=b; b=remainder; }
   return a;
}

/** Solve the full binary cube, then accept only an original-row-feasible attainer. */
std::vector<Rational> minimize(const Source& input,Work& work)
{
   int n=static_cast<int>(input.variables.size());
   Integer denominator=1;
   for( const auto& term : input.objective )
   {
      Integer next=boost::multiprecision::denominator(term.second);
      denominator=work.checkedInteger((denominator/gcd(denominator,next,work))*next);
   }
   std::vector<Integer> unary(n,0);
   std::vector<std::vector<Integer>> pair(n,std::vector<Integer>(n,0));
   Integer constant=0;
   for( const auto& term : input.objective )
   {
      Integer coefficient=work.checkedInteger(numerator(term.second)*(denominator/boost::multiprecision::denominator(term.second)));
      if( term.first.empty() ) constant+=coefficient;
      else if( term.first.size()==1 || term.first[0]==term.first[1] )
         unary[term.first[0]]=work.checkedInteger(unary[term.first[0]]+coefficient); // x_i^2=x_i.
      else
      {
         int i=term.first[0],j=term.first[1];
         pair[i][j]=work.checkedInteger(pair[i][j]+coefficient); pair[j][i]=pair[i][j];
      }
   }
   // Singleton forest detection avoids searching for dense interaction classes
   // on ordinary sparse trees. The same message recurrence handles both cases.
   auto isForest = [&](const std::vector<std::vector<Integer>>& weights)
   {
      int count=static_cast<int>(weights.size());
      std::vector<int> parent(count);
      for( int i=0; i<count; ++i ) parent[i]=i;
      auto root = [&](int v) { while( parent[v]!=v ) v=parent[v]; return v; };
      for( int i=0; i<count; ++i ) for( int j=0; j<i; ++j )
      {
         work.tick();
         if( weights[i][j]!=0 )
         {
            int a=root(i),b=root(j);
            if( a==b ) return false;
            parent[a]=b;
         }
      }
      return true;
   };
   std::vector<std::vector<int>> groups;
   if( isForest(pair) )
      for( int i=0; i<n; ++i ) groups.push_back({i});
   else
   {
      // Weighted interaction twins may have different unary costs. Each pair
      // must agree on every other coordinate, including all absent edges.
      for( int i=0; i<n; ++i )
      {
         bool found=false;
         for( auto& group : groups )
         {
            int representative=group.front();
            bool same=true;
            for( int k=0; k<n; ++k )
            {
               work.tick();
               if( k!=i && k!=representative && pair[i][k]!=pair[representative][k] ) { same=false; break; }
            }
            if( same ) { group.push_back(i); found=true; break; }
         }
         if( !found )
         {
            if( groups.size()==8 ) throw Decline();
            groups.push_back({i});
         }
      }
   }
   int count=static_cast<int>(groups.size());
   work.types=static_cast<unsigned>(count);
   std::vector<int> membership(n);
   std::vector<Integer> inside(count,0);
   std::vector<std::vector<Integer>> weights(count,std::vector<Integer>(count,0));
   for( int g=0; g<count; ++g )
   {
      for( int i : groups[g] ) membership[i]=g;
      if( groups[g].size()>1 ) inside[g]=pair[groups[g][0]][groups[g][1]];
      for( int h=0; h<g; ++h ) weights[g][h]=weights[h][g]=pair[groups[g][0]][groups[h][0]];
   }
   // Independently verify the whole count identity, not just grouping proposals.
   for( int i=0; i<n; ++i ) for( int j=0; j<i; ++j )
   {
      work.tick(); int g=membership[i],h=membership[j];
      if( pair[i][j]!=(g==h ? inside[g] : weights[g][h]) ) throw Decline();
   }
   if( !isForest(weights) ) throw Decline();
   std::vector<std::vector<int>> adjacent(count);
   for( int g=0; g<count; ++g ) for( int h=0; h<g; ++h )
      if( weights[g][h]!=0 ) { adjacent[g].push_back(h); adjacent[h].push_back(g); }
   std::vector<int> parent(count,-2),order;
   for( int root=0; root<count; ++root ) if( parent[root]==-2 )
   {
      parent[root]=-1; order.push_back(root);
      for( size_t at=order.size()-1; at<order.size(); ++at )
      {
         int g=order[at];
         for( int h : adjacent[g] ) if( h!=parent[g] )
         {
            if( parent[h]!=-2 ) throw Decline();
            parent[h]=g; order.push_back(h);
         }
      }
   }
   std::vector<std::vector<Integer>> table(count);
   std::vector<std::vector<int>> choices(count);
   for( int g=0; g<count; ++g )
   {
      std::sort(groups[g].begin(),groups[g].end(),[&](int i,int j) { return unary[i]!=unary[j] ? unary[i]<unary[j] : i<j; });
      table[g].push_back(0); Integer prefix=0;
      for( size_t k=1; k<=groups[g].size(); ++k )
      {
         prefix=work.checkedInteger(prefix+unary[groups[g][k-1]]);
         table[g].push_back(work.checkedInteger(prefix+inside[g]*k*(k-1)/2));
      }
   }
   Integer optimum=constant;
   std::vector<int> selected(count,0);
   for( auto at=order.rbegin(); at!=order.rend(); ++at )
   {
      int g=*at,p=parent[g];
      if( p<0 )
      {
         for( size_t k=1; k<table[g].size(); ++k ) if( table[g][k]<table[g][selected[g]] ) selected[g]=static_cast<int>(k);
         optimum=work.checkedInteger(optimum+table[g][selected[g]]);
         continue;
      }
      choices[g].resize(table[p].size());
      for( size_t k=0; k<table[p].size(); ++k )
      {
         Integer best=table[g][0]; int choice=0;
         for( size_t l=1; l<table[g].size(); ++l )
         {
            Integer candidate=work.checkedInteger(table[g][l]+weights[g][p]*k*l);
            if( candidate<best ) { best=candidate; choice=static_cast<int>(l); }
         }
         choices[g][k]=choice;
         table[p][k]=work.checkedInteger(table[p][k]+best);
      }
   }
   std::vector<Rational> winner(n,0);
   for( int g : order )
   {
      if( parent[g]>=0 ) selected[g]=choices[g][selected[parent[g]]];
      for( int k=0; k<selected[g]; ++k ) winner[groups[g][k]]=1;
   }
   if( work.checked(evaluate(input.objective,winner,work)*denominator)!=Rational(optimum) ) throw Decline();
   for( const auto& row : input.rows ) if( evaluate(row,winner,work)>0 ) throw Decline();
   return winner;
}

/** Original optimality alone cannot fix a point excluded by a changed live model. */
std::vector<SCIP_VAR*> validateLive(SCIP* scip,const Source& input,const std::vector<Rational>& winner,Work& work)
{
   if( input.carrier==nullptr || SCIPgetNConss(scip)>24 || SCIPgetNCliques(scip)!=0 ) throw Decline();
   requireOrdinaryHandlers(scip,work);
   std::vector<SCIP_VAR*> original=input.variables;
   original.push_back(input.carrier);
   std::vector<SCIP_VAR*> transformed(original.size());
   std::vector<Rational> fullpoint=winner;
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
   std::vector<double> nativepoint;
   Rational nativelimit=exact(SCIPinfinity(scip),work);
   for( size_t i=0; i<fullpoint.size(); ++i )
   {
      if( fullpoint[i]<=-nativelimit || fullpoint[i]>=nativelimit ) throw Decline();
      double rounded=rawChecked(fullpoint[i].convert_to<double>(),work);
      if( SCIPisInfinity(scip,std::fabs(rounded)) ) throw Decline();
      if( SCIPisFeasLT(scip,rounded,SCIPvarGetLbOriginal(original[i]))
         || SCIPisFeasGT(scip,rounded,SCIPvarGetUbOriginal(original[i]))
         || SCIPisFeasLT(scip,rounded,SCIPvarGetLbGlobal(transformed[i]))
         || SCIPisFeasGT(scip,rounded,SCIPvarGetUbGlobal(transformed[i]))
         || SCIPisFeasLT(scip,rounded,SCIPvarGetLbLocal(transformed[i]))
         || SCIPisFeasGT(scip,rounded,SCIPvarGetUbLocal(transformed[i])) ) throw Decline();
      nativepoint.push_back(rounded);
   }
   for( int i=0; i<SCIPgetNOrigConss(scip); ++i )
      validateRawRow(scip,SCIPgetOrigConss(scip)[i],original,nativepoint,work);
   for( int i=0; i<SCIPgetNConss(scip); ++i )
      validateRawRow(scip,SCIPgetConss(scip)[i],transformed,nativepoint,work);
   transformed.pop_back();
   return transformed;
}

static SCIP_DECL_PRESOLEXEC(presolExecBinarycountforest) try
{ /*lint --e{715}*/
   SCIP_Bool enabled;
   SCIP_CALL( SCIPgetBoolParam(scip,"presolving/binarycountforest/enabled",&enabled) );
   *result=SCIP_DIDNOTRUN;
   if( !enabled ) return SCIP_OKAY;
   // Strong dual reductions also refuse reoptimization (SCIPallowStrongDualReds).
   if( nrounds != 0 || !SCIPallowStrongDualReds(scip) || SCIPisStopped(scip) ) return SCIP_OKAY;
   *result=SCIP_DIDNOTFIND;
   std::vector<Rational> winner;
   Source input;
   Work work;
   work.scip=scip;
   std::vector<SCIP_VAR*> transformed;
   try
   {
      input=source(scip,work);
      winner=minimize(input,work);
      transformed=validateLive(scip,input,winner,work);
   }
   catch( const Decline& ) { return SCIP_OKAY; }
   if( SCIPisStopped(scip) ) return SCIP_OKAY;
   for( size_t i=0; i<input.variables.size(); ++i )
   {
      SCIP_Bool infeasible,fixed;
      SCIP_CALL( SCIPfixVar(scip,transformed[i],winner[i].convert_to<double>(),&infeasible,&fixed) );
      if( infeasible ) { *result=SCIP_CUTOFF; return SCIP_OKAY; }
      *nfixedvars+=fixed;
   }
   *result=SCIP_SUCCESS;
   SCIPinfoMessage(scip,nullptr,"binarycountforest: exact optimum certified; fixed %u binary coordinates in %u interaction classes (%u exact operations)\n",
      static_cast<unsigned>(winner.size()),work.types,work.operations);
   return SCIP_OKAY;
}
catch( const std::bad_alloc& )
{
   return SCIP_NOMEMORY;
}

static SCIP_DECL_PRESOLCOPY(presolCopyBinarycountforest)
{ /*lint --e{715}*/
   SCIP_CALL( SCIPincludePresolBinarycountforest(scip) );
   return SCIP_OKAY;
}
} // namespace

SCIP_RETCODE SCIPincludePresolBinarycountforest(SCIP* scip)
{
   SCIP_PRESOL* presol=nullptr;
   SCIP_CALL( SCIPincludePresolBasic(scip,&presol,"binarycountforest",
      "exact binary interaction-count forest optimization",10000000,1,SCIP_PRESOLTIMING_FAST,
      presolExecBinarycountforest,nullptr) );
   SCIP_CALL( SCIPsetPresolCopy(scip,presol,presolCopyBinarycountforest) );
   SCIP_CALL( SCIPaddBoolParam(scip,"presolving/binarycountforest/enabled",
      "enable exact binary interaction-count forest optimization",nullptr,FALSE,FALSE,nullptr,nullptr) );
   return SCIP_OKAY;
}

#else
/** Preserve builds without Boost; an explicitly requested unsupported feature fails. */
static SCIP_DECL_PARAMCHGD(paramChgdBinarycountforestUnavailable)
{
   (void)scip;
   if( SCIPparamGetBool(param) )
   {
      SCIPerrorMessage("binarycountforest requires Boost headers; rebuild with Boost support\n");
      SCIP_CALL( SCIPsetBoolParam(scip,SCIPparamGetName(param),FALSE) );
      return SCIP_INVALIDCALL;
   }
   return SCIP_OKAY;
}
SCIP_RETCODE SCIPincludePresolBinarycountforest(SCIP* scip)
{
   SCIP_CALL( SCIPaddBoolParam(scip,"presolving/binarycountforest/enabled",
      "enable exact binary interaction-count forest optimization (requires Boost)",nullptr,FALSE,FALSE,
      paramChgdBinarycountforestUnavailable,nullptr) );
   return SCIP_OKAY;
}
#endif
