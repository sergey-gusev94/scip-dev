/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#ifndef SCIP_FRUSTRATEDCYCLES_RAW_HPP
#define SCIP_FRUSTRATEDCYCLES_RAW_HPP
#include "scip/frustratedcycles_model.hpp"
#include "scip/frustratedcycles_acceptance.hpp"
#include "scip/frustratedcycles_platform.hpp"
#include <functional>
namespace frustratedcycles
{
struct Envelope
{
   Interval absolute,relative,augmentedabsolute,augmentedrelative;
   Envelope(Interval a=Interval(),Interval b=Interval()) : absolute(a),relative(b),augmentedabsolute(a),augmentedrelative(b) {}
};
inline Envelope plus(Envelope a,Envelope b)
{
   Envelope r(a.absolute+b.absolute,a.relative+b.relative);
   r.augmentedabsolute=a.augmentedabsolute+b.augmentedabsolute+Interval(std::numeric_limits<double>::denorm_min());
   r.augmentedrelative=a.augmentedrelative+b.augmentedrelative;
   return r;
}
inline Envelope times(Envelope a,Envelope b)
{
   if( !a.relative.zero() && !b.relative.zero() ) throw Refusal("nonlinear free-carrier intermediate");
   Envelope r(a.absolute*b.absolute,a.absolute*b.relative+a.relative*b.absolute);
   r.augmentedabsolute=a.augmentedabsolute*b.augmentedabsolute+Interval(std::numeric_limits<double>::denorm_min());
   r.augmentedrelative=a.augmentedabsolute*b.augmentedrelative+a.augmentedrelative*b.augmentedabsolute;
   return r;
}
inline double gammaBound(std::size_t n)
{
   Interval nu=Interval(static_cast<double>(n))*Interval(std::ldexp(1.0,-52));
   if( nu.hi()>=1 ) throw Refusal("evaluation operation budget");
   return (nu/(Interval(1)-nu)).hi();
}
inline Envelope evaluationError(const Envelope& value,std::size_t operations)
{
   Interval g(gammaBound(operations));
   Interval da(std::max(0.0,(value.augmentedabsolute-value.absolute).hi()));
   Interval db(std::max(0.0,(value.augmentedrelative-value.relative).hi()));
   return {g*value.absolute+(Interval(1)+g)*da,g*value.relative+(Interval(1)+g)*db};
}
inline Envelope expressionEnvelope(SCIP_EXPR* root,
   const std::function<Envelope(SCIP_VAR*)>& variable,std::size_t& operations)
{
   std::unordered_map<SCIP_EXPR*,Envelope> cache;
   std::vector<std::pair<SCIP_EXPR*,bool>> stack{{root,false}};
   while( !stack.empty() )
   {
      auto step=stack.back(); stack.pop_back(); SCIP_EXPR* expr=step.first;
      if( cache.count(expr) ) continue;
      operations+=1+SCIPexprGetNChildren(expr);
      if( operations>2000000 ) throw Refusal("AST evaluation witness budget");
      const char* name=SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
      if( std::strcmp(name,"var")==0 ) {cache.emplace(expr,variable(SCIPgetVarExprVar(expr)));continue;}
      if( std::strcmp(name,"val")==0 ) {cache.emplace(expr,Envelope{Interval(std::abs(SCIPgetValueExprValue(expr))),Interval()});continue;}
      if( !step.second )
      {
         stack.emplace_back(expr,true);
         for( int i=SCIPexprGetNChildren(expr)-1;i>=0;--i ) stack.emplace_back(SCIPexprGetChildren(expr)[i],false);
         continue;
      }
      Envelope result;
      if( std::strcmp(name,"sum")==0 )
      {
         result=Envelope(Interval(std::abs(SCIPgetConstantExprSum(expr))));
         for( int i=0;i<SCIPexprGetNChildren(expr);++i ) result=plus(result,times({Interval(std::abs(SCIPgetCoefsExprSum(expr)[i])),Interval()},cache.at(SCIPexprGetChildren(expr)[i])));
      }
      else if( std::strcmp(name,"prod")==0 )
      {
         result=Envelope(Interval(std::abs(SCIPgetCoefExprProduct(expr))));
         for( int i=0;i<SCIPexprGetNChildren(expr);++i ) result=times(result,cache.at(SCIPexprGetChildren(expr)[i]));
      }
      else if( std::strcmp(name,"pow")==0 && SCIPexprGetNChildren(expr)==1 )
      {
         double exponent=SCIPgetExponentExprPow(expr); Envelope child=cache.at(SCIPexprGetChildren(expr)[0]);
         if( exponent==0 ) result=Envelope(Interval(1));
         else if( exponent==1 ) result=child;
         else if( exponent==2 ) result=times(child,child);
         else throw Refusal("unsupported power evaluation witness");
      }
      else throw Refusal("unsupported AST evaluation witness");
      cache.emplace(expr,result);
   }
   return cache.at(root);
}
inline double invertPrice(double bound,Interval movement,Interval residualabsolute,Interval residualrelative,
   Interval objectiveabsolute,Interval objectiverelative,Interval other)
{
   Interval beta=(residualrelative+objectiverelative)/(Interval(1)-objectiverelative);
   if( beta.hi()>=1 ) throw Refusal("price acceptance inversion");
   Interval alpha=movement+residualabsolute+objectiveabsolute+Interval(beta.hi())*(other+objectiveabsolute);
   Interval endpoint=Interval(bound)-alpha;
   // The divisor 1 + beta or 1 - beta is itself an enclosure, so the quotient's lower endpoint is rounded outward.
   endpoint=endpoint/(endpoint.lo()>=0 ? Interval(1)+Interval(beta.hi()) : Interval(1)-Interval(beta.hi()));
   return endpoint.lo();
}
/** Coordinate projection along a box path, retaining signed gradient sums. */
inline double gradientMovement(const Model& data,const std::vector<double>& eta)
{
   std::map<int,Interval> gradients;
   auto expanded=[&](int i)
   {return Interval((Interval(data.boxes.at(i).first)-Interval(eta.at(i))).lo(),(Interval(data.boxes.at(i).second)+Interval(eta.at(i))).hi());};
   for(const auto& t:data.original)
   {
      if(degree(t.first)==1) gradients[t.first.first]=gradients[t.first.first]+t.second;
      else if(degree(t.first)==2)
      {
         int i=t.first.first,j=t.first.second;
         gradients[i]=gradients[i]+t.second*expanded(j);
         gradients[j]=gradients[j]+t.second*expanded(i);
      }
   }
   Interval payment;
   for(const auto& g:gradients) payment=payment+Interval(eta.at(g.first))*Interval(g.second.magnitude());
   return payment.hi();
}
inline double originalEndpoint(SCIP* scip,const Model& data,double bound,bool refine=false)
{
   checkPlatform();
   std::vector<double> eta;
   double epsilon=SCIPfeastol(scip);
   for( const auto& b:data.boxes )
   {
      double d=epsilon;
      if( !SCIPisInfinity(scip,std::abs(b.first)) ) d=std::max(d,relativeAllowance(b.first,epsilon).hi());
      if( !SCIPisInfinity(scip,std::abs(b.second)) ) d=std::max(d,relativeAllowance(b.second,epsilon).hi());
      eta.push_back(d);
   }
   Interval movement;
   for( const auto& t:data.original )
   {
      if( degree(t.first)==1 ) movement=movement+Interval(t.second.magnitude())*Interval(eta[t.first.first]);
      else if( degree(t.first)==2 )
      { double a=eta[t.first.first],b=eta[t.first.second]; movement=movement+Interval(t.second.magnitude())*(Interval(a)+Interval(b)+Interval(a)*Interval(b)); }
   }
   if(refine) movement=Interval(std::min(movement.hi(),gradientMovement(data,eta)));
   std::unordered_map<SCIP_VAR*,int> index;
   for( std::size_t i=0;i<data.variables.size();++i ) index.emplace(data.variables[i],static_cast<int>(i));
   auto variable=[&](SCIP_VAR* v)->Envelope
   {
      int i=index.at(v);
      if( i==data.carrier ) return {Interval(),Interval(1)};
      auto box=data.boxes[i];
      if( box.first==box.second ) throw Refusal("fixed-expression substitution acceptance witness unavailable");
      if( SCIPisInfinity(scip,std::abs(box.first)) || SCIPisInfinity(scip,std::abs(box.second)) ) throw Refusal("unbounded original evaluation intermediate");
      return {Interval(std::max(std::abs(box.first),std::abs(box.second)))+Interval(eta[i]),Interval()};
   };
   const Row& row=data.rows.at(data.carrierrow);
   if( std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(row.source)),"nonlinear")!=0 ) throw Refusal("unsupported original carrier handler");
   std::size_t operations=0;
   Envelope activity=expressionEnvelope(SCIPgetExprNonlinear(row.source),variable,operations);
   Envelope error=evaluationError(activity,2*operations+8);
   Interval a=row.polynomial.at({data.carrier,-1});
   double amin=std::min(std::abs(a.lo()),std::abs(a.hi()));
   double side=data.multiplier.lo()>0 ? row.lhs : row.rhs;
   Interval absolute=Interval(data.multiplier.magnitude())*(relativeAllowance(side,epsilon)+error.absolute);
   Interval relative=error.relative/Interval(amin);
   Interval other(std::abs(SCIPgetOrigObjoffset(scip)));
   for( std::size_t i=0;i<data.variables.size();++i ) if( static_cast<int>(i)!=data.carrier )
   {
      double coefficient=SCIPvarGetUnchangedObj(data.variables[i]);
      if( coefficient!=0 ) other=other+Interval(std::abs(coefficient))*variable(data.variables[i]).absolute;
   }
   Interval pricegamma(gammaBound(2*data.variables.size()+16));
   // Include the two native objective conversions before offsets can cancel.
   Interval conversion=Interval(std::abs(SCIPgetOrigObjoffset(scip)))+Interval(std::abs(SCIPgetTransObjoffset(scip)))*Interval(SCIPgetTransObjscale(scip));
   Interval underflow=Interval(std::numeric_limits<double>::denorm_min())*Interval(static_cast<double>(2*data.variables.size()+32))*(Interval(1)+Interval(std::abs(SCIPgetTransObjscale(scip))));
   return invertPrice(bound,movement,absolute,relative,pricegamma*(other+conversion)+underflow,pricegamma,other);
}
}
#endif
