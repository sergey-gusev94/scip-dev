/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#ifndef SCIP_FRUSTRATEDCYCLES_NATIVE_HPP
#define SCIP_FRUSTRATEDCYCLES_NATIVE_HPP
#include "scip/frustratedcycles_model.hpp"
#include "scip/frustratedcycles_acceptance.hpp"
#include "scip/frustratedcycles_raw.hpp"
#include "scip/cons_and.h"
#include "scip/cons_varbound.h"
#include "scip/pub_var.h"
#include <unordered_set>
namespace frustratedcycles
{
/** Match SCIPvarAddToRow/rowAddCoef before computing the row allowance. */
inline double nativeRowCoefficient(SCIP* scip,double value)
{
   if(SCIPisZero(scip,value)) return 0;
   return SCIPisIntegral(scip,value) ? SCIPround(scip,value) : value;
}
struct Factor
{
   SCIP_VAR* auxiliary; SCIP_VAR* factor;
   std::vector<SCIP_VAR*> partners;
   std::vector<double> coefficients;
   double lower; double upper; SCIP_CONS* rows[4];
};
class Native
{
   SCIP* scip;
   const Model& original;
   Reader reader;
   double epsilon;
   std::vector<Interval> boxes;
   std::map<int,std::pair<Polynomial,double>> semantics;
   int carrier=-1;
   std::map<Monomial,std::tuple<int,Interval,Polynomial,double>> products;
   std::size_t operations=0;
   void charge() { if( ++operations>2000000 ) throw Refusal("native witness work budget"); }
   Interval range(const Polynomial& p)
   {
      Interval value;
      for( const auto& t:p )
      {
         charge(); Interval x(1.0);
         if( degree(t.first)>0 ) { x=boxes.at(t.first.first); if(x.magnitude()>=SCIPinfinity(scip)) throw Refusal("unbounded native difference term"); }
         if( degree(t.first)>1 ) { Interval b=boxes.at(t.first.second); if(b.magnitude()>=SCIPinfinity(scip)) throw Refusal("unbounded native difference term"); x=x*b; }
         value=value+t.second*x;
      }
      return value;
   }
   double magnitude(const Polynomial& p)
   {
      Interval value;
      for( const auto& t:p )
      {
         charge(); Interval x(1.0);
         if( degree(t.first)>0 ) { x=Interval(boxes.at(t.first.first).magnitude()); if(x.hi()>=SCIPinfinity(scip)) throw Refusal("unbounded native magnitude"); }
         if( degree(t.first)>1 ) { Interval b(boxes.at(t.first.second).magnitude()); if(b.hi()>=SCIPinfinity(scip)) throw Refusal("unbounded native magnitude"); x=x*b; }
         value=value+Interval(t.second.magnitude())*x;
      }
      return value.hi();
   }
   Polynomial difference(Polynomial a,const Polynomial& b,Interval scale=Interval(1.0))
   { for( const auto& t:b ) reader.accumulate(a,t.first,-scale*t.second); return a; }
   int active(SCIP_VAR* v)
   {
      Polynomial p=reader.variable(v);
      if( p.size()!=1 || degree(p.begin()->first)!=1 || !p.begin()->second.point() || p.begin()->second.lo()!=1 )
         throw Refusal("product auxiliary is not an active unit column");
      return p.begin()->first.first;
   }
   double radius(SCIP_VAR* v,bool integer)
   {
      Polynomial p=reader.variable(v);
      if( integer )
      {
         int n=0; double constant=0,coefficient=0;
         for( const auto& t:p )
         {
            if( !t.second.point() ) throw Refusal("uncertain binary identity");
            if( degree(t.first)==0 ) constant=t.second.lo();
            else
            {
               coefficient=t.second.lo();
               if( degree(t.first)!=1 || ++n>1 || std::abs(t.second.lo())!=1 || !reader.coordinates().binary[t.first.first] )
                  throw Refusal("unsupported aggregated binary identity");
            }
         }
         if( (n==0 && constant!=0 && constant!=1) || (n==1 && !((coefficient==1 && constant==0)||(coefficient==-1 && constant==1))) ) throw Refusal("unsupported binary identity offset");
         return n ? (Interval(epsilon)+Interval(gammaBound(4))*Interval(2)).hi() : 0;
      }
      return range(p).magnitude();
   }
   Envelope variableEnvelope(SCIP_VAR* v,int depth=0)
   {
      charge(); if(depth>64) throw Refusal("native evaluation alias depth");
      SCIP_VARSTATUS status=SCIPvarGetStatus(v);
      if(status==SCIP_VARSTATUS_ORIGINAL) return variableEnvelope(SCIPvarGetTransVar(v),depth+1);
      if(status==SCIP_VARSTATUS_FIXED) return {Interval(std::abs(SCIPvarGetLbGlobal(v))),Interval()};
      if(status==SCIP_VARSTATUS_COLUMN || status==SCIP_VARSTATUS_LOOSE)
      {
         int i=active(v); if(i==carrier) return {Interval(),Interval(1)};
         if(boxes[i].magnitude()>=SCIPinfinity(scip)) throw Refusal("unbounded native evaluation intermediate");
         return {Interval(boxes[i].magnitude()),Interval()};
      }
      if(status==SCIP_VARSTATUS_NEGATED) return plus({Interval(std::abs(SCIPvarGetNegationConstant(v))),Interval()},variableEnvelope(SCIPvarGetNegationVar(v),depth+1));
      if(status==SCIP_VARSTATUS_AGGREGATED) return plus({Interval(std::abs(SCIPvarGetAggrConstant(v))),Interval()},times({Interval(std::abs(SCIPvarGetAggrScalar(v))),Interval()},variableEnvelope(SCIPvarGetAggrVar(v),depth+1)));
      if(status==SCIP_VARSTATUS_MULTAGGR)
      {
         Envelope result{Interval(std::abs(SCIPvarGetMultaggrConstant(v))),Interval()};
         for(int i=0;i<SCIPvarGetMultaggrNVars(v);++i) result=plus(result,times({Interval(std::abs(SCIPvarGetMultaggrScalars(v)[i])),Interval()},variableEnvelope(SCIPvarGetMultaggrVars(v)[i],depth+1)));
         return result;
      }
      throw Refusal("unsupported native evaluation alias");
   }
   Envelope rowEnvelope(SCIP_CONS* cons,std::size_t& count)
   {
      const char* name=SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      if(std::strcmp(name,"nonlinear")==0) return expressionEnvelope(SCIPgetExprNonlinear(cons),[&](SCIP_VAR* v){return variableEnvelope(v);},count);
      Envelope result;
      if(std::strcmp(name,"linear")==0)
      {
         for(int i=0;i<SCIPgetNVarsLinear(scip,cons);++i)
         { count+=4; result=plus(result,times({Interval(std::abs(SCIPgetValsLinear(scip,cons)[i])),Interval()},variableEnvelope(SCIPgetVarsLinear(scip,cons)[i]))); }
      }
      else if(std::strcmp(name,"varbound")==0)
      { count+=8; result=plus(variableEnvelope(SCIPgetVarVarbound(scip,cons)),times({Interval(std::abs(SCIPgetVbdcoefVarbound(scip,cons))),Interval()},variableEnvelope(SCIPgetVbdvarVarbound(scip,cons)))); }
      else throw Refusal("unsupported row evaluation witness");
      return result;
   }
   Row stored(SCIP_CONS* cons)
   {
      Row r; r.source=cons;
      const char* name=SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      if( std::strcmp(name,"linear")==0 )
      {
         r.lhs=SCIPgetLhsLinear(scip,cons); r.rhs=SCIPgetRhsLinear(scip,cons);
         std::set<SCIP_VAR*> seen;
         for( int i=0;i<SCIPgetNVarsLinear(scip,cons);++i )
         {
            SCIP_VAR* v=SCIPgetVarsLinear(scip,cons)[i];
            if( !seen.insert(v).second ) throw Refusal("repeated stored linear column");
            for( const auto& t:reader.variable(v) ) reader.accumulate(r.polynomial,t.first,Interval(SCIPgetValsLinear(scip,cons)[i])*t.second);
         }
      }
      else if( std::strcmp(name,"varbound")==0 )
      {
         r.lhs=SCIPgetLhsVarbound(scip,cons); r.rhs=SCIPgetRhsVarbound(scip,cons);
         r.polynomial=reader.variable(SCIPgetVarVarbound(scip,cons));
         for( const auto& t:reader.variable(SCIPgetVbdvarVarbound(scip,cons)) ) reader.accumulate(r.polynomial,t.first,Interval(SCIPgetVbdcoefVarbound(scip,cons))*t.second);
      }
      else if( std::strcmp(name,"nonlinear")==0 )
      { r.lhs=SCIPgetLhsNonlinear(cons); r.rhs=SCIPgetRhsNonlinear(cons); r.polynomial=reader.expression(SCIPgetExprNonlinear(cons)); }
      else throw Refusal("unsupported native premise handler");
      return r;
   }
   double gamma(std::size_t n)
   { Interval nu=Interval(static_cast<double>(n))*Interval(std::ldexp(1.0,-53)); return (nu/(Interval(1)-nu)).hi(); }
   double residual(SCIP_CONS* cons,const Polynomial& expected,double side,bool lower)
   {
      // If presolve removed a row, or it holds only in the focused subtree, the
      // global bounds must supply its entire missing premise. This is often too
      // weak, but can never invent a row.
      if( !cons || SCIPconsIsDeleted(cons) || !SCIPconsIsActive(cons) || !SCIPconsIsChecked(cons) || SCIPconsIsLocal(cons) )
      {
         Interval activity=range(expected)-Interval(side);
         return std::max(0.0,lower ? -activity.lo() : activity.hi());
      }
      Row r=stored(cons); Interval scale;
      bool found=false;
      for( const auto& t:expected )
      {
         auto q=r.polynomial.find(t.first);
         if( degree(t.first)>0 && q!=r.polynomial.end() && t.second.point() && q->second.point() && t.second.lo()!=0 )
         { scale=q->second/t.second; if( scale.lo()>0 || scale.hi()<0 ) {found=true;break;} }
      }
      if( !found ) throw Refusal("unmatched native row scaling");
      double selected=(lower==(scale.lo()>0)) ? r.lhs : r.rhs;
      if( SCIPisInfinity(scip,std::abs(selected)) ) throw Refusal("missing finite native row side");
      Polynomial discrepancy=difference(r.polynomial,expected,scale);
      reader.accumulate(discrepancy,{-1,-1},scale*Interval(side)-Interval(selected));
      // Actual evaluation precedes the relative test. Row negation swaps its
      // sides and leaves this allowance unchanged.
      std::size_t count=0; Envelope norm=rowEnvelope(cons,count);
      if(!norm.relative.zero()) throw Refusal("unbounded factor row witness");
      double error=evaluationError(norm,2*(count+operations)+8).absolute.hi();
      Interval allowance=relativeAllowance(selected,epsilon)+Interval(error)+Interval(range(discrepancy).magnitude());
      return (allowance/Interval(std::min(std::abs(scale.lo()),std::abs(scale.hi())))).hi();
   }
   Polynomial replace(const Polynomial& p,double& payment)
   {
      Polynomial result;
      for( const auto& t:p )
      {
         auto known=degree(t.first)>0 ? semantics.find(t.first.first) : semantics.end();
         if( degree(t.first)>1 && (known!=semantics.end() || semantics.count(t.first.second)) ) throw Refusal("nonlinear priced product auxiliary");
         if( degree(t.first)==1 && known!=semantics.end() )
         {
            payment=(Interval(payment)+Interval(t.second.magnitude())*Interval(known->second.second)).hi();
            for( const auto& q:known->second.first ) reader.accumulate(result,q.first,t.second*q.second);
         }
         else reader.accumulate(result,t.first,t.second);
      }
      return result;
   }
public:
   Native(SCIP* instance,const Model& source,const std::vector<Factor>& factors,bool refine=false) : scip(instance),original(source),reader(instance,true),epsilon(std::max(SCIPfeastol(instance),SCIPgetLPFeastol(instance)))
   {
      checkPlatform();
      SCIP_Bool check=FALSE,relmax=FALSE;
      SCIP_CALL_ABORT(SCIPgetBoolParam(scip,"lp/checkprimfeas",&check));
      SCIP_CALL_ABORT(SCIPgetBoolParam(scip,"constraints/linear/checkrelmaxabs",&relmax));
      if( !check || relmax ) throw Refusal("unsupported LP or relative-max-abs acceptance");
      for( const auto& box:reader.coordinates().boxes )
      {
         double lo=box.first,hi=box.second;
         // Unbounded columns are isolated as a carrier before any evaluation.
         if( SCIPisInfinity(scip,-lo) || SCIPisInfinity(scip,hi) ) boxes.emplace_back(-SCIPinfinity(scip),SCIPinfinity(scip));
         else { double d=relativeAllowance(std::max(std::abs(lo),std::abs(hi)),epsilon).hi(); boxes.emplace_back((Interval(lo)-Interval(d)).lo(),(Interval(hi)+Interval(d)).hi()); }
      }
      SCIP_CONSHDLR* handler=SCIPfindConshdlr(scip,"and");
      if( handler ) for( int i=0;i<SCIPconshdlrGetNConss(handler);++i )
      {
         SCIP_CONS* cons=SCIPconshdlrGetConss(handler)[i];
         // A priced substitution must hold globally, not only in the focused subtree.
         if( !SCIPconsIsActive(cons) || !SCIPconsIsChecked(cons) || SCIPconsIsLocal(cons) || SCIPgetNVarsAnd(scip,cons)!=2 ) continue;
         SCIP_VAR** vars=SCIPgetVarsAnd(scip,cons); SCIP_VAR* y=SCIPgetResultantAnd(scip,cons);
         try
         {
            int k=active(y); double ri=radius(vars[0],true),rj=radius(vars[1],true);
            double dy=relativeAllowance(1,epsilon).hi();
            double deviation=(refine ? andCornerDeviation(ri,rj,dy,epsilon+gamma(16)*4) : andDeviation(ri,rj,dy,epsilon+gamma(16)*4)).hi();
            semantics.emplace(k,std::make_pair(reader.product(reader.variable(vars[0]),reader.variable(vars[1])),deviation));
         }
         catch( const Refusal& ) {}
      }
      for( const Factor& f:factors )
      {
         try
         {
            int k=active(f.auxiliary); double rho=radius(f.factor,true);
            std::vector<double> partner;
            Polynomial sum;
            for( std::size_t j=0;j<f.partners.size();++j )
            { partner.push_back(radius(f.partners[j],true)); for( const auto& t:reader.variable(f.partners[j]) ) reader.accumulate(sum,t.first,Interval(f.coefficients[j])*t.second); }
            Polynomial w=reader.variable(f.auxiliary),x=reader.variable(f.factor);
            Polynomial up=difference(w,x,Interval(f.upper));
            Polynomial low=difference(w,x,Interval(f.lower));
            double e0=std::max(residual(f.rows[0],up,0,false),residual(f.rows[1],low,0,true));
            Polynomial biglow=difference(sum,w),bigup=biglow;
            for( const auto& t:x ) { reader.accumulate(biglow,t.first,Interval(f.lower)*t.second); reader.accumulate(bigup,t.first,Interval(f.upper)*t.second); }
            double e1=std::max(residual(f.rows[2],biglow,f.lower,true),residual(f.rows[3],bigup,f.upper,false));
            double d=factorDeviation(f.lower,f.upper,f.coefficients,rho,partner,e0,e1).hi();
            semantics.emplace(k,std::make_pair(reader.product(x,sum),d));
         }
         catch( const Refusal& ) {} // A missing map leaves the full box difference payment below.
      }
      // Nonlinear-handler auxiliaries are relaxation-only: completing them
      // with the exact expression preserves every accepted model point. They
      // may carry cycle rows, but never enter the priced native substitution.
      std::map<int,std::pair<Polynomial,double>> cutmaps=semantics;
      SCIP_CONSHDLR* nonlinear=SCIPfindConshdlr(scip,"nonlinear");
      std::unordered_set<SCIP_EXPR*> visited;
      std::vector<SCIP_EXPR*> todo;
      if(nonlinear) for(int i=0;i<SCIPconshdlrGetNConss(nonlinear);++i)
      {
         SCIP_CONS* c=SCIPconshdlrGetConss(nonlinear)[i];
         if(SCIPconsIsActive(c)) todo.push_back(SCIPgetExprNonlinear(c));
      }
      while(!todo.empty())
      {
         charge(); SCIP_EXPR* expr=todo.back();todo.pop_back();
         if(!visited.insert(expr).second) continue;
         for(int i=0;i<SCIPexprGetNChildren(expr);++i) todo.push_back(SCIPexprGetChildren(expr)[i]);
         SCIP_VAR* aux=SCIPgetExprAuxVarNonlinear(expr);
         if(!aux || !SCIPvarIsRelaxationOnly(aux)) continue;
         if(std::strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(expr)),"prod")!=0 || SCIPexprGetNChildren(expr)!=2) continue;
         try { cutmaps.emplace(active(aux),std::make_pair(reader.expression(expr),0.0)); }
         catch(const Refusal&) {}
      }
      for(const auto& entry:cutmaps)
      {
         Monomial mono{-1,-1}; Interval coefficient; int count=0;
         for(const auto& q:entry.second.first) if(degree(q.first)==2) {mono=q.first;coefficient=q.second;++count;}
         if(count!=1 || (coefficient.lo()<=0 && coefficient.hi()>=0)) continue;
         Polynomial rest=entry.second.first; rest.erase(mono);
         products.emplace(mono,std::make_tuple(entry.first,coefficient,std::move(rest),entry.second.second));
      }

   }
   Polynomial disagreement(const Atom& edge,double& payment)
   {
      int anchor=static_cast<int>(original.variables.size());
      auto axis=[&](int i){return i==anchor ? Polynomial() : reader.variable(original.variables.at(i));};
      auto excursion=[&](int i)
      { if(i==anchor) return 0.0; Interval r=range(axis(i)); return std::max({0.0,-r.lo(),r.hi()-1.0}); };
      Polynomial a=axis(edge.u),b=axis(edge.v),value=a;
      for(const auto& t:b) reader.accumulate(value,t.first,t.second);
      double ea=excursion(edge.u),eb=excursion(edge.v);
      payment=(Interval(3)*(Interval(ea)+Interval(eb))+Interval(2)*Interval(ea)*Interval(eb)).hi();
      if(edge.u==anchor || edge.v==anchor) payment=std::max(ea,eb);
      else for(const auto& t:reader.product(a,b)) reader.accumulate(value,t.first,Interval(-2)*t.second);
      Polynomial mapped;
      for(const auto& t:value)
      {
         if(degree(t.first)<2) {reader.accumulate(mapped,t.first,t.second);continue;}
         auto found=products.find(t.first); if(found==products.end()) throw Refusal("missing native cycle product");
         const auto& witness=found->second; Interval coefficient=t.second/std::get<1>(witness);
         reader.accumulate(mapped,{std::get<0>(witness),-1},coefficient);
         for(const auto& part:std::get<2>(witness)) reader.accumulate(mapped,part.first,-coefficient*part.second);
         payment=(Interval(payment)+Interval(coefficient.magnitude())*Interval(std::get<3>(witness))).hi();
      }
      return mapped;
   }
   std::pair<std::vector<std::pair<SCIP_VAR*,double>>,double> cycleRow(const Cycle& mask)
   {
      std::map<int,int> incidence; bool odd=false; Polynomial row; Interval side(1);
      for(const Step& step:mask)
      {
         if(step.edge<0 || step.edge>=static_cast<int>(original.atoms.size())) throw Refusal("foreign cycle edge");
         const Atom& edge=original.atoms[step.edge]; ++incidence[edge.u]; ++incidence[edge.v]; odd^=step.odd;
         double payment=0; Polynomial t=disagreement(edge,payment); double sign=step.odd ? -1 : 1;
         for(const auto& q:t) reader.accumulate(row,q.first,Interval(sign)*q.second);
         side=side-Interval(payment)-(step.odd ? Interval(1) : Interval());
      }
      if(!odd || mask.size()<3) throw Refusal("invalid cycle odd mask");
      for(const auto& vertex:incidence) if(vertex.second%2) throw Refusal("invalid cycle incidence");
      auto constant=row.find({-1,-1});
      if(constant!=row.end()) {side=side-constant->second;row.erase(constant);}
      double largest=0; for(const auto& q:row) largest=std::max(largest,q.second.magnitude());
      if(largest==0 || !std::isfinite(largest)) throw Refusal("empty or nonfinite cycle row");
      int exponent=0; std::frexp(largest,&exponent); double scale=std::ldexp(1.0,exponent-1);
      if(!std::isfinite(scale) || scale<=0) throw Refusal("cycle scale overflow");
      side=side/Interval(scale);
      std::vector<std::pair<SCIP_VAR*,double>> result;
      for(const auto& q:row)
      {
         if(degree(q.first)!=1) throw Refusal("nonaffine cycle map");
         Interval coefficient=q.second/Interval(scale); double rounded=nativeRowCoefficient(scip,coefficient.lo());
         SCIP_VAR* var=reader.coordinates().variables.at(q.first.first);
         if(rounded!=0 && SCIPvarGetStatus(var)==SCIP_VARSTATUS_LOOSE && SCIPisEQ(scip,SCIPvarGetLbGlobal(var),SCIPvarGetUbGlobal(var)))
            throw Refusal("row builder would fold a nearly fixed loose column");
         Interval uncertainty=Interval(rounded)-coefficient;
         if(!uncertainty.zero() && boxes.at(q.first.first).magnitude()>=SCIPinfinity(scip))
            throw Refusal("uncertain cycle coefficient on an unbounded column");
         if(!uncertainty.zero()) side=side+Interval((uncertainty*boxes.at(q.first.first)).lo());
         if(rounded!=0) result.emplace_back(reader.coordinates().variables.at(q.first.first),rounded);
      }
      if(result.empty() || SCIPisInfinity(scip,std::abs(side.lo()))) throw Refusal("empty scaled cycle row");
      return {std::move(result),side.lo()};
   }
   double lpValue(const Polynomial& p)
   {
      double value=0;
      for(const auto& q:p)
      {
         if(degree(q.first)>1) throw Refusal("nonaffine cycle LP value");
         value+=q.second.lo()*(degree(q.first)==0 ? 1 : SCIPgetSolVal(scip,nullptr,reader.coordinates().variables.at(q.first.first)));
      }
      if(!std::isfinite(value)) throw Refusal("nonfinite LP proposal");
      return std::max(0.0,std::min(1.0,value));
   }

   double endpoint(double mathematical,bool refinePrice=false)
   {
      Interval scale(SCIPgetTransObjscale(scip));
      Polynomial objective;
      reader.accumulate(objective,{-1,-1},scale*Interval(SCIPgetTransObjoffset(scip))+Interval(static_cast<int>(SCIPgetObjsense(scip)))*Interval(SCIPgetOrigObjoffset(scip)));
      for( std::size_t i=0;i<reader.coordinates().variables.size();++i )
      {
         double c=SCIPvarGetObj(reader.coordinates().variables[i]);
         if( c!=0 ) reader.accumulate(objective,{static_cast<int>(i),-1},scale*Interval(c));
      }
      Polynomial lifted=objective;
      double residualabsolute=0,residualrelative=0;
      Polynomial originalcarrier=reader.variable(original.variables.at(original.carrier));
      int candidate=-1;
      for(const auto& t:originalcarrier) if(degree(t.first)>0)
      { if(degree(t.first)!=1 || candidate>=0) {candidate=-2;break;} candidate=t.first.first; }
      if(candidate>=0 && objective.count({candidate,-1})) carrier=candidate;
      // A live unbounded objective column needs a checked
      // finite-sided defining row; its acceptance is inverted below.
      for( const auto& t:objective ) if( degree(t.first)==1 && boxes[t.first.first].magnitude()>=SCIPinfinity(scip) )
      { if( carrier>=0 && carrier!=t.first.first ) throw Refusal("multiple unbounded price columns"); carrier=t.first.first; }
      if( carrier>=0 )
      {
         bool found=false;
         for( int i=0;i<SCIPgetNConss(scip) && !found;++i )
         {
            SCIP_CONS* cons=SCIPgetConss(scip)[i];
            if( !SCIPconsIsActive(cons) || !SCIPconsIsChecked(cons) ) continue;
            try
            {
               Row row=stored(cons); auto a=row.polynomial.find({carrier,-1});
               if( a==row.polynomial.end() ) continue;
               bool nonlinear=false; for( const auto& q:row.polynomial ) if( degree(q.first)==2 && (q.first.first==carrier || q.first.second==carrier) ) nonlinear=true;
               if( nonlinear ) continue;
               Interval m=objective.at({carrier,-1})/a->second;
               if( m.lo()<=0 && m.hi()>=0 ) continue;
               double side=m.lo()>0 ? row.lhs : row.rhs;
               if( SCIPisInfinity(scip,std::abs(side)) ) continue;
               std::size_t count=0; Envelope norm=rowEnvelope(cons,count);
               Envelope error=evaluationError(norm,2*(count+operations)+8);
               residualabsolute=(Interval(m.magnitude())*(relativeAllowance(side,epsilon)+error.absolute)).hi();
               residualrelative=(error.relative/Interval(std::min(std::abs(a->second.lo()),std::abs(a->second.hi())))).hi();
               lifted=difference(objective,row.polynomial,m); lifted.erase({carrier,-1}); reader.accumulate(lifted,{-1,-1},m*Interval(side));
               found=true;
            }
            catch( const Refusal& ) {}
         }
         if( !found ) throw Refusal("no certified native affine carrier");
      }
      double payment=0;
      Polynomial semantic=replace(lifted,payment);
      Polynomial source=reader.compose(original.original,original.variables);
      double correction=range(difference(semantic,source)).lo();
      if(refinePrice)
      {
         Polynomial discrepancy=difference(semantic,source),folded=discrepancy;
         Interval squarepayment;
         double rho=(Interval(epsilon)+Interval(gammaBound(4))*Interval(2)).hi();
         for(const auto& t:discrepancy)
            if(degree(t.first)==2 && t.first.first==t.first.second && reader.coordinates().binary.at(t.first.first))
            {
               charge();folded.erase(t.first);
               reader.accumulate(folded,{t.first.first,-1},t.second);
               // x=b+e gives x*x-x=(2*b-1)*e+e*e, b in {0,1}.
               squarepayment=squarepayment+Interval(t.second.magnitude())*Interval(rho)*(Interval(1)+Interval(rho));
            }
         double lower=range(folded).lo();
         std::map<int,unsigned> support;
         bool multiaffine=true;
         for(const auto& t:folded)
         {
            if(degree(t.first)>0) support.emplace(t.first.first,0);
            if(degree(t.first)>1)
            {support.emplace(t.first.second,0);if(t.first.first==t.first.second) multiaffine=false;}
         }
         std::size_t vertices=1,limit=(2000000-operations)/2/std::max<std::size_t>(1,folded.size());
         for(auto& v:support)
         {if(vertices>limit/2){multiaffine=false;break;}v.second=static_cast<unsigned>(vertices);vertices*=2;}
         if(multiaffine)
         {
            double cornerlower=SCIPinfinity(scip);
            for(std::size_t mask=0;mask<vertices;++mask)
            {
               Interval value;
               for(const auto& t:folded)
               {
                  charge();Interval term=t.second;
                  if(degree(t.first)>0)
                  {int i=t.first.first;term=term*Interval(mask&support.at(i) ? boxes[i].hi() : boxes[i].lo());}
                  if(degree(t.first)>1)
                  {int i=t.first.second;term=term*Interval(mask&support.at(i) ? boxes[i].hi() : boxes[i].lo());}
                  value=value+term;
               }
               cornerlower=std::min(cornerlower,value.lo());
            }
            lower=std::max(lower,cornerlower);
         }
         correction=std::max(correction,(Interval(lower)-squarepayment).lo());
      }
      Interval movement;
      std::vector<double> eta;
      std::set<int> needed;
      for(const auto& t:original.original) if(degree(t.first)>0)
      {needed.insert(t.first.first);if(degree(t.first)>1) needed.insert(t.first.second);}
      for( std::size_t i=0;i<original.variables.size();++i )
      {
         if(!needed.count(static_cast<int>(i))) {eta.push_back(0);continue;}
         Polynomial p=reader.variable(original.variables[i]); Interval v=range(p);
         auto b=original.boxes[i]; double d=std::max({0.0,b.first-v.lo(),v.hi()-b.second});
         if( original.binary[i] ) d=std::max(d,radius(original.variables[i],true));
         eta.push_back(d);
      }
      for( const auto& t:original.original )
      {
         if( degree(t.first)==1 ) movement=movement+Interval(t.second.magnitude())*Interval(eta[t.first.first]);
         else if( degree(t.first)==2 )
         { double a=eta[t.first.first],b=eta[t.first.second]; movement=movement+Interval(t.second.magnitude())*(Interval(a)+Interval(b)+Interval(a)*Interval(b)); }
      }
      if(refinePrice) movement=Interval(std::min(movement.hi(),gradientMovement(original,eta)));
      Polynomial other=objective; if( carrier>=0 ) other.erase({carrier,-1});
      double othermagnitude=magnitude(other);
      Interval norm;
      for(const auto& t:objective) if(degree(t.first)==1 && t.first.first!=carrier) norm=norm+Interval(t.second.magnitude())*Interval(boxes[t.first.first].magnitude());
      norm=norm+Interval(std::abs(SCIPgetOrigObjoffset(scip)))+Interval(std::abs(SCIPgetTransObjoffset(scip)))*scale;
      Interval g(gammaBound(2*reader.coordinates().variables.size()+16));
      Interval underflow=Interval(std::numeric_limits<double>::denorm_min())*Interval(static_cast<double>(2*reader.coordinates().variables.size()+32))*(Interval(1)+Interval(std::abs(SCIPgetTransObjscale(scip))));
      double valuepoint=invertPrice(mathematical,(movement+Interval(payment))-Interval(correction),Interval(residualabsolute),Interval(residualrelative),g*norm+underflow,g,Interval(othermagnitude));
      if(refinePrice)
      {
         // This alternative uses only the current objective and accepted
         // global variable bounds, independently of any retained dual floor.
         try
         {
            Interval boxnorm=norm;
            auto priced=objective.find({carrier,-1});
            if(carrier>=0 && priced!=objective.end())
               boxnorm=boxnorm+Interval(priced->second.magnitude())*Interval(boxes[carrier].magnitude());
            valuepoint=std::max(valuepoint,(range(objective)-g*boxnorm-underflow).lo());
         }
         catch(const Refusal&) {} // An unbounded price column supplies no box floor.
      }
      Interval value(std::min(valuepoint,originalEndpoint(scip,original,mathematical,refinePrice)));
      if( SCIPisInfinity(scip,std::abs(value.lo())) ) throw Refusal("native bound infinity");
      return value.lo();
   }
};
}
#endif
