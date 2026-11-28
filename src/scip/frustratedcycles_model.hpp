/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
/** @file frustratedcycles_model.hpp
 *  @brief Private budgeted normalization of the original stored problem.
 */
#ifndef SCIP_FRUSTRATEDCYCLES_MODEL_HPP
#define SCIP_FRUSTRATEDCYCLES_MODEL_HPP
#include "scip/frustratedcycles_graph.hpp"
#include "scip/scip.h"
#include "scip/interrupt.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_var.h"
#include "scip/expr_value.h"
#include "scip/expr_sum.h"
#include "scip/expr_product.h"
#include "scip/expr_pow.h"
#include <cstring>
#include <set>

namespace frustratedcycles
{
using Monomial = std::pair<int,int>; // (-1,-1), (i,-1), or sorted (i,j).
using Polynomial = std::map<Monomial,Interval>;
inline int degree(Monomial m) { return m.first < 0 ? 0 : m.second < 0 ? 1 : 2; }

struct Row
{
   Polynomial polynomial;
   double lhs; double rhs;
   SCIP_CONS* source = nullptr;
};

struct Model
{
   std::vector<SCIP_VAR*> variables;
   std::vector<std::pair<double,double>> boxes;
   std::vector<bool> binary;
   Polynomial polynomial;
   Polynomial original;
   Polynomial objective;
   std::vector<Row> rows;
   std::vector<Atom> atoms;
   Interval constant;
   Interval half;
   int carrier = -1;
   int carrierrow = -1;
   Interval multiplier{1.0};
};

class Reader
{
   SCIP* scip;
   bool native;
   Model data;
   std::unordered_map<SCIP_VAR*,int> indices;
   std::unordered_map<SCIP_VAR*,Polynomial> aliases;
   std::set<int> unboundedproducts;
   std::uint64_t operations = 0, visits = 0;

   void charge(std::uint64_t count = 1)
   {
      operations += count;
      if( operations > 2000000 || visits > 1000000 ) throw Refusal("normalization work budget");
      if( operations%1024 < count && stopped() ) throw Refusal("normalization deadline");
   }
   /* The model is read in the separator's init callback, in the transformed stage. There, with a stored
    * solution, upstream SCIPisStopped() calls SCIPgetGap(), which this stage does not allow (a stage error in
    * debug builds). Outside the stages from presolving to solved, only the interrupt flags and the time limit
    * are read. */
   bool stopped() const
   {
      SCIP_STAGE stage = SCIPgetStage(scip);
      if( stage >= SCIP_STAGE_PRESOLVING && stage <= SCIP_STAGE_SOLVED ) return SCIPisStopped(scip);
      double limit = SCIPinfinity(scip);
      return SCIPisSolveInterrupted(scip) || SCIPinterrupted()
         || (SCIPgetRealParam(scip, "limits/time", &limit) == SCIP_OKAY && SCIPgetSolvingTime(scip) >= limit);
   }
   void add(Polynomial& poly, Monomial mono, Interval coefficient)
   {
      charge();
      auto found = poly.find(mono);
      if( found != poly.end() ) coefficient = found->second+coefficient;
      if( coefficient.zero() ) poly.erase(mono);
      else poly[mono] = coefficient;
      if( poly.size() > 200000 ) throw Refusal("polynomial term budget");
   }
   Polynomial copy(const Polynomial& poly) { charge(poly.size()); return poly; }
   Polynomial multiply(const Polynomial& a, const Polynomial& b)
   {
      Polynomial result;
      for( const auto& left : a ) for( const auto& right : b )
      {
         int d = degree(left.first)+degree(right.first);
         if( d > 2 ) throw Refusal("nonquadratic expression");
         Monomial mono;
         if( degree(left.first) == 0 ) mono = right.first;
         else if( degree(right.first) == 0 ) mono = left.first;
         else mono = std::minmax(left.first.first,right.first.first);
         if( d == 2 )
         {
            if( !native && mono.first == mono.second && !data.binary[mono.first] ) throw Refusal("continuous square");
            for( int i : {mono.first,mono.second} )
               if( SCIPisInfinity(scip,-data.boxes[i].first) || SCIPisInfinity(scip,data.boxes[i].second) ) unboundedproducts.insert(i);
         }
         add(result,mono,left.second*right.second);
      }
      return result;
   }

   using Term = std::pair<SCIP_EXPR*,Interval>;
   std::vector<Term> terms(SCIP_EXPR* root)
   {
      std::vector<Term> todo{{root,Interval(1.0)}}, result;
      while( !todo.empty() )
      {
         Term entry = todo.back(); todo.pop_back(); ++visits; charge();
         if( std::strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(entry.first)),"sum") == 0 )
         {
            double constant = SCIPgetConstantExprSum(entry.first);
            if( constant != 0.0 ) result.emplace_back(nullptr,entry.second*Interval(constant));
            SCIP_EXPR** children = SCIPexprGetChildren(entry.first);
            SCIP_Real* coefficients = SCIPgetCoefsExprSum(entry.first);
            charge(SCIPexprGetNChildren(entry.first));
            for( int i = SCIPexprGetNChildren(entry.first)-1; i >= 0; --i )
               todo.emplace_back(children[i],entry.second*Interval(coefficients[i]));
         }
         else result.push_back(entry);
      }
      return result;
   }

   Polynomial expand(SCIP_EXPR* root)
   {
      struct Plan { std::string operation; std::vector<Term> children; };
      std::unordered_map<SCIP_EXPR*,Polynomial> cache;
      std::unordered_map<SCIP_EXPR*,Plan> plans;
      std::vector<std::pair<SCIP_EXPR*,bool>> stack{{root,false}};
      while( !stack.empty() )
      {
         auto entry = stack.back(); stack.pop_back(); SCIP_EXPR* expr = entry.first;
         if( cache.count(expr) ) continue;
         if( !entry.second )
         {
            ++visits; charge();
            const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
            if( std::strcmp(name,"val") == 0 )
            { cache[expr][{-1,-1}] = Interval(SCIPgetValueExprValue(expr)).checked(); continue; }
            if( std::strcmp(name,"var") == 0 )
            {
               if( native ) { cache[expr] = variable(SCIPgetVarExprVar(expr)); continue; }
               auto found = indices.find(SCIPgetVarExprVar(expr));
               if( found == indices.end() ) throw Refusal("foreign original variable");
               int i = found->second;
               if( data.boxes[i].first == data.boxes[i].second ) cache[expr][{-1,-1}] = Interval(data.boxes[i].first).checked();
               else cache[expr][{i,-1}] = Interval(1.0);
               continue;
            }
            Plan plan; plan.operation = name;
            if( plan.operation == "sum" ) plan.children = terms(expr);
            else if( plan.operation == "prod" || plan.operation == "pow" )
            {
               charge(SCIPexprGetNChildren(expr));
               for( int i = 0; i < SCIPexprGetNChildren(expr); ++i ) plan.children.emplace_back(SCIPexprGetChildren(expr)[i],Interval(1.0));
            }
            else throw Refusal(std::string("unsupported expression handler: ")+name);
            stack.emplace_back(expr,true);
            for( auto it = plan.children.rbegin(); it != plan.children.rend(); ++it ) if( it->first ) stack.emplace_back(it->first,false);
            plans.emplace(expr,std::move(plan));
            continue;
         }
         Plan plan = std::move(plans.at(expr)); plans.erase(expr); Polynomial result;
         if( plan.operation == "sum" )
         {
            for( const auto& term : plan.children )
            {
               if( !term.first ) { add(result,{-1,-1},term.second); continue; }
               for( const auto& coefficient : cache.at(term.first) ) add(result,coefficient.first,term.second*coefficient.second);
            }
         }
         else if( plan.operation == "pow" )
         {
            double exponent = SCIPgetExponentExprPow(expr);
            if( plan.children.size() != 1 || (exponent != 0.0 && exponent != 1.0 && exponent != 2.0) ) throw Refusal("unsupported power");
            if( exponent == 0.0 ) result[{-1,-1}] = Interval(1.0);
            else if( exponent == 1.0 ) result = copy(cache.at(plan.children[0].first));
            else result = multiply(cache.at(plan.children[0].first),cache.at(plan.children[0].first));
         }
         else
         {
            result[{-1,-1}] = Interval(SCIPgetCoefExprProduct(expr)).checked();
            for( const auto& child : plan.children ) result = multiply(result,cache.at(child.first));
         }
         cache.emplace(expr,std::move(result));
      }
      return std::move(cache.at(root));
   }

   void fold(Polynomial& poly)
   {
      Polynomial original = copy(poly);
      for( const auto& term : original ) if( degree(term.first) == 2 && term.first.first == term.first.second )
      { poly.erase(term.first); add(poly,{term.first.first,-1},term.second); }
   }
   static Interval value(const Polynomial& poly, const std::vector<Interval>& point,
      const std::map<Monomial,Interval>* products = nullptr)
   {
      Interval result;
      for( const auto& term : poly )
      {
         Interval monomial(1.0);
         if( degree(term.first) == 1 ) monomial = point[term.first.first];
         else if( degree(term.first) == 2 )
            monomial = products ? products->at(term.first) : point[term.first.first]*point[term.first.second];
         result = result+term.second*monomial;
      }
      return result;
   }

public:
   explicit Reader(SCIP* instance, bool transformed = false) : scip(instance), native(transformed)
   {
      SCIP_VAR** variables = native ? SCIPgetVars(scip) : SCIPgetOrigVars(scip);
      int nvariables = native ? SCIPgetNVars(scip) : SCIPgetNOrigVars(scip);
      for( int i = 0; i < nvariables; ++i )
      {
         SCIP_VAR* var = variables[i]; indices.emplace(var,i); data.variables.push_back(var);
         double lo = native ? SCIPvarGetLbGlobal(var) : SCIPvarGetLbOriginal(var);
         double hi = native ? SCIPvarGetUbGlobal(var) : SCIPvarGetUbOriginal(var);
         if( std::isnan(lo) || std::isnan(hi) || lo > hi ) throw Refusal("invalid original box");
         data.boxes.emplace_back(lo,hi);
         data.binary.push_back((SCIPvarGetType(var) == SCIP_VARTYPE_BINARY || SCIPvarGetType(var) == SCIP_VARTYPE_INTEGER) && lo >= 0.0 && hi <= 1.0);
         double objective = native ? 0.0 : static_cast<int>(SCIPgetObjsense(scip))*SCIPvarGetObj(var);
         if( objective != 0.0 )
         {
            if( lo == hi ) add(data.objective,{-1,-1},Interval(objective)*Interval(lo));
            else add(data.objective,{i,-1},Interval(objective));
         }
      }
      if( !native ) add(data.objective,{-1,-1},Interval(static_cast<int>(SCIPgetObjsense(scip)))*Interval(SCIPgetOrigObjoffset(scip)));
   }

   const Model& coordinates() const { return data; }
   Polynomial expression(SCIP_EXPR* expr) { return expand(expr); }
   void accumulate(Polynomial& target, Monomial mono, Interval coefficient) { add(target,mono,coefficient); }
   Polynomial product(const Polynomial& left, const Polynomial& right) { return multiply(left,right); }

   /** Exact affine presolve identities, with enclosing coefficient arithmetic. */
   Polynomial variable(SCIP_VAR* var, int depth = 0)
   {
      if( !native || var == nullptr || depth > 64 ) throw Refusal("unsupported native variable chain");
      charge();
      auto known = aliases.find(var);
      if( known != aliases.end() ) return copy(known->second);
      Polynomial result;
      switch( SCIPvarGetStatus(var) )
      {
      case SCIP_VARSTATUS_ORIGINAL:
         result = variable(SCIPvarGetTransVar(var),depth+1); break;
      case SCIP_VARSTATUS_LOOSE:
      case SCIP_VARSTATUS_COLUMN:
      {
         auto found = indices.find(var);
         if( found == indices.end() ) throw Refusal("foreign active variable");
         result[{found->second,-1}] = Interval(1.0); break;
      }
      case SCIP_VARSTATUS_FIXED:
         result[{-1,-1}] = Interval(SCIPvarGetLbGlobal(var)).checked(); break;
      case SCIP_VARSTATUS_NEGATED:
      case SCIP_VARSTATUS_AGGREGATED:
      {
         bool negated = SCIPvarGetStatus(var)==SCIP_VARSTATUS_NEGATED;
         SCIP_VAR* child = negated ? SCIPvarGetNegationVar(var) : SCIPvarGetAggrVar(var);
         Interval scale(negated ? -1.0 : SCIPvarGetAggrScalar(var));
         result[{-1,-1}] = Interval(negated ? SCIPvarGetNegationConstant(var) : SCIPvarGetAggrConstant(var));
         for( const auto& term : variable(child,depth+1) ) add(result,term.first,scale*term.second);
         break;
      }
      case SCIP_VARSTATUS_MULTAGGR:
      {
         result[{-1,-1}] = Interval(SCIPvarGetMultaggrConstant(var));
         SCIP_VAR** children = SCIPvarGetMultaggrVars(var);
         SCIP_Real* scales = SCIPvarGetMultaggrScalars(var);
         for( int i=0; i<SCIPvarGetMultaggrNVars(var); ++i )
            for( const auto& term : variable(children[i],depth+1) ) add(result,term.first,Interval(scales[i])*term.second);
         break;
      }
      default: throw Refusal("unsupported native variable status");
      }
      aliases.emplace(var,copy(result));
      return result;
   }

   Polynomial compose(const Polynomial& polynomial, const std::vector<SCIP_VAR*>& variables)
   {
      Polynomial result;
      for( const auto& term : polynomial )
      {
         Polynomial expansion;
         if( degree(term.first)==0 ) expansion[{-1,-1}]=Interval(1.0);
         else
         {
            expansion=variable(variables.at(term.first.first));
            if( degree(term.first)==2 ) expansion=multiply(expansion,variable(variables.at(term.first.second)));
         }
         for( const auto& part : expansion ) add(result,part.first,term.second*part.second);
      }
      return result;
   }

   /** A refusal-only screen, before any expression is expanded: a linear row whose variables are all fixed or have
    *  box [0,1] is evaluated with each unfixed variable at 1/2, the value the half-point predictor gives every
    *  product variable, and the model is refused if the row fails. Rows with other variables are left to the
    *  predictor. It can refuse a model that the predictor accepts, when a linear-only variable of a failing row
    *  sits at a box end there, so it runs only where the caller asks for it. It reads at most one million
    *  coefficients and is not charged to the normalization budget. */
   void screen()
   {
      std::uint64_t read = 0;
      SCIP_CONS** conss = SCIPgetOrigConss(scip);
      for( int i = 0; i < SCIPgetNOrigConss(scip); ++i )
      {
         if( std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(conss[i])),"linear") != 0 ) continue;
         int n = SCIPgetNVarsLinear(scip,conss[i]);
         read += n;
         if( read > 1000000 ) return;
         SCIP_VAR** variables = SCIPgetVarsLinear(scip,conss[i]);
         SCIP_Real* coefficients = SCIPgetValsLinear(scip,conss[i]);
         Interval activity; bool unit = true;
         for( int j = 0; j < n && unit; ++j )
         {
            auto found = indices.find(variables[j]);
            if( found == indices.end() ) { unit = false; break; }
            const auto& box = data.boxes[found->second];
            if( box.first == box.second ) activity = activity+Interval(coefficients[j])*Interval(box.first);
            else if( box == std::make_pair(0.0,1.0) ) activity = activity+Interval(coefficients[j])*Interval(0.5);
            else unit = false;
         }
         if( !unit ) continue;
         double lhs = SCIPgetLhsLinear(scip,conss[i]), rhs = SCIPgetRhsLinear(scip,conss[i]);
         if( (!SCIPisInfinity(scip,-lhs) && activity.lo() < lhs) || (!SCIPisInfinity(scip,rhs) && activity.hi() > rhs) ) throw Refusal("half-point affine screen");
      }
   }

   /** With screened, the half-point screen runs first; see screen(). */
   Model capture(bool screened = false)
   {
      if( native ) throw Refusal("original capture requested from native coordinates");
      if( screened ) screen();
      SCIP_CONS** conss = SCIPgetOrigConss(scip);
      std::vector<int> nonlinear;
      for( int i = 0; i < SCIPgetNOrigConss(scip); ++i )
      {
         Row row; row.source = conss[i];
         const char* handler = SCIPconshdlrGetName(SCIPconsGetHdlr(conss[i]));
         if( std::strcmp(handler,"linear") == 0 )
         {
            row.lhs = SCIPgetLhsLinear(scip,conss[i]); row.rhs = SCIPgetRhsLinear(scip,conss[i]);
            SCIP_VAR** variables = SCIPgetVarsLinear(scip,conss[i]);
            SCIP_Real* coefficients = SCIPgetValsLinear(scip,conss[i]);
            for( int j = 0; j < SCIPgetNVarsLinear(scip,conss[i]); ++j )
            {
               auto found = indices.find(variables[j]);
               if( found == indices.end() ) throw Refusal("foreign original row variable");
               int v = found->second;
               if( data.boxes[v].first == data.boxes[v].second ) add(row.polynomial,{-1,-1},Interval(coefficients[j])*Interval(data.boxes[v].first));
               else add(row.polynomial,{v,-1},Interval(coefficients[j]));
            }
         }
         else if( std::strcmp(handler,"nonlinear") == 0 )
         {
            row.polynomial = expand(SCIPgetExprNonlinear(conss[i]));
            row.lhs = SCIPgetLhsNonlinear(conss[i]); row.rhs = SCIPgetRhsNonlinear(conss[i]);
         }
         else throw Refusal("unsupported original constraint handler");
         if( std::any_of(row.polynomial.begin(),row.polynomial.end(),[](const std::pair<const Monomial,Interval>& t){return degree(t.first)==2;}) ) nonlinear.push_back(i);
         data.rows.push_back(std::move(row));
      }
      if( nonlinear.size() != 1 ) throw Refusal("no unique quadratic carrier");
      int r = nonlinear[0]; const Row& row = data.rows[r];
      for( const auto& term : data.objective ) if( degree(term.first) == 1 )
      {
         int i = term.first.first;
         auto coefficient = row.polynomial.find({i,-1});
         if( coefficient == row.polynomial.end() ) continue;
         bool used = unboundedproducts.count(i) != 0;
         for( const auto& t : row.polynomial ) if( degree(t.first) == 2 && (t.first.first==i || t.first.second==i) ) used = true;
         for( int j = 0; j < static_cast<int>(data.rows.size()); ++j ) if( j != r )
            for( const auto& t : data.rows[j].polynomial ) if( t.first.first==i || t.first.second==i ) used = true;
         if( used ) continue;
         Interval m = term.second/coefficient->second;
         bool lower = m.lo() > 0.0, upper = m.hi() < 0.0;
         if( (!lower && !upper) || (lower && SCIPisInfinity(scip,-row.lhs)) || (upper && SCIPisInfinity(scip,row.rhs)) ) continue;
         if( data.carrier >= 0 ) throw Refusal("ambiguous objective carrier");
         data.carrier = i; data.carrierrow = r; data.multiplier = m;
         data.polynomial = copy(data.objective);
         add(data.polynomial,{-1,-1},m*Interval(lower ? row.lhs : row.rhs));
         for( const auto& t : row.polynomial ) add(data.polynomial,t.first,-m*t.second);
         // m*a=b is an exact symbolic identity, even when interval division
         // cannot represent m by a singleton. Do not leave a free z residue.
         data.polynomial.erase({i,-1});
      }
      if( data.carrier < 0 ) throw Refusal("unsupported carrier orientation");
      data.original = copy(data.polynomial); fold(data.polynomial);
      std::set<int> productvertices;
      for( const auto& term : data.polynomial ) if( degree(term.first) == 2 )
      { productvertices.insert(term.first.first); productvertices.insert(term.first.second); }
      if( productvertices.empty() ) throw Refusal("no product edges");
      for( int i : productvertices ) if( data.boxes[i] != std::make_pair(0.0,1.0) ) throw Refusal("non-unit product box");
      std::vector<Interval> point;
      data.constant = data.polynomial.count({-1,-1}) ? data.polynomial.at({-1,-1}) : Interval();
      for( int i = 0; i < static_cast<int>(data.variables.size()); ++i )
      {
         auto linear = data.polynomial.find({i,-1});
         double lo = data.boxes[i].first, hi = data.boxes[i].second;
         Interval x(std::min(hi,std::max(lo,0.5)));
         if( productvertices.count(i) ) x = Interval(0.5);
         else if( linear != data.polynomial.end() && !linear->second.zero() )
         {
            if( linear->second.lo() >= 0.0 && !SCIPisInfinity(scip,-lo) ) x = Interval(lo);
            else if( linear->second.hi() <= 0.0 && !SCIPisInfinity(scip,hi) ) x = Interval(hi);
            else throw Refusal("ambiguous linear minimizing endpoint");
            data.constant = data.constant+Interval((linear->second*x).lo());
         }
         point.push_back(x);
      }
      for( int i = 0; i < static_cast<int>(data.rows.size()); ++i ) if( i != data.carrierrow )
      {
         const Row& side = data.rows[i];
         if( std::any_of(side.polynomial.begin(),side.polynomial.end(),[](const std::pair<const Monomial,Interval>& t){return degree(t.first)==2;}) ) throw Refusal("quadratic side row");
         Interval activity = value(side.polynomial,point);
         if( (!SCIPisInfinity(scip,-side.lhs) && activity.lo() < side.lhs) || (!SCIPisInfinity(scip,side.rhs) && activity.hi() > side.rhs) ) throw Refusal("half-point side-row predictor");
      }
      std::map<int,Interval> fields;
      for( int i : productvertices ) if( data.polynomial.count({i,-1}) ) fields[i] = data.polynomial.at({i,-1});
      std::map<Monomial,Interval> products;
      auto atom = [&](int u,int v,Interval sigma)
      {
         if( sigma.lo() >= 0.0 ) { if( sigma.lo() > 0.0 ) data.atoms.push_back({u,v,sigma.lo(),false}); }
         else if( sigma.hi() <= 0.0 )
         { data.constant = data.constant+Interval(sigma.lo()); if( sigma.hi() < 0.0 ) data.atoms.push_back({u,v,-sigma.hi(),true}); }
         else data.constant = data.constant+Interval(sigma.lo());
      };
      for( const auto& term : data.polynomial ) if( degree(term.first)==2 )
      {
         Interval sigma = -term.second*Interval(0.5);
         if( sigma.lo() < 0.0 && sigma.hi() > 0.0 ) throw Refusal("uncertain predictor product sign");
         int i = term.first.first, j = term.first.second;
         atom(i,j,sigma); fields[i] = fields[i]+term.second*Interval(0.5); fields[j] = fields[j]+term.second*Interval(0.5);
         products[term.first] = Interval(sigma.lo() >= 0.0 ? 0.5 : 0.0);
      }
      int anchor = static_cast<int>(data.variables.size());
      for( const auto& field : fields ) atom(field.first,anchor,field.second);
      data.half = value(data.polynomial,point,&products);
      for( const auto& term : row.polynomial ) if( degree(term.first)==2 && term.first.first==term.first.second ) products[term.first] = point[term.first.first];
      point[data.carrier] = Interval();
      Interval z = (Interval(data.multiplier.lo()>0.0 ? row.lhs : row.rhs)-value(row.polynomial,point,&products))/row.polynomial.at({data.carrier,-1});
      auto box = data.boxes[data.carrier];
      if( (!SCIPisInfinity(scip,-box.first) && z.lo()<box.first) || (!SCIPisInfinity(scip,box.second) && z.hi()>box.second) ) throw Refusal("carrier predictor bound");
      if( data.atoms.size() > 200000 ) throw Refusal("atom storage budget");
      std::map<int,std::vector<std::pair<int,bool>>> adjacency;
      for( const auto& edge : data.atoms )
      { adjacency[edge.u].emplace_back(edge.v,edge.odd); adjacency[edge.v].emplace_back(edge.u,edge.odd); }
      std::map<int,bool> colour; bool frustrated = false;
      for( const auto& vertex : adjacency ) if( !colour.count(vertex.first) )
      {
         colour[vertex.first] = false; std::vector<int> todo{vertex.first};
         while( !todo.empty() )
         {
            int u = todo.back(); todo.pop_back();
            for( const auto& edge : adjacency[u] )
            {
               bool wanted = colour[u]^edge.second;
               auto known = colour.find(edge.first);
               if( known != colour.end() ) frustrated |= known->second != wanted;
               else { colour[edge.first] = wanted; todo.push_back(edge.first); }
            }
         }
      }
      if( !frustrated ) throw Refusal("balanced atom graph");
      return std::move(data);
   }
};
}
#endif
