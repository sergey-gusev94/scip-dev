/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */

/**@file presol_finitefibers.cpp
 * @brief Optional complete exact search on small finite polynomial fibers.
 *
 * All coefficients denote the exact rational value of the source binary64.
 * A complete finite search gives an optimum-preserving fixing of the integer
 * core. No result of an interrupted or unsupported search is published.
 *
 * Exact tests read stored binary64 values, while SCIP accepts points within
 * its feasibility tolerance, so 0.1*3 <= 0.3 is false here and true there.
 * Every test that can exclude a point therefore has three outcomes. Satisfied
 * exactly: the point may be accepted. Violated by more than a margin that
 * covers SCIP's tolerance and how far the row moves when the coordinates move
 * within theirs: the point may be excluded. Anything in between: the whole
 * attempt refuses. This covers row and bound tests at a point, false constant
 * equalities, integer domains and interval pruning.
 *
 * A continuous column completed exactly from an equality only has to satisfy
 * that row within its margin in SCIP. It gets a radius, the margin carried
 * through earlier radii and divided by its coefficient, which later tests add
 * in. The objective comparison gets a second radius from rounding alone: a
 * result refuses if it moves the objective by more than the gap tolerance or
 * by more than the winner's lead over another candidate.
 */
#include "scip/presol_finitefibers.h"
#include "scip/optimum_publication.h"
#include "scip/scipdefplugins.h"
#include "scip/scip_exact.h"
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <cmath>
#include <map>
#include <set>
#include <string>
#include <stdexcept>
#include <vector>

namespace
{
using Q = boost::multiprecision::cpp_rational;
using Key = std::vector<int>;
using Poly = std::map<Key, Q>;
struct Refusal {};
struct Budget
{
   SCIP* scip;
   int operations = 0;
   int nodes = 0;
   bool stopped = false;
   explicit Budget(SCIP* owner) : scip(owner) {}
   void step()
   {
      if( stopped || ++operations > 1000000 ) throw Refusal();
      if( operations % 1024 == 0 && SCIPisStopped(scip) ) { stopped = true; throw Refusal(); }
   }
   Q checked(const Q& x)
   {
      step();
      auto a = numerator(x); if( a < 0 ) a = -a;
      if( (a != 0 && boost::multiprecision::msb(a) >= 2048)
         || boost::multiprecision::msb(denominator(x)) >= 2048 ) throw Refusal();
      return x;
   }
};
struct Row
{
   SCIP_CONS* source = nullptr;
   Poly p;
   bool haslo = false;
   bool hashi = false;
   Q lo = 0;
   Q hi = 0;
};
struct Box
{
   bool finite = false;
   bool haslo = false;
   bool hashi = false;
   Q lo = 0;
   Q hi = 0;
};
struct Model
{
   struct Decoder
   {
      int target;
      int row;
      std::vector<int> variables;
      std::vector<Q> weights;
      Q offset;
      bool binary;
   };
   std::vector<SCIP_VAR*> vars;
   std::map<SCIP_VAR*, int> indices;
   std::vector<Box> boxes;
   std::vector<Box> originalBoxes;
   std::vector<bool> integral;
   std::vector<SCIP_VARTYPE> types;
   std::vector<SCIP_IMPLINTTYPE> impliedTypes;
   std::vector<bool> projectedIntegral;
   std::vector<bool> decoded;
   std::vector<Decoder> decoders;
   std::vector<Row> rows;
   /** A power of two at least SCIP's feasibility tolerance; small denominators keep powers cheap. */
   Q tolerance = 0;
   /** How far SCIP's value of each coordinate can be from an exact point of the search. */
   std::vector<Q> shift;
   Poly objective;
   std::vector<Q> linearCost;
   int carrier = -1;
   int carrierrow = -1;
   Poly carrierpoly;
   int n = 0;
   Key zero() const { return Key(n, 0); }
   bool isDecoderRow(int r) const
   {
      for( const auto& decoder : decoders ) if( decoder.row == r ) return true;
      return false;
   }
};

int gcd(int a, int b)
{
   while( b != 0 ) { int remainder = a % b; a = b; b = remainder; }
   return a;
}

Q power(Q x, int exponent, Budget& budget)
{
   if( exponent < 0 )
   {
      if( x == 0 ) throw Refusal();
      x = budget.checked(Q(1) / x);
      exponent = -exponent;
   }
   Q value = 1;
   for( int k = 0; k < exponent; ++k ) value = budget.checked(value * x);
   return value;
}

void add(Poly& target, const Poly& source, const Q& scale, Budget& budget)
{
   for( const auto& term : source )
   {
      Q value = budget.checked(target[term.first] + scale * term.second);
      if( value == 0 ) target.erase(term.first); else target[term.first] = value;
   }
   if( target.size() > 256 ) throw Refusal();
}

Poly multiply(const Poly& left, const Poly& right, Budget& budget)
{
   Poly result;
   for( const auto& a : left ) for( const auto& b : right )
   {
      Key key(a.first);
      int degree = 0;
      for( size_t i = 0; i < key.size(); ++i )
      {
         key[i] += b.first[i]; degree += std::abs(key[i]);
      }
      if( degree > 16 ) throw Refusal();
      Q value = budget.checked(result[key] + a.second * b.second);
      if( value == 0 ) result.erase(key); else result[key] = value;
      if( result.size() > 256 ) throw Refusal();
   }
   return result;
}

Poly parse(SCIP* scip, SCIP_EXPR* expr, const Model& model, Budget& budget, int depth = 0)
{
   budget.step();
   if( depth > 64 || ++budget.nodes > 4096 ) throw Refusal();
   if( SCIPisExprValue(scip, expr) )
   {
      double value = SCIPgetValueExprValue(expr);
      if( !std::isfinite(value) ) throw Refusal();
      return {{model.zero(), Q(value)}};
   }
   if( SCIPisExprVar(scip, expr) )
   {
      auto found = model.indices.find(SCIPgetVarExprVar(expr));
      if( found == model.indices.end() ) throw Refusal();
      Key key(model.zero()); key[found->second] = 1;
      return {{key, Q(1)}};
   }
   /* Visit every child before simplification, including zero coefficients or
    * zero powers. Unsupported hidden domains must never disappear. */
   int nchildren = SCIPexprGetNChildren(expr);
   if( nchildren > 256 ) throw Refusal();
   std::vector<Poly> children;
   for( int i = 0; i < nchildren; ++i )
      children.push_back(parse(scip, SCIPexprGetChildren(expr)[i], model, budget, depth + 1));
   if( SCIPisExprSum(scip, expr) )
   {
      double constant = SCIPgetConstantExprSum(expr);
      if( !std::isfinite(constant) ) throw Refusal();
      Poly result{{model.zero(), Q(constant)}};
      for( int i = 0; i < nchildren; ++i )
      {
         double coef = SCIPgetCoefsExprSum(expr)[i];
         if( !std::isfinite(coef) ) throw Refusal();
         add(result, children[i], Q(coef), budget);
      }
      return result;
   }
   if( SCIPisExprProduct(scip, expr) )
   {
      double coef = SCIPgetCoefExprProduct(expr);
      if( !std::isfinite(coef) ) throw Refusal();
      Poly result{{model.zero(), Q(coef)}};
      for( const auto& child : children ) result = multiply(result, child, budget);
      return result;
   }
   if( SCIPisExprPower(scip, expr) && nchildren == 1 )
   {
      double exponent = SCIPgetExponentExprPow(expr);
      if( !std::isfinite(exponent) || exponent != std::floor(exponent) || std::abs(exponent) > 8 )
         throw Refusal();
      if( exponent < 0 )
      {
         if( children[0].size() != 1 || children[0].begin()->second == 0 ) throw Refusal();
         const auto& term = *children[0].begin();
         Key key(term.first);
         int degree = 0;
         for( int i = 0; i < model.n; ++i )
         {
            if( key[i] != 0 && (!model.boxes[i].finite
               || (model.boxes[i].lo <= 0 && model.boxes[i].hi >= 0)) ) throw Refusal();
            key[i] *= int(exponent);
            degree += std::abs(key[i]);
            if( degree > 16 ) throw Refusal();
         }
         return {{key, power(term.second, int(exponent), budget)}};
      }
      Poly result{{model.zero(), Q(1)}};
      for( int k = 0; k < int(exponent); ++k ) result = multiply(result, children[0], budget);
      return result;
   }
   throw Refusal();
}

Q evaluate(const Poly& p, const std::vector<Q>& point, Budget& budget)
{
   Q value = 0;
   for( const auto& term : p )
   {
      Q product = term.second;
      for( size_t i = 0; i < point.size(); ++i )
         if( term.first[i] ) product = budget.checked(product * power(point[i], term.first[i], budget));
      value = budget.checked(value + product);
   }
   return value;
}

/** Rounds up to a binary64 value, to keep the denominators of radii small. */
Q up(const Q& x)
{
   double value = x.convert_to<double>();
   if( !std::isfinite(value) ) throw Refusal();
   while( Q(value) < x ) value = std::nextafter(value, HUGE_VAL);
   return Q(value);
}

Q floorRational(const Q& x)
{
   boost::multiprecision::cpp_int value = numerator(x) / denominator(x);
   if( x < 0 && numerator(x) % denominator(x) != 0 ) --value;
   return Q(value);
}

/** Bounds how far p can move when each coordinate i moves by at most reach[i]:
 *  |c prod x'^e - c prod x^e| <= |c| prod (|x| +- r)^e - |c| prod |x|^e. */
Q reachOf(const Poly& p, const std::vector<Q>& point, const std::vector<Q>& reach, Budget& budget)
{
   Q total = 0;
   for( const auto& term : p )
   {
      Q exact = abs(term.second), near = exact;
      for( size_t i = 0; i < point.size(); ++i ) if( term.first[i] )
      {
         int exponent = term.first[i];
         Q x = abs(point[i]);
         if( exponent < 0 && x <= reach[i] ) throw Refusal();
         exact = budget.checked(exact * power(x, exponent, budget));
         near = budget.checked(near * power(exponent > 0 ? Q(x + reach[i]) : Q(x - reach[i]), exponent, budget));
      }
      total = budget.checked(total + near - exact);
   }
   return total;
}

/** The sum of the absolute values of p's terms at the point. */
Q size(const Poly& p, const std::vector<Q>& point, Budget& budget)
{
   Q total = 0;
   for( const auto& term : p )
   {
      Q value = abs(term.second);
      for( size_t i = 0; i < point.size(); ++i )
         if( term.first[i] ) value = budget.checked(value * power(abs(point[i]), term.first[i], budget));
      total = budget.checked(total + value);
   }
   return total;
}

/** A side test at a point that SCIP may move by moved: 0 satisfied exactly, 1 inside
 *  SCIP's tolerance, so the attempt must refuse, 2 violated so far that SCIP rejects it too.
 *  SCIP accepts a row within feastol*max(1,|activity|,|side|), the relative linear check,
 *  which is wider than the absolute nonlinear one. Doubling covers ordinary rounding, and
 *  2^-44 times terms, the size of the row's terms, covers SCIP's own evaluation when they cancel. */
int sideTest(const Q& miss, const Q& value, const Q& side, const Q& moved, const Q& terms, const Q& tolerance, Budget& budget)
{
   if( miss <= 0 ) return 0;
   Q magnitude = std::max({Q(1), Q(abs(value) + moved), Q(abs(side))});
   return miss > budget.checked(2 * tolerance * magnitude + moved + terms * Q(std::ldexp(1.0, -44))) ? 2 : 1;
}

Poly specialize(const Poly& p, const std::vector<Q>& point, const std::vector<bool>& known, Budget& budget)
{
   Poly result;
   for( const auto& term : p )
   {
      Q coef = term.second;
      Key key(term.first);
      for( size_t i = 0; i < point.size(); ++i ) if( known[i] && key[i] )
      {
         coef = budget.checked(coef * power(point[i], key[i], budget)); key[i] = 0;
      }
      Q value = budget.checked(result[key] + coef);
      if( value == 0 ) result.erase(key); else result[key] = value;
   }
   return result;
}

/** Encloses p over the boxes, each widened by shift. terms bounds the size of p's terms there. */
std::pair<Q, Q> interval(const Poly& p, const std::vector<Box>& boxes, const std::vector<Q>& shift, Q& terms, Budget& budget)
{
   Q lo = 0, hi = 0;
   terms = 0;
   for( const auto& term : p )
   {
      Q a = term.second, b = term.second;
      for( size_t i = 0; i < boxes.size(); ++i ) if( term.first[i] )
      {
         if( !boxes[i].finite ) throw Refusal();
         int exponent = term.first[i];
         Q left = boxes[i].lo - shift[i], right = boxes[i].hi + shift[i];
         if( exponent < 0 && left <= 0 && right >= 0 ) throw Refusal();
         Q x = power(left, exponent, budget);
         Q y = power(right, exponent, budget);
         Q lower = std::min(x, y), upper = std::max(x, y);
         if( exponent > 0 && exponent % 2 == 0 && left <= 0 && right >= 0 ) lower = 0;
         Q products[] = {budget.checked(a * lower), budget.checked(a * upper),
            budget.checked(b * lower), budget.checked(b * upper)};
         a = *std::min_element(products, products + 4);
         b = *std::max_element(products, products + 4);
      }
      lo = budget.checked(lo + a); hi = budget.checked(hi + b);
      terms = budget.checked(terms + std::max(Q(abs(a)), Q(abs(b))));
   }
   return {lo, hi};
}

/** False only if SCIP rejects every point near the box: the enclosure over the box
 *  widened by each coordinate's shift misses a side by more than SCIP's tolerance. */
bool rowPossible(const Model& model, const Row& row, const std::vector<Box>& boxes, Budget& budget)
{
   /* Rows with an unbounded fiber are left to the exact leaf evaluator. */
   for( const auto& term : row.p ) for( size_t i = 0; i < boxes.size(); ++i )
      if( term.first[i] && !boxes[i].finite ) return true;
   Q terms;
   auto range = interval(row.p, boxes, model.shift, terms, budget);
   Q value = std::max(Q(abs(range.first)), Q(abs(range.second)));
   return !(row.haslo && sideTest(row.lo - range.second, value, row.lo, 0, terms, model.tolerance, budget) == 2)
      && !(row.hashi && sideTest(range.first - row.hi, value, row.hi, 0, terms, model.tolerance, budget) == 2);
}

/** True if the point holds exactly, false if SCIP rejects it too; otherwise refuse.
 *  SCIP may move coordinate i by reach[i]. */
bool feasible(const Model& model, const std::vector<Q>& point, const std::vector<Q>& reach, Budget& budget)
{
   bool undecided = false;
   for( int i = 0; i < model.n; ++i )
   {
      const Box& box = model.boxes[i];
      int lower = box.haslo ? sideTest(box.lo - point[i], point[i], box.lo, reach[i], 0, model.tolerance, budget) : 0;
      int upper = box.hashi ? sideTest(point[i] - box.hi, point[i], box.hi, reach[i], 0, model.tolerance, budget) : 0;
      if( lower == 2 || upper == 2 ) return false;
      undecided = undecided || lower == 1 || upper == 1;
   }
   for( const auto& row : model.rows )
   {
      Q value = evaluate(row.p, point, budget);
      if( (!row.haslo || value >= row.lo) && (!row.hashi || value <= row.hi) ) continue;
      Q moved = reachOf(row.p, point, reach, budget), terms = size(row.p, point, budget);
      int lower = row.haslo ? sideTest(row.lo - value, value, row.lo, moved, terms, model.tolerance, budget) : 0;
      int upper = row.hashi ? sideTest(value - row.hi, value, row.hi, moved, terms, model.tolerance, budget) : 0;
      if( lower == 2 || upper == 2 ) return false;
      undecided = true;
   }
   if( undecided ) throw Refusal();
   return true;
}

Row captureRow(SCIP* scip, SCIP_CONS* cons, const Model& model, Budget& budget)
{
      budget.step();
      if( SCIPconsIsModifiable(cons) || SCIPconsIsLocal(cons) ) throw Refusal();
      const char* name = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      Row row; row.source = cons;
      double lo, hi;
      if( std::string(name) == "linear" )
      {
         SCIP_VAR** vars = SCIPgetVarsLinear(scip, cons);
         double* coefs = SCIPgetValsLinear(scip, cons);
         for( int j = 0; j < SCIPgetNVarsLinear(scip, cons); ++j )
         {
            auto found = model.indices.find(vars[j]);
            if( found == model.indices.end() || !std::isfinite(coefs[j]) ) throw Refusal();
            Key key(model.zero()); key[found->second] = 1;
            row.p[key] = budget.checked(row.p[key] + Q(coefs[j]));
         }
         lo = SCIPgetLhsLinear(scip, cons); hi = SCIPgetRhsLinear(scip, cons);
      }
      else if( std::string(name) == "nonlinear" )
      {
         row.p = parse(scip, SCIPgetExprNonlinear(cons), model, budget);
         lo = SCIPgetLhsNonlinear(cons); hi = SCIPgetRhsNonlinear(cons);
      }
      else throw Refusal();
      row.haslo = !SCIPisInfinity(scip, -lo); row.hashi = !SCIPisInfinity(scip, hi);
      if( row.haslo ) { if( !std::isfinite(lo) ) throw Refusal(); row.lo = Q(lo); }
      if( row.hashi ) { if( !std::isfinite(hi) ) throw Refusal(); row.hi = Q(hi); }
      for( auto term = row.p.begin(); term != row.p.end(); )
         if( term->second == 0 ) term = row.p.erase(term); else ++term;
      return row;
}

Model capture(SCIP* scip, Budget& budget)
{
   Model model;
   model.n = SCIPgetNOrigVars(scip);
   if( model.n < 1 || model.n > 48 || SCIPgetNOrigConss(scip) > 32 || SCIPgetNActivePricers(scip) != 0
      || SCIPgetNActiveBenders(scip) != 0 )
      throw Refusal();
   /* The exclusion margins assume SCIP's default row checks. */
   SCIP_Bool checkrelmaxabs = TRUE;
   if( SCIPgetBoolParam(scip, "constraints/linear/checkrelmaxabs", &checkrelmaxabs) != SCIP_OKAY || checkrelmaxabs )
      throw Refusal();
   model.tolerance = 1;
   while( model.tolerance / 2 >= Q(SCIPfeastol(scip)) ) model.tolerance /= 2;
   SCIP_VAR** variables = SCIPgetOrigVars(scip);
   for( int i = 0; i < model.n; ++i )
   {
      if( SCIPvarGetHolelistOriginal(variables[i]) != nullptr ) throw Refusal();
      if( SCIPvarGetType(variables[i]) == SCIP_VARTYPE_CONTINUOUS
         && SCIPvarGetImplType(variables[i]) != SCIP_IMPLINTTYPE_NONE ) throw Refusal();
      model.vars.push_back(variables[i]); model.indices[variables[i]] = i;
      double lo = SCIPvarGetLbOriginal(variables[i]), hi = SCIPvarGetUbOriginal(variables[i]);
      Box box;
      box.haslo = !SCIPisInfinity(scip, -lo); box.hashi = !SCIPisInfinity(scip, hi);
      if( box.haslo ) { if( !std::isfinite(lo) || std::abs(lo) > 1e6 ) throw Refusal(); box.lo = Q(lo); }
      if( box.hashi ) { if( !std::isfinite(hi) || std::abs(hi) > 1e6 ) throw Refusal(); box.hi = Q(hi); }
      if( box.haslo && box.hashi )
      {
         if( lo > hi || std::abs(lo) > 1e6 || std::abs(hi) > 1e6 ) throw Refusal();
         box.finite = true; box.lo = Q(lo); box.hi = Q(hi);
      }
      model.boxes.push_back(box);
      model.integral.push_back(SCIPvarGetType(variables[i]) != SCIP_VARTYPE_CONTINUOUS);
      model.types.push_back(SCIPvarGetType(variables[i]));
      model.impliedTypes.push_back(SCIPvarGetImplType(variables[i]));
      double coefficient = SCIPvarGetObj(variables[i]);
      if( !std::isfinite(coefficient) ) throw Refusal();
      if( coefficient != 0 )
      {
         Key key(model.zero()); key[i] = 1;
         model.objective[key] = Q(coefficient) * (SCIPgetObjsense(scip) == SCIP_OBJSENSE_MINIMIZE ? 1 : -1);
      }
      model.linearCost.push_back(Q(coefficient) * (SCIPgetObjsense(scip) == SCIP_OBJSENSE_MINIMIZE ? 1 : -1));
   }
   bool nonlinear = false;
   model.originalBoxes = model.boxes;
   for( int r = 0; r < SCIPgetNOrigConss(scip); ++r )
   {
      SCIP_CONS* cons = SCIPgetOrigConss(scip)[r];
      nonlinear = nonlinear || std::string(SCIPconshdlrGetName(SCIPconsGetHdlr(cons))) == "nonlinear";
      model.rows.push_back(captureRow(scip, cons, model, budget));
   }
   if( !nonlinear ) throw Refusal();
   model.projectedIntegral = model.integral;
   model.decoded.assign(model.n, false);
   /* Compress isolated exact binary decodings, or an isolated integer alias,
    * to their integer image. The original equality and all original bounds
    * are still checked on the reconstructed witness before publication. */
   for( int r = 0; r < int(model.rows.size()); ++r )
   {
      const Row& row = model.rows[r];
      if( !row.haslo || !row.hashi || row.lo != row.hi ) continue;
      int target = -1; Q targetcoef = 0; bool valid = true;
      std::vector<std::pair<int, Q>> sources;
      Q constant = 0;
      for( const auto& term : row.p )
      {
         int index = -1, degree = 0;
         for( int i = 0; i < model.n; ++i ) if( term.first[i] ) { index = i; degree += std::abs(term.first[i]); }
         if( index < 0 ) { constant = term.second; continue; }
         if( degree != 1 || term.first[index] != 1 ) { valid = false; break; }
         if( !model.integral[index] )
         {
            if( target >= 0 ) { valid = false; break; }
            target = index; targetcoef = term.second;
         }
         else sources.emplace_back(index, term.second);
      }
      if( !valid || target < 0 || targetcoef == 0 || sources.empty() || sources.size() > 16
         || model.decoded[target] ) continue;
      Model::Decoder decoder;
      decoder.target = target; decoder.row = r;
      decoder.offset = budget.checked((row.lo - constant) / targetcoef);
      decoder.binary = sources.size() > 1;
      if( denominator(decoder.offset) != 1 ) continue;
      std::vector<std::pair<Q, int>> weights;
      for( const auto& source : sources )
      {
         int index = source.first;
         if( model.decoded[index] ) { valid = false; break; }
         for( const auto& term : model.objective ) if( term.first[index] ) valid = false;
         for( int s = 0; s < int(model.rows.size()); ++s ) if( s != r )
            for( const auto& term : model.rows[s].p ) if( term.first[index] ) valid = false;
         weights.emplace_back(budget.checked(-source.second / targetcoef), index);
      }
      if( !valid ) continue;
      std::sort(weights.begin(), weights.end());
      Box image; image.finite = true; image.haslo = true; image.hashi = true;
      if( weights.size() == 1 )
      {
         int index = weights[0].second; Q weight = weights[0].first;
         if( (weight != 1 && weight != -1) || !model.boxes[index].finite ) continue;
         Q a(std::ceil(model.boxes[index].lo.convert_to<double>()));
         Q b(std::floor(model.boxes[index].hi.convert_to<double>()));
         if( a > b ) throw Refusal();
         image.lo = decoder.offset + (weight > 0 ? a : -b);
         image.hi = decoder.offset + (weight > 0 ? b : -a);
      }
      else
      {
         Q expected = 1;
         for( const auto& weight : weights )
         {
            int index = weight.second;
            if( weight.first != expected || SCIPvarGetType(model.vars[index]) != SCIP_VARTYPE_BINARY
               || !model.boxes[index].finite || model.boxes[index].lo != 0 || model.boxes[index].hi != 1 )
               valid = false;
            expected *= 2;
         }
         if( !valid ) continue;
         image.lo = decoder.offset; image.hi = decoder.offset + expected - 1;
      }
      if( model.boxes[target].haslo ) image.lo = std::max(image.lo, model.boxes[target].lo);
      if( model.boxes[target].hashi ) image.hi = std::min(image.hi, model.boxes[target].hi);
      if( image.lo > image.hi ) throw Refusal();
      if( image.lo < -1000000 || image.hi > 1000000 ) continue;
      model.boxes[target] = image;
      model.projectedIntegral[target] = true;
      for( const auto& weight : weights )
      {
         decoder.weights.push_back(weight.first); decoder.variables.push_back(weight.second);
         model.projectedIntegral[weight.second] = false; model.decoded[weight.second] = true;
      }
      model.decoders.push_back(decoder);
   }
   /* SCIP counts a value within feastol of an integer as integral, and accepts a
    * continuous bound within feastol*max(1,|bound|). A decoded image moves with its
    * encoding: by its row's tolerance and the encoding's own shifts. */
   for( int i = 0; i < model.n; ++i )
   {
      const Box& box = model.originalBoxes[i];
      Q magnitude = std::max({Q(1), box.haslo ? Q(abs(box.lo)) : Q(0), box.hashi ? Q(abs(box.hi)) : Q(0)});
      model.shift.push_back(model.integral[i] ? model.tolerance : Q(2 * model.tolerance * magnitude));
   }
   for( const auto& decoder : model.decoders )
   {
      const Row& row = model.rows[decoder.row];
      Q targetcoef = 0, moved = 0;
      for( const auto& term : row.p )
      {
         if( term.first == model.zero() ) continue;
         if( term.first[decoder.target] ) targetcoef = abs(term.second);
         else moved = budget.checked(moved + abs(term.second) * model.tolerance);
      }
      model.shift[decoder.target] = up(budget.checked(
         (2 * model.tolerance * std::max(Q(1), Q(abs(row.lo))) + moved) / targetcoef));
   }
   /* The integers of each box. One just outside that SCIP could still accept refuses. */
   for( int i = 0; i < model.n; ++i ) if( model.projectedIntegral[i] && model.boxes[i].finite )
   {
      Box& box = model.boxes[i];
      Q lower = -floorRational(-box.lo), upper = floorRational(box.hi);
      Q reach = model.shift[i];
      if( sideTest(box.lo - (lower - 1), lower - 1, box.lo, reach, 0, model.tolerance, budget) != 2
         || sideTest((upper + 1) - box.hi, upper + 1, box.hi, reach, 0, model.tolerance, budget) != 2 )
         throw Refusal();
      box.lo = lower; box.hi = upper;
   }
   /* A free, isolated continuous objective carrier is the standard NL
    * epigraph. Its optimum endpoint is a polynomial in the finite core. */
   if( model.objective.size() == 1 )
   {
      const auto& objective = *model.objective.begin();
      int c = -1;
      for( int i = 0; i < model.n; ++i ) if( objective.first[i] ) c = i;
      if( c >= 0 && !model.integral[c] && !model.boxes[c].haslo && !model.boxes[c].hashi )
      {
         int found = -1; Q coefficient = 0; Poly residual;
         for( int r = 0; r < int(model.rows.size()); ++r )
         {
            for( const auto& term : model.rows[r].p ) if( term.first[c] )
            {
               Key unit(model.zero()); unit[c] = 1;
               if( term.first != unit || found != -1 ) throw Refusal();
               found = r; coefficient = term.second;
            }
         }
         if( found >= 0 && coefficient != 0 )
         {
            Row& row = model.rows[found];
            bool useLower = (objective.second > 0) == (coefficient > 0);
            if( (useLower && !row.haslo) || (!useLower && !row.hashi) ) throw Refusal();
            residual = row.p;
            Key unit(model.zero()); unit[c] = 1; residual.erase(unit);
            Poly endpoint{{model.zero(), useLower ? row.lo / coefficient : row.hi / coefficient}};
            add(endpoint, residual, -Q(1) / coefficient, budget);
            model.carrier = c; model.carrierrow = found; model.carrierpoly = endpoint;
            Q objectivecoef = objective.second;
            model.objective.clear(); add(model.objective, endpoint, objectivecoef, budget);
         }
      }
   }
   return model;
}

struct Answer
{
   bool feasible = false;
   Q value = 0;
   std::vector<Q> point;
   /** Every feasible candidate's objective value, and how far rounding in its completed columns can move it. */
   std::vector<std::pair<Q, Q>> scored;
   int leaves = 0;
   const char* method = "fibers";
};

void consider(const Model& model, std::vector<Q> point, std::vector<bool> known, Answer& answer, Budget& budget)
{
   ++answer.leaves;
   for( const auto& decoder : model.decoders )
   {
      if( !known[decoder.target] ) throw Refusal();
      Q residual = point[decoder.target] - decoder.offset;
      if( denominator(residual) != 1 ) throw Refusal();
      if( decoder.binary )
      {
         long long bits = residual.convert_to<long long>();
         if( bits < 0 || bits >= (1LL << decoder.variables.size()) ) return;
         for( size_t k = 0; k < decoder.variables.size(); ++k )
         {
            int i = decoder.variables[k]; point[i] = Q((bits >> k) & 1); known[i] = true;
         }
      }
      else
      {
         int i = decoder.variables[0]; point[i] = residual / decoder.weights[0]; known[i] = true;
      }
   }
   /* How far SCIP's value of each coordinate can be from this point: within its
    * tolerance, or within its radius for a completed column. The second vector
    * covers rounding alone, for the objective. */
   std::vector<Q> reach(model.shift), rounding(model.n, Q(0));
   const Q unit(std::ldexp(1.0, -52));
   for( int pass = 0; pass <= model.n; ++pass )
   {
      bool progress = false;
      for( const auto& row : model.rows ) if( row.haslo && row.hashi && row.lo == row.hi )
      {
         Poly p = specialize(row.p, point, known, budget);
         int variable = -1; Q coefficient = 0; bool affine = true;
         for( const auto& term : p )
         {
            int index = -1, degree = 0;
            for( int i = 0; i < model.n; ++i ) if( term.first[i] ) { index = i; degree += std::abs(term.first[i]); }
            if( index < 0 ) continue;
            if( degree != 1 || term.first[index] != 1 || (variable >= 0 && index != variable) ) { affine = false; break; }
            variable = index; coefficient = term.second;
         }
         /* A coefficient that vanishes here can hide an unknown coordinate, which SCIP
          * may still use to satisfy the row. Such a row waits until that coordinate is
          * known, or for the test of the complete point. */
         bool hidden = false;
         for( const auto& term : row.p ) for( int i = 0; i < model.n; ++i )
            if( term.first[i] && !known[i] && i != variable ) hidden = true;
         if( hidden ) continue;
         if( affine && variable >= 0 && coefficient != 0 )
         {
            /* A row this flat in the column does not determine it for SCIP. */
            if( abs(coefficient) <= 2 * model.tolerance * std::max(Q(1), Q(abs(row.lo))) ) throw Refusal();
            point[variable] = budget.checked((row.lo - p[model.zero()]) / coefficient);
            known[variable] = true; progress = true;
            /* SCIP's value y' satisfies the row within its tolerance at coordinates
             * within their reach, so |a'||y'-y| <= tolerance + moved, where moved keeps y
             * fixed and a' is the coefficient there, at least |a| - spread. */
            Poly slope;
            for( const auto& term : row.p ) if( term.first[variable] )
            {
               if( term.first[variable] != 1 ) throw Refusal();
               Key key(term.first); key[variable] = 0; slope[key] = term.second;
            }
            auto radius = [&](std::vector<Q>& radii, const Q& tolerance)
            {
               radii[variable] = 0;
               Q spread = reachOf(slope, point, radii, budget);
               if( abs(coefficient) <= spread ) throw Refusal();
               Q magnitude = std::max({Q(1), Q(abs(row.lo)), size(row.p, point, budget)});
               Q margin = budget.checked(2 * tolerance * magnitude + reachOf(row.p, point, radii, budget));
               radii[variable] = up(budget.checked(margin / (abs(coefficient) - spread)));
            };
            radius(reach, model.tolerance);
            radius(rounding, unit);
         }
         else if( variable < 0 && affine && p[model.zero()] != row.lo )
         {
            Q value = p[model.zero()];
            Q moved = reachOf(row.p, point, reach, budget);
            if( sideTest(abs(value - row.lo), value, row.lo, moved, size(row.p, point, budget), model.tolerance, budget) == 2 ) return;
            throw Refusal();
         }
      }
      if( !progress ) break;
   }
   if( model.carrier >= 0 )
   {
      for( int i = 0; i < model.n; ++i ) if( i != model.carrier && !known[i] ) throw Refusal();
      point[model.carrier] = evaluate(model.carrierpoly, point, budget); known[model.carrier] = true;
   }
   if( std::find(known.begin(), known.end(), false) != known.end() ) throw Refusal();
   if( !feasible(model, point, reach, budget) ) return;
   Q value = evaluate(model.objective, point, budget);
   answer.scored.emplace_back(value, reachOf(model.objective, point, rounding, budget));
   if( !answer.feasible || value < answer.value )
   {
      answer.feasible = true; answer.value = value; answer.point = point;
   }
}

Answer fibers(const Model& model, Budget& budget)
{
   std::vector<Box> boxes(model.boxes);
   std::vector<int> core;
   std::vector<Q> point(model.n, Q(0));
   std::vector<bool> known(model.n, false);
   std::vector<std::vector<Q>> domains(model.n);
   for( int i = 0; i < model.n; ++i )
   {
      if( boxes[i].finite && boxes[i].lo == boxes[i].hi )
      {
         point[i] = boxes[i].lo; known[i] = true;
         if( model.integral[i] && denominator(point[i]) != 1 ) throw Refusal();
      }
      else if( model.projectedIntegral[i] )
      {
         if( !boxes[i].finite ) throw Refusal();
         boxes[i].lo = Q(std::ceil(boxes[i].lo.convert_to<double>()));
         boxes[i].hi = Q(std::floor(boxes[i].hi.convert_to<double>()));
         if( boxes[i].hi - boxes[i].lo > 256 ) throw Refusal();
         for( Q value = boxes[i].lo; value <= boxes[i].hi; ++value ) domains[i].push_back(value);
         core.push_back(i);
      }
   }
   if( core.empty() || core.size() > 6 ) throw Refusal();
   /* Per-value interval exclusion contracts a finite core without removing
    * any feasible assignment. A bounded number of sweeps suffices; reaching
    * a fixpoint is not required for validity. */
   for( int pass = 0; pass < 2; ++pass ) for( int i : core )
   {
      std::vector<Q> retained;
      for( const Q& value : domains[i] )
      {
         boxes[i].lo = value; boxes[i].hi = value;
         bool possible = true;
         for( int r = 0; r < int(model.rows.size()); ++r ) if( r != model.carrierrow && !model.isDecoderRow(r) )
            if( !rowPossible(model, model.rows[r], boxes, budget) ) { possible = false; break; }
         if( possible ) retained.push_back(value);
      }
      if( retained.empty() ) return Answer();
      domains[i] = retained;
      boxes[i].lo = retained.front(); boxes[i].hi = retained.back();
   }
   size_t count = 1;
   for( int i : core )
   {
      if( boxes[i].lo > boxes[i].hi ) return Answer();
      size_t width = domains[i].size();
      if( width > 65536 / count ) throw Refusal();
      count *= width;
   }
   Answer answer;
   auto search = [&](auto&& self, size_t depth) -> void
   {
      budget.step();
      for( int r = 0; r < int(model.rows.size()); ++r ) if( r != model.carrierrow && !model.isDecoderRow(r) )
         if( !rowPossible(model, model.rows[r], boxes, budget) ) return;
      if( depth == core.size() ) { consider(model, point, known, answer, budget); return; }
      int i = core[depth]; Box saved(boxes[i]); known[i] = true;
      for( const Q& value : domains[i] )
      {
         point[i] = value; boxes[i].lo = value; boxes[i].hi = value;
         self(self, depth + 1);
      }
      boxes[i] = saved; known[i] = false;
   };
   search(search, 0);
   return answer;
}

Answer productImage(const Model& model, Budget& budget)
{
   if( int(model.rows.size()) != int(model.decoders.size()) + (model.carrier >= 0 ? 1 : 0) ) throw Refusal();
   std::vector<Q> point(model.n, Q(0));
   std::vector<bool> known(model.n, false);
   std::vector<int> core;
   for( int i = 0; i < model.n; ++i )
   {
      if( i == model.carrier ) continue;
      if( model.decoded[i] ) continue;
      if( !model.boxes[i].finite ) throw Refusal();
      if( model.boxes[i].lo == model.boxes[i].hi ) { known[i] = true; point[i] = model.boxes[i].lo; }
      else
      {
         if( !model.projectedIntegral[i] ) throw Refusal();
         core.push_back(i);
      }
   }
   if( core.size() < 2 ) throw Refusal();
   Poly p = specialize(model.objective, point, known, budget);
   Key base(model.zero());
   for( const auto& term : p ) if( term.first != model.zero() )
   {
      int divisor = 0;
      for( int exponent : term.first ) divisor = gcd(divisor, std::abs(exponent));
      if( !divisor ) continue;
      base = term.first; for( int& exponent : base ) exponent /= divisor; break;
   }
   if( base == model.zero() ) throw Refusal();
   Q coefficients[3] = {0, 0, 0};
   for( const auto& term : p )
   {
      int degree = 0;
      for( int k = 0; k <= 2; ++k )
      {
         Key key(base); for( int& exponent : key ) exponent *= k;
         if( term.first == key ) { degree = k; goto matched; }
      }
      throw Refusal();
matched:
      coefficients[degree] += term.second;
   }
   std::vector<int> active;
   for( int i : core )
   {
      point[i] = Q(std::ceil(model.boxes[i].lo.convert_to<double>())); known[i] = true;
      if( point[i] > model.boxes[i].hi ) return Answer();
      if( base[i] ) active.push_back(i);
   }
   using Table = std::map<Q, std::vector<Q>>;
   Table tables[2];
   for( int h = 0; h < 2; ++h )
   {
      size_t begin = h == 0 ? 0 : active.size() / 2;
      size_t end = h == 0 ? active.size() / 2 : active.size();
      size_t count = 1;
      for( size_t k = begin; k < end; ++k )
      {
         int i = active[k];
         size_t width = size_t(std::floor(model.boxes[i].hi.convert_to<double>())
            - std::ceil(model.boxes[i].lo.convert_to<double>()) + 1);
         if( width > 65536 / count ) throw Refusal();
         count *= width;
      }
      auto fill = [&](auto&& self, size_t k, Q image) -> void
      {
         budget.step();
         if( k == end ) { tables[h].emplace(image, point); return; }
         int i = active[k];
         Q upper(std::floor(model.boxes[i].hi.convert_to<double>()));
         for( Q value(std::ceil(model.boxes[i].lo.convert_to<double>())); value <= upper; ++value )
         {
            point[i] = value;
            self(self, k + 1, budget.checked(image * power(value, base[i], budget)));
         }
      };
      fill(fill, begin, Q(1));
   }
   bool found = false;
   Q bestvalue = 0;
   std::vector<Q> bestpoint;
   for( const auto& right : tables[1] )
   {
      std::vector<Table::const_iterator> candidates;
      candidates.push_back(tables[0].begin()); candidates.push_back(std::prev(tables[0].end()));
      if( coefficients[2] > 0 && right.first != 0 )
      {
         Q target = budget.checked(-coefficients[1] / (2 * coefficients[2] * right.first));
         auto position = tables[0].lower_bound(target);
         if( position != tables[0].end() ) candidates.push_back(position);
         if( position != tables[0].begin() ) candidates.push_back(std::prev(position));
      }
      for( auto left : candidates )
      {
         Q image = budget.checked(left->first * right.first);
         Q value = budget.checked((coefficients[2] * image + coefficients[1]) * image + coefficients[0]);
         if( !found || value < bestvalue )
         {
            found = true; bestvalue = value; bestpoint = left->second;
            for( size_t k = active.size() / 2; k < active.size(); ++k ) bestpoint[active[k]] = right.second[active[k]];
         }
      }
   }
   if( !found ) throw Refusal();
   Answer answer; answer.method = "product-image";
   consider(model, bestpoint, known, answer, budget);
   if( !answer.feasible || answer.value != bestvalue ) throw Refusal();
   return answer;
}

Answer quadraticFiber(const Model& model, Budget& budget)
{
   if( int(model.rows.size()) != int(model.decoders.size()) + (model.carrier >= 0 ? 1 : 0) ) throw Refusal();
   std::vector<Q> point(model.n, Q(0));
   std::vector<bool> known(model.n, false);
   std::vector<int> core;
   for( int i = 0; i < model.n; ++i )
   {
      if( i == model.carrier || model.decoded[i] ) continue;
      if( !model.boxes[i].finite ) throw Refusal();
      if( model.boxes[i].lo == model.boxes[i].hi ) { known[i] = true; point[i] = model.boxes[i].lo; }
      else
      {
         if( !model.projectedIntegral[i] ) throw Refusal();
         core.push_back(i);
      }
   }
   if( core.empty() ) throw Refusal();
   int fiber = -1;
   double fiberwidth = 0;
   for( int i : core )
   {
      bool quadratic = true;
      for( const auto& term : model.objective ) if( term.first[i] < 0 || term.first[i] > 2 ) quadratic = false;
      /* Eliminating the widest eligible coordinate minimizes the number of
       * outer assignments. Keep source order on ties. Domain endpoints are
       * bounded by capture, so these integer widths are exactly represented. */
      double width = std::floor(model.boxes[i].hi.convert_to<double>())
         - std::ceil(model.boxes[i].lo.convert_to<double>()) + 1;
      if( quadratic && width > fiberwidth ) { fiber = i; fiberwidth = width; }
   }
   if( fiber < 0 ) throw Refusal();
   core.erase(std::find(core.begin(), core.end(), fiber));
   size_t count = 1;
   for( int i : core )
   {
      double width = std::floor(model.boxes[i].hi.convert_to<double>()) - std::ceil(model.boxes[i].lo.convert_to<double>()) + 1;
      if( width < 1 || width > 4096.0 / count ) throw Refusal();
      count *= size_t(width);
   }
   Q lower(std::ceil(model.boxes[fiber].lo.convert_to<double>()));
   Q upper(std::floor(model.boxes[fiber].hi.convert_to<double>()));
   if( lower > upper ) throw Refusal();
   bool found = false; Q bestvalue = 0; std::vector<Q> bestpoint;
   auto search = [&](auto&& self, size_t depth) -> void
   {
      if( depth < core.size() )
      {
         int i = core[depth]; known[i] = true;
         Q hi(std::floor(model.boxes[i].hi.convert_to<double>()));
         for( Q value(std::ceil(model.boxes[i].lo.convert_to<double>())); value <= hi; ++value )
         {
            point[i] = value; self(self, depth + 1);
         }
         known[i] = false;
         return;
      }
      Poly polynomial = specialize(model.objective, point, known, budget);
      Q coefficients[3] = {0, 0, 0};
      for( const auto& term : polynomial )
      {
         for( int i = 0; i < model.n; ++i ) if( i != fiber && term.first[i] ) throw Refusal();
         if( term.first[fiber] < 0 || term.first[fiber] > 2 ) throw Refusal();
         coefficients[term.first[fiber]] += term.second;
      }
      std::vector<Q> candidates{lower, upper};
      if( coefficients[2] > 0 )
      {
         Q vertex = std::max(lower, std::min(upper, Q(-coefficients[1] / (2 * coefficients[2]))));
         Q floor = floorRational(vertex);
         candidates.push_back(floor); candidates.push_back(std::min(upper, Q(floor + 1)));
      }
      for( const Q& x : candidates )
      {
         Q value = budget.checked((coefficients[2] * x + coefficients[1]) * x + coefficients[0]);
         if( !found || value < bestvalue )
         {
            found = true; bestvalue = value; bestpoint = point; bestpoint[fiber] = x;
         }
      }
   };
   search(search, 0);
   if( !found ) throw Refusal();
   for( int i : core ) known[i] = true;
   known[fiber] = true;
   Answer answer; answer.method = "quadratic-fiber";
   consider(model, bestpoint, known, answer, budget);
   if( !answer.feasible || answer.value != bestvalue ) throw Refusal();
   return answer;
}

void checkLive(SCIP* scip, const Model& model, const Answer& answer, Budget& budget)
{
   if( SCIPgetNCliques(scip) != 0 ) throw Refusal();
   /* A no-constraint handler may impose feasibility outside SCIPgetConss.
    * Only the known default handlers are supported, in their ordinary modes. */
   for( int i = 0; i < SCIPgetNConshdlrs(scip); ++i )
   {
      budget.step();
      SCIP_CONSHDLR* handler = SCIPgetConshdlrs(scip)[i];
      if( SCIPconshdlrNeedsCons(handler) ) continue;
      std::string name(SCIPconshdlrGetName(handler));
      if( name != "integral" && name != "fixedvar" && name != "components" && name != "countsols"
         && name != "benders" && name != "benderslp" && name != "exactsol" ) throw Refusal();
      if( name == "countsols" )
      {
         SCIP_Bool counting = FALSE;
         if( SCIPgetBoolParam(scip, "constraints/countsols/active", &counting) != SCIP_OKAY || counting ) throw Refusal();
      }
   }
   Model live(model);
   std::set<SCIP_VAR*> mapped;
   bool haveScale = false; Q scale = 0;
   for( int i = 0; i < model.n; ++i )
   {
      SCIP_VAR* var = nullptr;
      if( SCIPgetTransformedVar(scip, model.vars[i], &var) != SCIP_OKAY || var == nullptr ) throw Refusal();
      SCIP_VARSTATUS status = SCIPvarGetStatus(var);
      if( status != SCIP_VARSTATUS_LOOSE && status != SCIP_VARSTATUS_COLUMN && status != SCIP_VARSTATUS_FIXED ) throw Refusal();
      if( SCIPvarGetType(var) != model.types[i] ) throw Refusal();
      if( SCIPvarGetImplType(var) != model.impliedTypes[i] ) throw Refusal();
      if( answer.feasible && SCIPvarIsIntegral(var) && denominator(answer.point[i]) != 1 ) throw Refusal();
      if( SCIPvarGetHolelistGlobal(var) != nullptr || SCIPvarGetHolelistLocal(var) != nullptr
         || SCIPvarGetNVlbs(var) != 0 || SCIPvarGetNVubs(var) != 0 ) throw Refusal();
      if( SCIPvarIsActive(var) && (SCIPvarGetNImpls(var, FALSE) != 0 || SCIPvarGetNImpls(var, TRUE) != 0) ) throw Refusal();
      if( !mapped.insert(var).second ) throw Refusal();
      live.indices[var] = i;
      double lo = SCIPvarGetLbGlobal(var), hi = SCIPvarGetUbGlobal(var);
      const Box& source = model.originalBoxes[i];
      if( source.haslo && (SCIPisInfinity(scip, -lo) || Q(lo) < source.lo) ) throw Refusal();
      if( source.hashi && (SCIPisInfinity(scip, hi) || Q(hi) > source.hi) ) throw Refusal();
      if( model.integral[i] && SCIPvarGetType(var) == SCIP_VARTYPE_CONTINUOUS ) throw Refusal();
      if( answer.feasible && ((!SCIPisInfinity(scip, -lo) && answer.point[i] < Q(lo))
         || (!SCIPisInfinity(scip, hi) && answer.point[i] > Q(hi))) ) throw Refusal();
      if( status != SCIP_VARSTATUS_FIXED )
      {
         Q objective(SCIPvarGetObj(var));
         if( model.linearCost[i] == 0 ) { if( objective != 0 ) throw Refusal(); }
         else
         {
            Q ratio = objective / model.linearCost[i];
            if( ratio <= 0 || (haveScale && ratio != scale) ) throw Refusal();
            scale = ratio; haveScale = true;
         }
      }
   }
   for( int i = 0; i < SCIPgetNVars(scip); ++i ) if( !mapped.count(SCIPgetVars(scip)[i]) ) throw Refusal();
   for( int i = 0; i < SCIPgetNFixedVars(scip); ++i )
   {
      budget.step();
      if( !mapped.count(SCIPgetFixedVars(scip)[i]) ) throw Refusal();
   }
   std::map<SCIP_CONS*, Row> rows;
   for( int r = 0; r < SCIPgetNConss(scip); ++r )
   {
      SCIP_CONS* cons = SCIPgetConss(scip)[r];
      Row row = captureRow(scip, cons, live, budget);
      if( answer.feasible )
      {
         Q value = evaluate(row.p, answer.point, budget);
         if( (row.haslo && value < row.lo) || (row.hashi && value > row.hi) ) throw Refusal();
      }
      rows.emplace(cons, row);
   }
   for( const auto& source : model.rows )
   {
      SCIP_CONS* transformed = nullptr;
      if( SCIPgetTransformedCons(scip, source.source, &transformed) != SCIP_OKAY ) throw Refusal();
      auto found = rows.find(transformed);
      if( found == rows.end() ) throw Refusal();
      if( !SCIPconsIsActive(transformed) || !SCIPconsIsEnabled(transformed) || SCIPconsIsDeleted(transformed)
         || !SCIPconsIsEnforced(transformed) || !SCIPconsIsChecked(transformed) ) throw Refusal();
      const Row& row = found->second;
      if( source.haslo != row.haslo || source.hashi != row.hashi || source.lo != row.lo
         || source.hi != row.hi || source.p != row.p ) throw Refusal();
   }
}

/** Completion uses the exact-optimum exception, not preservation of every
 * tolerance-feasible point. Check objective units exactly, including transport;
 * an ulp allowance could exceed the absolute objective epsilon. */
void checkObjectivePublication(SCIP* scip, const Model& model, const Answer& answer,
   const std::vector<double>& values, SCIP_SOL* solution)
{
   const int sign = SCIPgetObjsense(scip) == SCIP_OBJSENSE_MINIMIZE ? 1 : -1;
   const Q epsilon = std::min(Q(SCIPepsilon(scip)), Q(1e-9));
   const Q offset = sign * Q(SCIPgetOrigObjoffset(scip));
   const Q minimum = answer.value + offset;
   for( int s = 0; s < SCIPgetNSols(scip); ++s )
   {
      SCIP_SOL* incumbent = SCIPgetSols(scip)[s];
      /* Check both SCIP's reported objective and its exact original dot product. */
      Q exact = offset;
      for( int i = 0; i < model.n; ++i )
         exact += model.linearCost[i] * Q(SCIPgetSolVal(scip, incumbent, model.vars[i]));
      if( exact < minimum - epsilon
         || sign * Q(SCIPgetSolOrigObj(scip, incumbent)) < minimum - epsilon ) throw Refusal();
   }
   Q rounded = offset;
   for( int i = 0; i < model.n; ++i ) rounded += model.linearCost[i] * Q(values[i]);
   const Q scale(SCIPgetTransObjscale(scip));
   if( scale <= 0 ) throw Refusal();
   const Q transoffset(SCIPgetTransObjoffset(scip));
   const Q internal = answer.value / scale - transoffset;
   double lower = internal.convert_to<double>();
   if( !std::isfinite(lower) || SCIPisInfinity(scip, std::abs(lower)) ) throw Refusal();
   if( Q(lower) > internal ) lower = std::nextafter(lower, -HUGE_VAL);
   const Q transported = scale * (Q(lower) + transoffset) + offset;
   const Q reported = sign * Q(SCIPgetSolOrigObj(scip, solution));
   if( abs(rounded - minimum) > epsilon || abs(reported - minimum) > epsilon
      || rounded - transported > epsilon || reported - transported > epsilon
      || !SCIPisGE(scip, lower, SCIPgetSolTransObj(scip, solution)) ) throw Refusal();
}

/** Canonical exact rows do not establish numerical evaluability of their raw source trees.
 * Store the checked witness only after all refusal checks, before any integer fixing. */
SCIP_RETCODE checkNumericalWitness(
   SCIP* scip,
   const Model& model,
   const Answer& answer,
   Budget& budget,
   const std::vector<SCIP_VAR*>& variables,
   const std::vector<double>& values,
   SCIP_Bool* feasible)
{
   SCIP_SOL* solution = nullptr;
   *feasible = FALSE;
   SCIP_CALL( SCIPcreateSol(scip, &solution, nullptr) );
   SCIP_RETCODE code = SCIP_OKAY;
   for( size_t i = 0; i < variables.size() && code == SCIP_OKAY; ++i )
      code = SCIPsetSolVal(scip, solution, variables[i], values[i]);
   if( code == SCIP_OKAY )
      code = SCIPcheckSolOrig(scip, solution, feasible, FALSE, TRUE);
   if( code == SCIP_OKAY && *feasible )
      code = SCIPcheckSol(scip, solution, FALSE, TRUE, TRUE, TRUE, TRUE, feasible);
   if( code == SCIP_OKAY && *feasible )
   {
      try
      {
         /* Native checks may call handlers: recheck authority before publication. */
         checkLive(scip, model, answer, budget);
         checkObjectivePublication(scip, model, answer, values, solution);
         if( SCIPisStopped(scip) || !SCIPallowStrongDualReds(scip) ) throw Refusal();
         SCIP_Bool stored = FALSE;
         code = SCIPtrySol(scip, solution, FALSE, TRUE, TRUE, TRUE, TRUE, &stored);
         /* A duplicate witness may already be in the pool. */
         if( code == SCIP_OKAY && !stored )
         {
            *feasible = FALSE;
            for( int s = 0; s < SCIPgetNSols(scip); ++s )
            {
               bool same = true;
               for( int i = 0; i < model.n; ++i )
                  same = same && SCIPgetSolVal(scip, SCIPgetSols(scip)[s], variables[i]) == values[i];
               if( same ) *feasible = TRUE;
            }
         }
         if( code == SCIP_OKAY && *feasible )
         {
            /* A post-store refusal intentionally keeps the genuinely feasible witness in the pool. */
            /* Storing a solution can trigger events that change the live model
             * or add another incumbent. Recheck immediately before fixing. */
            checkLive(scip, model, answer, budget);
            checkObjectivePublication(scip, model, answer, values, solution);
            if( SCIPisStopped(scip) || !SCIPallowStrongDualReds(scip) ) throw Refusal();
            /* The exception publishes only together with the stored witness as the best solution:
             * another stored point within the objective band must not be best. Storing during
             * presolve retransforms the copy, which recomputes its objective; check the stored one. */
            SCIP_SOL* best = scip_optimum::bestWithValues(scip, solution);
            const Q internal = answer.value / Q(SCIPgetTransObjscale(scip)) - Q(SCIPgetTransObjoffset(scip));
            if( !scip_optimum::publicationAllowed(scip, internal, best, best != nullptr) ) throw Refusal();
         }
      }
      catch( const Refusal& ) { *feasible = FALSE; }
   }
   SCIP_RETCODE freecode = SCIPfreeSol(scip, &solution);
   return code == SCIP_OKAY ? freecode : code;
}

SCIP_DECL_PRESOLCOPY(copyFinitefibers)
{
   SCIP_CALL( SCIPincludePresolFinitefibers(scip) );
   return SCIP_OKAY;
}

SCIP_DECL_PRESOLEXEC(execFinitefibers)
{
   *result = SCIP_DIDNOTRUN;
   SCIP_Bool enabled = FALSE;
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/finitefibers/enabled", &enabled) );
   if( !enabled ) return SCIP_OKAY;
   if( nrounds != 0 || !SCIPallowStrongDualReds(scip) || SCIPgetSubscipDepth(scip) > 0 || SCIPisExact(scip) ) return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   try
   {
      Budget budget(scip);
      Model model = capture(scip, budget);
      Answer answer;
      try { answer = productImage(model, budget); }
      catch( const Refusal& )
      {
         try { answer = quadraticFiber(model, budget); }
         catch( const Refusal& ) { answer = fibers(model, budget); }
      }
      checkLive(scip, model, answer, budget);
      if( SCIPisStopped(scip) ) throw Refusal();
      if( answer.feasible )
      {
         /* An exact tie has no lead to lose, so its largest reach goes to the gap test. */
         Q reach = 0;
         for( const auto& candidate : answer.scored )
            if( candidate.first == answer.value ) reach = std::max(reach, candidate.second);
         /* Only the absolute gap: the relative one would need the objective as SCIP reports it. */
         SCIP_Real absgap;
         SCIP_CALL( SCIPgetRealParam(scip, "limits/absgap", &absgap) );
         if( reach > std::max(Q(absgap), Q(SCIPepsilon(scip))) ) throw Refusal();
         for( const auto& candidate : answer.scored )
            if( candidate.first != answer.value && candidate.second + reach > candidate.first - answer.value ) throw Refusal();
      }
      /* Exact polynomial exclusions do not certify infeasibility under native evaluation. */
      if( !answer.feasible ) throw Refusal();
      /* Fix only the exact integer core. Nonrepresentable rational fibers are
       * deliberately left to the owning constraint handlers. Every retained
       * core has an exact feasible lift attaining the proved global optimum.
       * This is a completion within absolute objective epsilon, not a claim
       * that the fixing preserves all points accepted within feasibility tolerances. */
      std::vector<SCIP_VAR*> transformed(model.n, nullptr);
      std::vector<double> values(model.n);
      for( int i = 0; i < model.n; ++i )
      {
         values[i] = answer.point[i].convert_to<double>();
         if( !std::isfinite(values[i]) || SCIPisInfinity(scip, std::abs(values[i]))
            || (model.integral[i] && Q(values[i]) != answer.point[i]) ) throw Refusal();
         SCIP_CALL( SCIPgetTransformedVar(scip, model.vars[i], &transformed[i]) );
         if( transformed[i] == nullptr ) throw Refusal();
      }
      SCIP_Bool numerical = FALSE;
      SCIP_CALL( checkNumericalWitness(scip, model, answer, budget, transformed, values, &numerical) );
      if( !numerical ) throw Refusal();
      int fixed = 0;
      for( int i = 0; i < model.n; ++i ) if( model.integral[i] )
      {
         SCIP_Bool infeasible, didfix;
         SCIP_CALL( SCIPfixVar(scip, transformed[i], answer.point[i].convert_to<double>(), &infeasible, &didfix) );
         if( infeasible ) { *result = SCIP_CUTOFF; return SCIP_OKAY; }
         if( didfix ) { ++fixed; ++*nfixedvars; }
      }
      /* End the solve on the stored witness: no solution better than the cutoff exists. A continuing
       * search on the remaining coordinates could accept another point beyond the objective band. */
      SCIPinfoMessage(scip, NULL, "finitefibers: %s complete, %d representatives, %d integer fixings\n",
         answer.method, answer.leaves, fixed);
      *result = SCIP_CUTOFF;
   }
   catch( const Refusal& ) {}
   return SCIP_OKAY;
}
}

extern "C" SCIP_RETCODE SCIPincludePresolFinitefibers(SCIP* scip)
{
   SCIP_PRESOL* presol = nullptr;
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, "finitefibers", "complete exact finite-image/fiber optimization",
      9000000, 1, SCIP_PRESOLTIMING_FAST, execFinitefibers, nullptr) );
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, copyFinitefibers) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/finitefibers/enabled", "enable complete exact finite-image/fiber proofs",
      nullptr, TRUE, TRUE, nullptr, nullptr) );
   return SCIP_OKAY;
}
