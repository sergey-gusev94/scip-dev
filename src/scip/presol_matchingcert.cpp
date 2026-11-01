/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
/**@file presol_matchingcert.cpp
 * @brief Optional exact sparse matching-polynomial bound with checked attainment.
 *
 * A full literal count bounds determinant magnitude or the number of supported
 * matchings. Resource matching proposes an attainer, never a proof of absence.
 * Only a redundant objective-carrier bound and a checked solution are installed.
 */
#include "scip/presol_matchingcert.h"
#include "scip/scipdefplugins.h"
#include "scip/scip_exact.h"
#ifdef SCIP_WITH_MATCHINGCERT
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <map>
#include <new>
#include <set>
#include <string>
#include <tuple>
#include <vector>

namespace
{
using Q = boost::multiprecision::cpp_rational;
using Mask = uint64_t;
using Poly = std::map<Mask, Q>;
constexpr Mask CARRIER = Mask(1) << 40;
constexpr Mask BINARY = CARRIER - 1;
struct Decline {};
struct Work
{
   SCIP* scip;
   int operations = 0;
   int nodes = 0;
   bool stopped = false;
   explicit Work(SCIP* s) : scip(s) {}
   void step()
   {
      if( stopped || ++operations > 2000000 ) throw Decline();
      if( operations % 1024 == 0 && SCIPisStopped(scip) ) { stopped = true; throw Decline(); }
   }
   Q check(Q x)
   {
      step(); auto n = numerator(x); if( n < 0 ) n = -n;
      if( (n != 0 && boost::multiprecision::msb(n) >= 1024)
         || boost::multiprecision::msb(denominator(x)) >= 1024 ) throw Decline();
      return x;
   }
};
int bits(Mask x)
{
   int count = 0;
   while( x ) { x &= x - 1; ++count; }
   return count;
}
int singletonIndex(Mask x)
{
   int index = 0;
   while( x > 1 ) { x >>= 1; ++index; }
   return index;
}
Q floorq(const Q& x)
{
   auto n = numerator(x); auto d = denominator(x); auto q = boost::multiprecision::cpp_int(n / d);
   if( n < 0 && n % d != 0 ) --q;
   return Q(q);
}
Q ceilq(const Q& x) { return -floorq(-x); }
void add(Poly& p, Mask key, const Q& coefficient, Work& w)
{
   Q c = w.check(p[key] + coefficient);
   if( c == 0 ) p.erase(key); else p[key] = c;
   if( p.size() > 4096 ) throw Decline();
}
void sum(Poly& p, const Poly& q, const Q& a, Work& w)
{
   for( const auto& t : q ) add(p, t.first, w.check(a * t.second), w);
}
Poly product(const Poly& a, const Poly& b, Work& w)
{
   Poly p;
   for( const auto& x : a ) for( const auto& y : b )
   {
      Mask k = ((x.first | y.first) & BINARY) + ((x.first / CARRIER + y.first / CARRIER) * CARRIER);
      if( k / CARRIER > 6 || bits(k & BINARY) + int(k / CARRIER) > 6 ) throw Decline();
      add(p, k, w.check(x.second * y.second), w);
   }
   return p;
}
struct Row
{
   SCIP_CONS* owner;
   Poly polynomial;
   bool lower = false, upper = false;
   Q lhs = 0, rhs = 0;
};
struct Model
{
   int r = 0, n = 0;
   SCIP_VAR* carrier = nullptr;
   int direction = 1;
   std::vector<SCIP_VAR*> binary;
   std::map<SCIP_VAR*, int> index;
   std::vector<bool> complement;
   std::vector<Row> rows;
   Poly objective;
   int objectiveRow = -1;
   int countRow = -1;
   int lowCount = 0, cap = 0;
   Q bound = 0;
   std::vector<std::vector<int>> grid;
   std::vector<Mask> supports;
   std::vector<int> parities;
   std::vector<Q> weights;
   bool determinant = false;
   Q determinantScale = 0;
};
Poly literal(int index, const Model& m, Work& w)
{
   if( index == m.n ) return {{CARRIER, Q(1)}};
   if( !m.complement[index] ) return {{Mask(1) << index, Q(1)}};
   Poly p{{0, Q(1)}}; add(p, Mask(1) << index, Q(-1), w); return p;
}
struct ParseCache
{
   std::map<SCIP_EXPR*, Poly> polynomials;
   std::map<SCIP_EXPR*, int> expandedNodes;
   size_t terms = 0;
};
Poly parse(SCIP* scip, SCIP_EXPR* e, const Model& m, Work& w, ParseCache& cache, int depth = 0);
Poly parseUncached(SCIP* scip, SCIP_EXPR* e, const Model& m, Work& w, ParseCache& cache, int depth)
{
   w.step();
   if( depth > 64 || ++w.nodes > 100000 ) throw Decline();
   if( SCIPisExprValue(scip, e) )
   {
      double x = SCIPgetValueExprValue(e); if( !std::isfinite(x) ) throw Decline();
      Poly p; add(p, 0, w.check(Q(x)), w); return p;
   }
   if( SCIPisExprVar(scip, e) )
   {
      auto it = m.index.find(SCIPgetVarExprVar(e)); if( it == m.index.end() ) throw Decline();
      return literal(it->second, m, w);
   }
   int n = SCIPexprGetNChildren(e); if( n > 4096 ) throw Decline();
   /* Domain validation is eager, even below zero multipliers and powers. */
   std::vector<Poly> children;
   for( int i = 0; i < n; ++i ) children.push_back(parse(scip, SCIPexprGetChildren(e)[i], m, w, cache, depth + 1));
   if( SCIPisExprSum(scip, e) )
   {
      double c = SCIPgetConstantExprSum(e); if( !std::isfinite(c) ) throw Decline();
      Poly p; add(p, 0, w.check(Q(c)), w);
      for( int i = 0; i < n; ++i )
      {
         double a = SCIPgetCoefsExprSum(e)[i]; if( !std::isfinite(a) ) throw Decline();
         sum(p, children[i], w.check(Q(a)), w);
      }
      return p;
   }
   if( SCIPisExprProduct(scip, e) )
   {
      double c = SCIPgetCoefExprProduct(e); if( !std::isfinite(c) ) throw Decline();
      Poly p; add(p, 0, w.check(Q(c)), w);
      for( const auto& child : children ) p = product(p, child, w);
      return p;
   }
   if( SCIPisExprPower(scip, e) && n == 1 )
   {
      double k = SCIPgetExponentExprPow(e);
      if( !std::isfinite(k) || k != std::floor(k) || k < 0 || k > 6 ) throw Decline();
      Poly p{{0, Q(1)}};
      for( int j = 0; j < int(k); ++j ) p = product(p, children[0], w);
      return p;
   }
   throw Decline();
}
/* The cache belongs to one row capture, hence one exact variable/literal
 * interpretation. Shared expression DAGs are computed once. Both retained
 * terms and copies are bounded; no partial result survives a refusal. */
Poly parse(SCIP* scip, SCIP_EXPR* e, const Model& m, Work& w, ParseCache& cache, int depth)
{
   w.step();
   if( depth > 64 ) throw Decline();
   auto found = cache.polynomials.find(e);
   if( found != cache.polynomials.end() )
   {
      for( const auto& term : found->second ) { (void)term; w.step(); }
      return found->second;
   }
   Poly p = parseUncached(scip, e, m, w, cache, depth);
   int expanded = 1;
   for( int i = 0; i < SCIPexprGetNChildren(e); ++i )
   {
      w.step(); auto child = cache.expandedNodes.find(SCIPexprGetChildren(e)[i]);
      if( child == cache.expandedNodes.end() || child->second > 100000 - expanded ) throw Decline();
      expanded += child->second;
   }
   if( cache.terms + p.size() > 32768 ) throw Decline();
   for( const auto& term : p ) { (void)term; w.step(); }
   cache.terms += p.size(); cache.polynomials.emplace(e, p); cache.expandedNodes[e] = expanded;
   return p;
}
Row row(SCIP* scip, SCIP_CONS* cons, const Model& m, Work& w, bool live)
{
   w.step();
   if( SCIPconsIsLocal(cons) || SCIPconsIsModifiable(cons) || SCIPconsIsDeleted(cons)
      || !SCIPconsIsEnforced(cons) || !SCIPconsIsChecked(cons)
      || (live && (!SCIPconsIsActive(cons) || !SCIPconsIsEnabled(cons))) ) throw Decline();
   Row result; result.owner = cons;
   std::string handler(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)));
   double lo, hi;
   if( handler == "linear" )
   {
      int n = SCIPgetNVarsLinear(scip, cons); if( n > 4096 ) throw Decline();
      for( int i = 0; i < n; ++i )
      {
         auto it = m.index.find(SCIPgetVarsLinear(scip, cons)[i]); if( it == m.index.end() ) throw Decline();
         double a = SCIPgetValsLinear(scip, cons)[i]; if( !std::isfinite(a) ) throw Decline();
         sum(result.polynomial, literal(it->second, m, w), w.check(Q(a)), w);
      }
      lo = SCIPgetLhsLinear(scip, cons); hi = SCIPgetRhsLinear(scip, cons);
   }
   else if( handler == "nonlinear" )
   {
      ParseCache cache;
      result.polynomial = parse(scip, SCIPgetExprNonlinear(cons), m, w, cache);
      lo = SCIPgetLhsNonlinear(cons); hi = SCIPgetRhsNonlinear(cons);
   }
   else throw Decline();
   result.lower = !SCIPisInfinity(scip, -lo); result.upper = !SCIPisInfinity(scip, hi);
   if( result.lower ) { if( !std::isfinite(lo) ) throw Decline(); result.lhs = w.check(Q(lo)); }
   if( result.upper ) { if( !std::isfinite(hi) ) throw Decline(); result.rhs = w.check(Q(hi)); }
   return result;
}
Q value(const Poly& p, Mask point, const Q& carrier, Work& w)
{
   Q result = 0;
   for( const auto& t : p )
   {
      w.step(); if( (point & (t.first & BINARY)) != (t.first & BINARY) ) continue;
      Q c = t.second;
      for( Mask k = t.first / CARRIER; k; --k ) c = w.check(c * carrier);
      result = w.check(result + c);
   }
   return result;
}
bool satisfies(const Row& r, Mask point, const Q& carrier, Work& w)
{
   Q z = value(r.polynomial, point, carrier, w);
   return (!r.lower || z >= r.lhs) && (!r.upper || z <= r.rhs);
}
void basic(SCIP* scip, Model& m, Work& w)
{
   int nvars = SCIPgetNOrigVars(scip);
   if( nvars != 17 && nvars != 26 && nvars != 37 ) throw Decline();
   m.r = nvars == 17 ? 4 : nvars == 26 ? 5 : 6; m.n = m.r * m.r;
   if( SCIPgetNOrigConss(scip) < 2 || SCIPgetNOrigConss(scip) > 16
      || SCIPgetNActivePricers(scip) || SCIPgetNActiveBenders(scip) ) throw Decline();
   int orientation = SCIPgetObjsense(scip) == SCIP_OBJSENSE_MINIMIZE ? 1 : -1;
   for( int i = 0; i < nvars; ++i )
   {
      w.step(); SCIP_VAR* v = SCIPgetOrigVars(scip)[i];
      if( SCIPvarGetHolelistOriginal(v) != nullptr ) throw Decline();
      if( SCIPvarGetType(v) == SCIP_VARTYPE_BINARY || SCIPvarGetType(v) == SCIP_VARTYPE_INTEGER )
      {
         if( SCIPvarGetLbOriginal(v) != 0 || SCIPvarGetUbOriginal(v) != 1 || SCIPvarGetObj(v) != 0 ) throw Decline();
         m.index[v] = int(m.binary.size()); m.binary.push_back(v);
      }
      else
      {
         if( m.carrier || SCIPvarGetType(v) != SCIP_VARTYPE_CONTINUOUS
            || SCIPvarGetImplType(v) != SCIP_IMPLINTTYPE_NONE || std::abs(SCIPvarGetObj(v)) != 1 ) throw Decline();
         m.carrier = v; m.direction = orientation * (SCIPvarGetObj(v) > 0 ? 1 : -1);
      }
   }
   if( !m.carrier || int(m.binary.size()) != m.n ) throw Decline();
   m.index[m.carrier] = m.n; m.complement.assign(m.n, false);
}
/* A full uniform signed count proposes the literal coordinates. This gate is
 * checked again by parsing the exact row in those coordinates. */
void count(SCIP* scip, Model& m, Work& w)
{
   for( int i = 0; i < SCIPgetNOrigConss(scip); ++i )
   {
      SCIP_CONS* c = SCIPgetOrigConss(scip)[i];
      if( std::string(SCIPconshdlrGetName(SCIPconsGetHdlr(c))) != "linear" ) continue;
      Row raw = row(scip, c, m, w, false);
      if( raw.polynomial.size() != size_t(m.n) ) continue;
      Q magnitude = 0; int negative = 0; bool valid = true;
      std::vector<bool> complement(m.n, false);
      for( const auto& t : raw.polynomial )
      {
         if( t.first >= CARRIER || bits(t.first) != 1 ) { valid = false; break; }
         int index = singletonIndex(t.first); Q a = t.second < 0 ? Q(-t.second) : t.second;
         if( a == 0 || (magnitude != 0 && a != magnitude) ) { valid = false; break; }
         magnitude = a; complement[index] = t.second < 0; negative += t.second < 0;
      }
      if( !valid ) continue;
      for( int reverse = 0; reverse < 2; ++reverse )
      {
         if( (reverse == 0 && !raw.upper) || (reverse == 1 && !raw.lower) ) continue;
         Q upper = reverse == 0 ? floorq(w.check(raw.rhs / magnitude + negative))
            : floorq(w.check(-raw.lhs / magnitude + m.n - negative));
         Q lower = 0;
         if( reverse == 0 && raw.lower ) lower = ceilq(w.check(raw.lhs / magnitude + negative));
         if( reverse == 1 && raw.upper ) lower = ceilq(w.check(-raw.rhs / magnitude + m.n - negative));
         if( upper < 0 || upper > m.r + 5 || lower > upper ) continue;
         m.cap = upper.convert_to<int>(); m.lowCount = std::max(Q(0), lower).convert_to<int>();
         m.countRow = i; m.complement = complement;
         if( reverse ) for( int j = 0; j < m.n; ++j ) m.complement[j] = !m.complement[j];
         return;
      }
   }
   throw Decline();
}
void objective(SCIP* scip, Model& m, Work& w)
{
   for( int i = 0; i < SCIPgetNOrigConss(scip); ++i ) m.rows.push_back(row(scip, SCIPgetOrigConss(scip)[i], m, w, false));
   int occurrence = 0;
   for( int i = 0; i < int(m.rows.size()); ++i )
   {
      const Row& r = m.rows[i];
      auto t = r.polynomial.find(CARRIER);
      for( const auto& v : r.polynomial ) if( v.first / CARRIER && v.first != CARRIER ) throw Decline();
      if( t == r.polynomial.end() ) continue;
      ++occurrence; m.objectiveRow = i; Q a = t->second;
      bool upper = m.direction * a < 0;
      if( (upper && !r.upper) || (!upper && !r.lower) ) throw Decline();
      Q side = upper ? r.rhs : r.lhs;
      add(m.objective, 0, w.check(m.direction * side / a), w);
      for( const auto& v : r.polynomial ) if( v.first != CARRIER )
         add(m.objective, v.first, w.check(-m.direction * v.second / a), w);
   }
   if( occurrence != 1 ) throw Decline();
   Q absolute = 0;
   for( const auto& t : m.objective )
   {
      if( denominator(t.second) != 1 ) throw Decline();
      absolute = w.check(absolute + (t.second < 0 ? Q(-t.second) : t.second));
   }
   if( absolute >= Q(Mask(1) << 50) ) throw Decline();
}
void recover(Model& m, Work& w)
{
   std::vector<Mask> support;
   int factorial = 1; for( int i = 2; i <= m.r; ++i ) factorial *= i;
   for( const auto& t : m.objective ) if( t.first )
   {
      if( t.first >= CARRIER || bits(t.first) != m.r ) throw Decline();
      support.push_back(t.first);
   }
   if( int(support.size()) != factorial ) throw Decline();
   std::vector<Mask> incompatible(m.n, (Mask(1) << m.n) - 1);
   for( Mask s : support ) for( int i = 0; i < m.n; ++i ) if( s & (Mask(1) << i) )
   { w.step(); incompatible[i] &= ~s; }
   for( int i = 0; i < m.n; ++i ) if( bits(incompatible[i]) != 2*m.r - 2 ) throw Decline();
   Mask neighbors = incompatible[0]; std::vector<int> adjacent;
   for( int i = 0; i < m.n; ++i ) if( neighbors & (Mask(1) << i) ) adjacent.push_back(i);
   Mask firstrow = 0;
   for( unsigned subset = 0; subset < (1u << adjacent.size()); ++subset )
   {
      w.step(); if( bits(subset) != m.r - 1 ) continue;
      Mask candidate = 1;
      for( int j = 0; j < int(adjacent.size()); ++j ) if( subset & (1u << j) ) candidate |= Mask(1) << adjacent[j];
      bool clique = true;
      for( int i = 0; i < m.n; ++i ) if( candidate & (Mask(1) << i) )
         if( (incompatible[i] & candidate) != (candidate ^ (Mask(1) << i)) ) clique = false;
      if( clique ) { firstrow = candidate; break; }
   }
   if( !firstrow ) throw Decline();
   std::vector<int> reference;
   for( int i = 0; i < m.n; ++i ) if( firstrow & (Mask(1) << i) ) reference.push_back(i);
   Mask column = (incompatible[0] & ~firstrow) | 1;
   Mask used = 0;
   for( int v = 0; v < m.n; ++v ) if( column & (Mask(1) << v) )
   {
      Mask cells = (incompatible[v] & ~column) | (Mask(1) << v);
      if( bits(cells) != m.r || (cells & used) ) throw Decline();
      used |= cells; std::vector<int> rowgrid(m.r, -1);
      for( int x = 0; x < m.n; ++x ) if( cells & (Mask(1) << x) )
      {
         int col = -1;
         for( int j = 0; j < m.r; ++j ) if( (firstrow & (Mask(1) << x)) ? x == reference[j] : bool(incompatible[x] & (Mask(1) << reference[j])) )
         { if( col >= 0 ) throw Decline(); col = j; }
         if( col < 0 || rowgrid[col] >= 0 ) throw Decline();
         rowgrid[col] = x;
      }
      m.grid.push_back(rowgrid);
   }
   if( int(m.grid.size()) != m.r || bits(used) != m.n ) throw Decline();
   std::vector<int> perm(m.r); for( int i = 0; i < m.r; ++i ) perm[i] = i;
   bool determinant = true; Q scale = 0;
   do
   {
      w.step(); Mask key = 0; int parity = 0;
      for( int i = 0; i < m.r; ++i )
      {
         key |= Mask(1) << m.grid[i][perm[i]];
         for( int j = 0; j < i; ++j ) parity ^= perm[j] > perm[i];
      }
      auto it = m.objective.find(key); if( it == m.objective.end() ) throw Decline();
      Q signedweight = parity ? Q(-it->second) : it->second;
      if( scale == 0 ) scale = signedweight; else if( scale != signedweight ) determinant = false;
      m.supports.push_back(key); m.parities.push_back(parity); m.weights.push_back(it->second);
   } while( std::next_permutation(perm.begin(), perm.end()) );
   m.determinant = determinant; m.determinantScale = scale;
   static const int determinants[] = {1,1,1,2,2,3};
   static const int permanents[] = {1,1,2,2,4,4};
   auto c = m.objective.find(0); m.bound = c == m.objective.end() ? Q(0) : c->second;
   if( m.cap < m.r ) return;
   if( determinant )
      m.bound = w.check(m.bound - (scale < 0 ? Q(-scale) : scale) * determinants[m.cap - m.r]);
   else
   {
      std::vector<Q> negative;
      for( const Q& a : m.weights ) if( a < 0 ) negative.push_back(a);
      std::sort(negative.begin(), negative.end());
      for( int i = 0; i < std::min(int(negative.size()), permanents[m.cap - m.r]); ++i ) m.bound = w.check(m.bound + negative[i]);
   }
}
using Matrix = std::vector<std::vector<int>>;
Matrix seed(const Model& m, Work& w)
{
   Matrix a(m.r, std::vector<int>(m.r, 0));
   if( m.cap < m.r )
   {
      for( int k = 0; k < m.lowCount; ++k ) a[k / m.r][k % m.r] = 1;
      return a;
   }
   if( m.determinant )
   {
      for( int i = 0; i < m.r; ++i ) a[i][i] = 1;
      int e = m.cap - m.r;
      if( e >= 3 ) { a[0][1] = a[1][2] = a[2][0] = 1; }
      if( e == 5 ) { a[1][3] = a[3][0] = 1; }
      if( m.determinantScale > 0 ) std::swap(a[0], a[1]);
   }
   else
   {
      static const int permanent[] = {1,1,2,2,4,4};
      std::vector<int> order;
      for( int i = 0; i < int(m.weights.size()); ++i ) if( m.weights[i] < 0 ) order.push_back(i);
      std::sort(order.begin(), order.end(), [&](int x, int y) { return m.weights[x] < m.weights[y]; });
      if( order.empty() )
      {
         for( int k = 0; k < m.lowCount; ++k ) a[k / m.r][k % m.r] = 1;
         return a;
      }
      bool uniform = true;
      for( const Q& coefficient : m.weights ) { w.step(); if( coefficient != m.weights[order[0]] ) uniform = false; }
      if( uniform )
      {
         for( int i = 0; i < m.r; ++i ) a[i][i] = 1;
         int e = m.cap - m.r;
         if( e >= 2 ) a[0][1] = a[1][0] = 1;
         if( e >= 4 ) a[2][3] = a[3][2] = 1;
      }
      else
         for( int k = 0; k < std::min(int(order.size()), permanent[m.cap - m.r]); ++k )
            for( int i = 0; i < m.r; ++i ) for( int j = 0; j < m.r; ++j )
            { w.step(); if( m.supports[order[k]] & (Mask(1) << m.grid[i][j]) ) a[i][j] = 1; }
   }
   int ones = 0; for( const auto& r : a ) for( int x : r ) ones += x;
   if( ones > m.cap ) throw Decline();
   /* Find a supported matching by subset DP; its column order normalizes the
    * seed to I+B. An added edge i->j outside all directed cycles preserves
    * every supported permutation, including determinant signs. */
   std::vector<std::vector<int>> matching(1 << m.r);
   matching[0] = {-1};
   for( int mask = 0; mask < (1 << m.r); ++mask ) if( !matching[mask].empty() )
   {
      int i = bits(unsigned(mask)); if( i == m.r ) continue;
      for( int j = 0; j < m.r; ++j ) if( !(mask & (1 << j)) && a[i][j] )
      { w.step(); int next = mask | (1 << j); if( matching[next].empty() ) { matching[next] = matching[mask]; matching[next].push_back(j); } }
   }
   auto columns = matching.back(); if( columns.empty() ) throw Decline(); columns.erase(columns.begin());
   while( ones < m.lowCount )
   {
      Matrix reach(m.r, std::vector<int>(m.r, 0));
      for( int i = 0; i < m.r; ++i ) for( int j = 0; j < m.r; ++j ) reach[i][j] = a[i][columns[j]];
      for( int k = 0; k < m.r; ++k ) for( int i = 0; i < m.r; ++i ) for( int j = 0; j < m.r; ++j )
      { w.step(); reach[i][j] |= reach[i][k] && reach[k][j]; }
      bool added = false;
      for( int i = 0; i < m.r && !added; ++i ) for( int j = 0; j < m.r && !added; ++j )
         if( !a[i][columns[j]] && !reach[j][i] ) { a[i][columns[j]] = 1; ++ones; added = true; }
      if( !added ) throw Decline();
   }
   return a;
}
struct Resource
{
   Mask positive = 0, negative = 0;
   int low = 0, high = 0;
};
bool resource(const Row& row, Resource& out, Work& w)
{
   Q magnitude = 0, constant = 0; int negative = 0;
   for( const auto& t : row.polynomial )
   {
      if( t.first == 0 ) { constant = t.second; continue; }
      if( t.first >= CARRIER || bits(t.first) != 1 ) return false;
      Q a = t.second < 0 ? Q(-t.second) : t.second;
      if( magnitude != 0 && a != magnitude ) return false;
      magnitude = a;
      if( t.second < 0 ) { out.negative |= t.first; ++negative; } else out.positive |= t.first;
   }
   if( magnitude == 0 ) return false;
   int n = bits(out.positive | out.negative);
   Q lower = row.lower ? ceilq(w.check((row.lhs - constant) / magnitude + negative)) : Q(0);
   Q upper = row.upper ? floorq(w.check((row.rhs - constant) / magnitude + negative)) : Q(n);
   lower = std::max(Q(0), lower); upper = std::min(Q(n), upper);
   if( lower > upper ) throw Decline();
   out.low = lower.convert_to<int>(); out.high = upper.convert_to<int>(); return true;
}
struct State
{
   int mask, parity, first, second;
   bool operator<(const State& s) const
   { return std::tie(mask, parity, first, second) < std::tie(s.mask, s.parity, s.first, s.second); }
};
struct Trace { State previous; int column; };
bool proposal(const Model& m, const Matrix& a, Mask& point, Work& w)
{
   std::vector<Resource> resources;
   std::map<Mask, std::vector<const Row*>> unary;
   for( const Row& r : m.rows )
   {
      Mask support = 0;
      for( const auto& t : r.polynomial ) { w.step(); support |= t.first; }
      if( support < CARRIER && bits(support) == 1 ) unary[support].push_back(&r);
   }
   for( int i = 0; i < int(m.rows.size()) && resources.size() < 2; ++i )
   {
      if( i == m.countRow || i == m.objectiveRow ) continue;
      Resource r; if( resource(m.rows[i], r, w) ) resources.push_back(r);
   }
   std::vector<int> rho(m.r); for( int i = 0; i < m.r; ++i ) rho[i] = i;
   do
   {
      int rowparity = 0;
      for( int i = 0; i < m.r; ++i ) for( int j = 0; j < i; ++j ) rowparity ^= rho[j] > rho[i];
      bool allowed[6][6]; int cost[6][6][2] = {};
      for( int j = 0; j < m.r; ++j ) for( int k = 0; k < m.r; ++k )
      {
         w.step(); allowed[j][k] = true;
         for( int i = 0; i < m.r; ++i )
         {
            Mask variable = Mask(1) << m.grid[i][j]; int x = a[rho[i]][k];
            for( size_t q = 0; q < resources.size(); ++q )
            {
               if( resources[q].positive & variable ) cost[j][k][q] += x;
               if( resources[q].negative & variable ) cost[j][k][q] += 1 - x;
            }
            auto restrictions = unary.find(variable);
            if( restrictions != unary.end() ) for( const Row* r : restrictions->second )
               if( !satisfies(*r, x ? variable : 0, Q(0), w) ) allowed[j][k] = false;
         }
      }
      std::map<State, Trace> states;
      State initial{0,0,0,0}; states.emplace(initial, Trace{initial,-1});
      std::vector<State> layer{initial};
      for( int j = 0; j < m.r && !layer.empty(); ++j )
      {
         std::vector<State> next;
         for( const State& s : layer ) for( int k = 0; k < m.r; ++k )
         {
            w.step(); if( (s.mask & (1 << k)) || !allowed[j][k] ) continue;
            State t{s.mask | (1 << k), s.parity ^ (bits(unsigned(s.mask >> (k+1))) & 1),
               s.first + cost[j][k][0], s.second + cost[j][k][1]};
            if( (!resources.empty() && t.first > resources[0].high)
               || (resources.size() > 1 && t.second > resources[1].high) ) continue;
            if( states.emplace(t, Trace{s,k}).second ) next.push_back(t);
            if( states.size() > 50000 ) throw Decline();
         }
         layer.swap(next);
      }
      for( const State& terminal : layer )
      {
         if( m.determinant && terminal.parity != rowparity ) continue;
         if( (!resources.empty() && terminal.first < resources[0].low)
            || (resources.size() > 1 && terminal.second < resources[1].low) ) continue;
         State current = terminal; std::vector<int> pi(m.r);
         for( int j = m.r - 1; j >= 0; --j ) { const Trace& t = states.at(current); pi[j] = t.column; current = t.previous; }
         Mask candidate = 0;
         for( int i = 0; i < m.r; ++i ) for( int j = 0; j < m.r; ++j )
            if( a[rho[i]][pi[j]] ) candidate |= Mask(1) << m.grid[i][j];
         Q carrier = m.direction * m.bound;
         if( value(m.objective, candidate, Q(0), w) != m.bound ) continue;
         bool feasible = true;
         for( const Row& r : m.rows ) if( !satisfies(r, candidate, carrier, w) ) { feasible = false; break; }
         if( feasible ) { point = candidate; return true; }
      }
   } while( std::next_permutation(rho.begin(), rho.end()) );
   return false;
}
/* Closed native ownership is necessary even after SCIPcheckSol: cliques,
 * inactive bounded owners and no-cons handlers need not be explicit rows. */
void live(SCIP* scip, const Model& m, Mask point, Work& w, std::vector<SCIP_VAR*>& variables)
{
   if( SCIPgetNCliques(scip) || SCIPgetNActivePricers(scip) || SCIPgetNActiveBenders(scip) ) throw Decline();
   for( int i = 0; i < SCIPgetNConshdlrs(scip); ++i )
   {
      w.step(); SCIP_CONSHDLR* h = SCIPgetConshdlrs(scip)[i];
      if( SCIPconshdlrNeedsCons(h) ) continue;
      std::string name(SCIPconshdlrGetName(h));
      if( name != "integral" && name != "fixedvar" && name != "components" && name != "countsols"
         && name != "benders" && name != "benderslp" && name != "exactsol" ) throw Decline();
      if( name == "countsols" )
      {
         SCIP_Bool active;
         if( SCIPgetBoolParam(scip, "constraints/countsols/active", &active) != SCIP_OKAY || active ) throw Decline();
      }
   }
   Model current(m); std::set<SCIP_VAR*> owned;
   for( int i = 0; i <= m.n; ++i )
   {
      w.step(); SCIP_VAR* source = i == m.n ? m.carrier : m.binary[i]; SCIP_VAR* v = nullptr;
      if( SCIPgetTransformedVar(scip, source, &v) != SCIP_OKAY || !v ) throw Decline();
      SCIP_VARSTATUS status = SCIPvarGetStatus(v);
      if( status != SCIP_VARSTATUS_LOOSE && status != SCIP_VARSTATUS_COLUMN && status != SCIP_VARSTATUS_FIXED ) throw Decline();
      /* The NL reader creates integer [0,1] columns before installing their
       * bounds; transformation can declare them binary. These types impose
       * the same exact unit-box domain. Continuous strengthening is refused. */
      if( (i == m.n ? SCIPvarGetType(v) != SCIP_VARTYPE_CONTINUOUS
            : (SCIPvarGetType(v) != SCIP_VARTYPE_BINARY && SCIPvarGetType(v) != SCIP_VARTYPE_INTEGER))
         || SCIPvarGetImplType(v) != SCIPvarGetImplType(source)
         || SCIPvarGetHolelistGlobal(v) || SCIPvarGetHolelistLocal(v)
         || SCIPvarGetNVlbs(v) || SCIPvarGetNVubs(v) ) throw Decline();
      if( SCIPvarIsActive(v) && (SCIPvarGetNImpls(v, FALSE) || SCIPvarGetNImpls(v, TRUE)) ) throw Decline();
      if( !owned.insert(v).second ) throw Decline();
      current.index[v] = i; variables.push_back(v);
      Q x = i == m.n ? Q(m.direction * m.bound) : Q(bool(point & (Mask(1) << i)) ^ m.complement[i]);
      double lo = SCIPvarGetLbGlobal(v), hi = SCIPvarGetUbGlobal(v);
      double localLo = SCIPvarGetLbLocal(v), localHi = SCIPvarGetUbLocal(v);
      if( (!SCIPisInfinity(scip, -localLo) && x < Q(localLo))
         || (!SCIPisInfinity(scip, localHi) && x > Q(localHi)) ) throw Decline();
      double sourceLo = SCIPvarGetLbOriginal(source), sourceHi = SCIPvarGetUbOriginal(source);
      if( (!SCIPisInfinity(scip, -sourceLo) && (SCIPisInfinity(scip, -lo) || Q(lo) < Q(sourceLo)))
         || (!SCIPisInfinity(scip, sourceHi) && (SCIPisInfinity(scip, hi) || Q(hi) > Q(sourceHi))) ) throw Decline();
      if( (!SCIPisInfinity(scip, -lo) && x < Q(lo)) || (!SCIPisInfinity(scip, hi) && x > Q(hi))
         || (!SCIPisInfinity(scip, -sourceLo) && x < Q(sourceLo)) || (!SCIPisInfinity(scip, sourceHi) && x > Q(sourceHi)) ) throw Decline();
      if( SCIPvarIsIntegral(v) && denominator(x) != 1 ) throw Decline();
      double objective = SCIPvarGetObj(v);
      if( !std::isfinite(objective) || (i < m.n && objective != 0)
         || (i == m.n && status != SCIP_VARSTATUS_FIXED && Q(objective) * m.direction <= 0) ) throw Decline();
   }
   for( int i = 0; i < SCIPgetNVars(scip); ++i ) { w.step(); if( !owned.count(SCIPgetVars(scip)[i]) ) throw Decline(); }
   for( int i = 0; i < SCIPgetNFixedVars(scip); ++i ) { w.step(); if( !owned.count(SCIPgetFixedVars(scip)[i]) ) throw Decline(); }
   std::map<SCIP_CONS*, Row> rows;
   for( int i = 0; i < SCIPgetNConss(scip); ++i )
   {
      Row r = row(scip, SCIPgetConss(scip)[i], current, w, true);
      if( !satisfies(r, point, Q(m.direction * m.bound), w) ) throw Decline();
      rows.emplace(r.owner, std::move(r));
   }
   for( int i = 0; i < SCIPgetNConshdlrs(scip); ++i )
   {
      SCIP_CONSHDLR* h = SCIPgetConshdlrs(scip)[i];
      for( int j = 0; j < SCIPconshdlrGetNCheckConss(h); ++j )
      { w.step(); if( !rows.count(SCIPconshdlrGetCheckConss(h)[j]) ) throw Decline(); }
      for( int j = 0; j < SCIPconshdlrGetNEnfoConss(h); ++j )
      { w.step(); if( !rows.count(SCIPconshdlrGetEnfoConss(h)[j]) ) throw Decline(); }
   }
   for( const Row& original : m.rows )
   {
      SCIP_CONS* transformed = nullptr;
      if( SCIPgetTransformedCons(scip, original.owner, &transformed) != SCIP_OKAY ) throw Decline();
      auto it = rows.find(transformed); if( it == rows.end() ) throw Decline();
      const Row& r = it->second;
      if( original.lower != r.lower || original.upper != r.upper || original.lhs != r.lhs
         || original.rhs != r.rhs || original.polynomial != r.polynomial ) throw Decline();
   }
}
void rebind(SCIP* scip, const Model& m, Mask point, Work& w, std::vector<SCIP_VAR*>& variables)
{
   Model fresh; basic(scip, fresh, w); count(scip, fresh, w); objective(scip, fresh, w);
   if( fresh.binary != m.binary || fresh.carrier != m.carrier || fresh.direction != m.direction
      || fresh.complement != m.complement || fresh.cap != m.cap || fresh.lowCount != m.lowCount
      || fresh.countRow != m.countRow || fresh.objectiveRow != m.objectiveRow || fresh.objective != m.objective
      || fresh.rows.size() != m.rows.size() ) throw Decline();
   for( size_t i = 0; i < m.rows.size(); ++i )
   {
      const Row& a = m.rows[i]; const Row& b = fresh.rows[i];
      if( a.owner != b.owner || a.polynomial != b.polynomial || a.lower != b.lower || a.upper != b.upper
         || a.lhs != b.lhs || a.rhs != b.rhs ) throw Decline();
   }
   variables.clear(); live(scip, m, point, w, variables);
   if( SCIPisStopped(scip) || SCIPisReoptEnabled(scip) || !SCIPallowStrongDualReds(scip) ) throw Decline();
}
SCIP_DECL_PRESOLCOPY(copyMatchingcert)
{
   SCIP_CALL( SCIPincludePresolMatchingcert(scip) ); return SCIP_OKAY;
}
/* Native checkers and publication APIs can return errors. Keep the temporary
 * solution owned across every return and exception. The nonconsuming addSol
 * API avoids ambiguous ownership if a storage event returns an error. */
struct Solution
{
   SCIP* scip;
   SCIP_SOL* sol = nullptr;
   explicit Solution(SCIP* owner) : scip(owner) {}
   ~Solution() { if( sol ) SCIP_CALL_ABORT( SCIPfreeSol(scip, &sol) ); }
   Solution(const Solution&) = delete;
   Solution& operator=(const Solution&) = delete;
};
SCIP_DECL_PRESOLEXEC(execMatchingcert)
{
   *result = SCIP_DIDNOTRUN; SCIP_Bool enabled;
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/matchingcert/enabled", &enabled) );
   if( !enabled ) return SCIP_OKAY;
   if( SCIPisStopped(scip) || nrounds != 0 || SCIPgetSubscipDepth(scip) || SCIPisExact(scip) || SCIPisReoptEnabled(scip) || !SCIPallowStrongDualReds(scip) ) return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   try
   {
      Work w(scip); Model m; basic(scip, m, w); count(scip, m, w); objective(scip, m, w); recover(m, w);
      Matrix a = seed(m, w); Mask point = 0; if( !proposal(m, a, point, w) ) throw Decline();
      std::vector<SCIP_VAR*> variables; live(scip, m, point, w, variables);
      double carrier = (m.direction * m.bound).convert_to<double>();
      if( !std::isfinite(carrier) || Q(carrier) != m.direction * m.bound || SCIPisStopped(scip) ) throw Decline();
      Solution solution(scip); SCIP_SOL* created = nullptr;
      /* Failed construction may leave partial output unsuitable for freeSol. */
      SCIP_CALL( SCIPcreateSol(scip, &created, nullptr) );
      solution.sol = created;
      SCIP_SOL*& sol = solution.sol; SCIP_Bool feasible, stored;
      for( int i = 0; i < m.n; ++i )
         SCIP_CALL( SCIPsetSolVal(scip, sol, variables[i], bool(point & (Mask(1) << i)) ^ m.complement[i]) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, variables[m.n], carrier) );
      SCIP_CALL( SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible) );
      if( feasible ) SCIP_CALL( SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE) );
      if( !feasible || SCIPisStopped(scip) ) return SCIP_OKAY;
      rebind(scip, m, point, w, variables);
      SCIP_Bool infeasible, tightened;
      if( m.direction > 0 ) SCIP_CALL( SCIPtightenVarLb(scip, variables[m.n], carrier, TRUE, &infeasible, &tightened) );
      else SCIP_CALL( SCIPtightenVarUb(scip, variables[m.n], carrier, TRUE, &infeasible, &tightened) );
      if( infeasible ) { *result = SCIP_CUTOFF; return SCIP_OKAY; }
      SCIP_CALL( SCIPaddSol(scip, sol, &stored) );
      if( tightened ) { ++*nchgbds; *result = SCIP_SUCCESS; }
      SCIPinfoMessage(scip, nullptr, "matchingcert: exact %s bound attained, order %d, cap %d, %d work, bound %s\n",
         m.determinant ? "determinant" : "weighted-permutation", m.r, m.cap, w.operations, m.bound.str().c_str());
   }
   catch( const Decline& ) {}
   catch( const std::bad_alloc& ) { return SCIP_NOMEMORY; }
   return SCIP_OKAY;
}
}
#else
namespace
{
SCIP_DECL_PRESOLCOPY(copyMatchingcert)
{
   SCIP_CALL( SCIPincludePresolMatchingcert(scip) ); return SCIP_OKAY;
}
SCIP_DECL_PRESOLEXEC(execMatchingcert)
{
   *result = SCIP_DIDNOTRUN; SCIP_Bool enabled;
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/matchingcert/enabled", &enabled) );
   if( enabled ) { SCIPerrorMessage("matchingcert requires Boost headers in this build\n"); return SCIP_INVALIDCALL; }
   return SCIP_OKAY;
}
SCIP_DECL_PARAMCHGD(unavailableMatchingcert)
{
   if( SCIPparamGetBool(param) )
   { SCIPerrorMessage("matchingcert is unavailable: configure with Boost headers or build with BOOST=true\n"); return SCIP_PARAMETERWRONGVAL; }
   return SCIP_OKAY;
}
}
#endif
extern "C" SCIP_RETCODE SCIPincludePresolMatchingcert(SCIP* scip)
{
   SCIP_PRESOL* p = nullptr;
   SCIP_DECL_PARAMCHGD((*changed)) = nullptr;
#ifndef SCIP_WITH_MATCHINGCERT
   changed = unavailableMatchingcert;
#endif
   SCIP_CALL( SCIPincludePresolBasic(scip, &p, "matchingcert", "exact sparse matching objective with resource-attaining certificate",
      9000000, 1, SCIP_PRESOLTIMING_FAST, execMatchingcert, nullptr) );
   SCIP_CALL( SCIPsetPresolCopy(scip, p, copyMatchingcert) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/matchingcert/enabled", "enable exact sparse matching bound with checked attainment",
      nullptr, TRUE, FALSE, changed, nullptr) );
   return SCIP_OKAY;
}
