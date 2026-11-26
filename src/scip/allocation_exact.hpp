/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */

/**@file   allocation_exact.hpp
 * @brief  exact search over the openings of private quadratic allocation
 *
 * Opening i has fee f_i, customer j has demand d_j > 0, and w_ji >= 0 is the sum of a_e^2 / q_e over the arcs of
 * customer j served by opening i. For an opening vector b the master value is
 *
 *    g(b) = c0 + f'b + sum_j d_j^2 / S_j(b),   S_j(b) = sum_i w_ji b_i,
 *
 * and g(b) is infinite if some S_j(b) is zero. Under the privacy conditions of the allocation-projection chapter
 * (Proposition master) every exactly feasible point of the source model with openings b costs at least g(b).
 *
 * A depth-first branch and bound over the openings returns an opening vector and an exact lower bound m on g over
 * all of {0,1}^F. A node with open set O and free set R has two lower bounds for every completion O + T, T in R:
 * all free openings open, c0 + f(O) + sum_R min(0, f_i) + sum_j d_j^2 / S_j(O + R), and, if S_j(O) > 0 for all j,
 * the first-order bound g(O) + sum_R min(0, f_i - delta_i) with
 * delta_i = sum_j d_j^2 w_ji / (S_j(O) (S_j(O) + w_ji)) (Proposition exact-node).
 *
 * Node bounds are computed in binary64 and lowered by an a priori bound on their rounding error (margin()).
 * Candidate opening vectors are priced exactly in integer fixed point, which gives rational enclosures of g(b). The
 * published bound is the minimum of the exact lower prices of the final incumbent and of every priced leaf; a
 * pruned node's lowered bound is at least the exact upper price of the incumbent at that time, which is at least
 * the final incumbent's.
 *
 * The header uses no SCIP types, so the search is tested on its own.
 */

#ifndef SCIP_ALLOCATION_EXACT_HPP
#define SCIP_ALLOCATION_EXACT_HPP

#include "scip/fp_environment.hpp"
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <functional>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace allocationexact
{
using Q = boost::multiprecision::cpp_rational;
using Z = boost::multiprecision::cpp_int;

/** The attempt publishes nothing; what() names the reason for the marker line. */
struct Refuse : std::runtime_error
{
   explicit Refuse(const char* reason) : std::runtime_error(reason) {}
};

inline void need(bool condition, const char* reason)
{
   if( !condition )
      throw Refuse(reason);
}

/** Largest binary64 number at most q. */
inline double down(const Q& q)
{
   double x = q.convert_to<double>();
   need(std::isfinite(x), "range");
   if( Q(x) > q )
      x = std::nextafter(x, -INFINITY);
   return x;
}

/** Smallest binary64 number at least q. */
inline double up(const Q& q)
{
   return -down(-q);
}

/** Once the root is cut off, SCIP closes on the installed bound L and reports the upper bound U, both binary64
 *  numbers in transformed units with positive scale s, through its binary64 retransforms L' and U' in original
 *  units. Every reported number must lie within epsilon of the exact optimum m, of the witness's exact objective v
 *  and of its objective W as SCIP reports it: U - L <= epsilon unscaled and scaled, and L' and U' within epsilon of
 *  m, v and W. A retransform through cancelling offsets rounds to a coarse grid, so L' and W can lie on opposite
 *  sides of m, each within epsilon of m but not of each other, and W can round to L' while v lies farther away. */
inline bool publishedBoundsWithin(double lower, double upper, double scale, double lowerOrig, double upperOrig,
   double witnessOrig, const Q& m, const Q& v, const Q& epsilon)
{
   for( double value : {lower, upper, scale, lowerOrig, upperOrig, witnessOrig} )
      if( !std::isfinite(value) )
         return false;
   const Q gap = Q(upper) - Q(lower);
   if( gap > epsilon || Q(scale) * gap > epsilon )
      return false;
   for( double end : {lowerOrig, upperOrig} )
      for( const Q& target : {m, v, Q(witnessOrig)} )
         if( abs(Q(end) - target) > epsilon )
            return false;
   return true;
}

/** Search work: nodes visited. */
constexpr long long NODE_CAP = 2000000;
/** Openings: at most this many. The greedy start costs F^2 J operations, and the search stack holds F^2 bytes. The
 *  constructor of Instance checks the count; a caller that collects openings should check it as it goes. */
constexpr int MAX_OPENINGS = 1024;
/** Dense opening-by-customer data: at most this many entries. */
constexpr long long MAX_ENTRIES = 1LL << 20;
/** Bits of the fixed-point sums below the leading bit of the smallest weight, and bits of a priced value. */
constexpr int SUM_BITS = 64;
constexpr int VALUE_BITS = 100;

/** The exact data of the master problem. */
struct Master
{
   std::vector<std::vector<Q>> w;           /**< w[j][i] >= 0, customer by opening */
   std::vector<Q> demand2;                  /**< d_j^2 > 0 */
   std::vector<Q> fees;                     /**< f_i */
   Q constant = 0;                          /**< c0 */
};

/** Exact (lower, upper) enclosure of a master value. */
struct Price
{
   bool feasible = false;
   Q lower = 0, upper = 0;
};

/** Result of a finished search. */
struct Result
{
   std::vector<int> opened;                 /**< best opening set found */
   Q lower = 0;                             /**< exact lower bound on g over all opening vectors */
   Q upper = 0;                             /**< exact upper bound on g(opened) */
   long long nodes = 0;
};

class Instance
{
public:
   explicit Instance(const Master& master) : F(int(master.fees.size())), J(int(master.demand2.size())), data(master)
   {
      need(F > 0 && J > 0 && int(master.w.size()) == J, "empty master");
      need(F <= MAX_OPENINGS, "opening count");
      need((long long)F * J <= MAX_ENTRIES, "dense data size");
      Q smallest = 0;
      std::vector<double> values;
      for( int j = 0; j < J; ++j )
      {
         need(int(master.w[j].size()) == F, "master shape");
         need(master.demand2[j] > 0, "positive demand");
         for( const Q& v : master.w[j] )
         {
            need(v >= 0, "negative weight");
            if( v > 0 && (smallest == 0 || v < smallest) )
               smallest = v;
         }
      }
      need(smallest > 0, "no arc");
      // Nonzero binary64 inputs lie in [2^-200, 2^200], so every intermediate of a node bound is a normal number.
      auto inRange = [](const Q& v) {
         if( v == 0 )
            return true;
         const Q a = v < 0 ? Q(-v) : v;
         return a >= Q(1) / (Z(1) << 200) && a <= Q(Z(1) << 200);
      };
      for( const auto& row : master.w )
         for( const Q& v : row )
            need(inRange(v), "data range");
      for( const Q& v : master.demand2 )
         need(inRange(v), "data range");
      for( const Q& v : master.fees )
         need(inRange(v), "data range");
      need(inRange(master.constant), "data range");

      W.assign((size_t)J * F, 0.0);
      for( int j = 0; j < J; ++j )
         for( int i = 0; i < F; ++i )
            W[(size_t)j * F + i] = master.w[j][i].convert_to<double>();
      D2.resize(J);
      for( int j = 0; j < J; ++j )
         D2[j] = master.demand2[j].convert_to<double>();
      f.resize(F);
      for( int i = 0; i < F; ++i )
         f[i] = master.fees[i].convert_to<double>();
      c0 = master.constant.convert_to<double>();

      // Fixed point: wlo <= w 2^P <= whi with at least SUM_BITS significant bits for the smallest weight.
      P = SUM_BITS - floorLog2(smallest);
      need(P >= 0 && P <= 4096, "fixed-point scale");
      wlo.assign((size_t)J * F, Z(0));
      whi.assign((size_t)J * F, Z(0));
      for( int j = 0; j < J; ++j )
         for( int i = 0; i < F; ++i )
         {
            const Q& v = master.w[j][i];
            if( v == 0 )
               continue;
            const Z n = numerator(v) << P, d = denominator(v);
            Z q = n / d;
            wlo[(size_t)j * F + i] = q;
            whi[(size_t)j * F + i] = q * d == n ? q : q + 1;
         }
      N = 2 * F + J + 10;
   }

   const int F, J;

   /** Exact enclosure of g(opened); infeasible if some customer has no open arc. */
   Price exactPrice(const std::vector<int>& opened) const
   {
      Price price;
      Q base = data.constant;
      for( int i : opened )
         base += data.fees[i];
      Z loterms = 0, hiterms = 0;
      for( int j = 0; j < J; ++j )
      {
         Z slo = 0, shi = 0;
         for( int i : opened )
         {
            slo += wlo[(size_t)j * F + i];
            shi += whi[(size_t)j * F + i];
         }
         if( shi == 0 )
            return price;
         need(slo > 0, "fixed-point resolution");
         const Z n = numerator(data.demand2[j]) << (P + VALUE_BITS), d = denominator(data.demand2[j]);
         loterms += n / (d * shi);
         const Z den = d * slo;
         Z q = n / den;
         hiterms += q * den == n ? q : q + 1;
      }
      const Q unit = Q(Z(1) << VALUE_BITS);
      price.feasible = true;
      price.lower = base + Q(loterms) / unit;
      price.upper = base + Q(hiterms) / unit;
      return price;
   }

   /** Exact master value of an opening vector, for tests; requires every customer covered. */
   Q value(const std::vector<int>& opened) const
   {
      Q v = data.constant;
      for( int i : opened )
         v += data.fees[i];
      for( int j = 0; j < J; ++j )
      {
         Q s = 0;
         for( int i : opened )
            s += data.w[j][i];
         need(s > 0, "uncovered customer");
         v += data.demand2[j] / s;
      }
      return v;
   }

   /** An upper bound on the rounding error of a node bound with computed magnitude M.
    *
    *  Take a node with p open and t free openings, p + t <= F, and J customers. The longest chain of roundings is
    *  in the first-order bound: the numerator D2 * W and its operands, 3; the denominator SO * (SO + W), 2p + 2;
    *  the division, 1; the sum over customers, J - 1; f - delta, 1; the sum over free openings, t - 1; the final
    *  additions, at most 3, with the rounding of c0. The total is at most 2F + J + 9, below n = 2F + J + 10. The
    *  all-open bound's chain is shorter. With every intermediate a normal number, the computed bound differs from
    *  the exact one by at most gamma_n M (Higham, Lemma 3.1 and Section 4.2; any summation order, also with fused
    *  multiply-add), where M is the exact sum of the magnitudes of the terms, and M <= M_hat / (1 - gamma_n). With
    *  n u < 1/4 the error is at most 2 n u M_hat; the returned value is four times that, which also covers the
    *  rounding of this product. */
   double margin(double magnitude) const
   {
      const double unit = std::ldexp(1.0, -53);
      need(2.0 * N * unit < 0.5, "evaluation envelope");
      return 8.0 * N * unit * magnitude;
   }

   /** Run the search. stopped() is polled every 64 nodes and before each trial of the greedy start. */
   Result search(const std::function<bool()>& stopped, long long nodecap = NODE_CAP) const
   {
      need(scip_fp::binary64Environment(), "arithmetic mode");
      Result result;
      bool haveBest = false;
      Q bestUpper = 0, bestLower = 0;
      double bestUpperUp = INFINITY;           // smallest binary64 at least bestUpper
      std::vector<int> best;
      bool haveLeaf = false;
      Q leafLower = 0;

      auto offer = [&](const std::vector<char>& mask) -> Price {
         std::vector<int> opened;
         for( int i = 0; i < F; ++i )
            if( mask[i] )
               opened.push_back(i);
         Price price = exactPrice(opened);
         if( price.feasible && (!haveBest || price.upper < bestUpper) )
         {
            haveBest = true;
            bestUpper = price.upper;
            bestLower = price.lower;
            bestUpperUp = up(bestUpper);
            best = opened;
         }
         return price;
      };

      // Greedy closing from the all-open vector gives a first incumbent.
      std::vector<char> mask(F, 1);
      double current = floatPrice(mask);
      while( true )
      {
         need(!stopped(), "search budget");
         double bestTrial = INFINITY;
         int bestIndex = -1;
         for( int i = 0; i < F; ++i )
         {
            if( !mask[i] )
               continue;
            need(!stopped(), "search budget");
            mask[i] = 0;
            const double trial = floatPrice(mask);
            mask[i] = 1;
            if( trial < bestTrial )
            {
               bestTrial = trial;
               bestIndex = i;
            }
         }
         if( bestIndex < 0 || !(bestTrial < current) )
            break;
         current = bestTrial;
         mask[bestIndex] = 0;
      }
      if( std::isfinite(current) )
         offer(mask);

      struct Node
      {
         std::vector<char> on, free;
      };
      std::vector<Node> stack;
      stack.push_back(Node{std::vector<char>(F, 0), std::vector<char>(F, 1)});
      std::vector<double> SA(J), SO(J), delta(F);
      long long nodes = 0;
      while( !stack.empty() )
      {
         ++nodes;
         need(nodes <= nodecap, "search budget");
         if( (nodes & 63) == 0 )
            need(!stopped(), "search budget");
         Node node = std::move(stack.back());
         stack.pop_back();
         const std::vector<char>& on = node.on;
         const std::vector<char>& free = node.free;

         // All free openings open.
         bool covered = true, opencovered = true;
         for( int j = 0; j < J && covered; ++j )
         {
            double sa = 0.0, so = 0.0;
            const double* row = &W[(size_t)j * F];
            for( int i = 0; i < F; ++i )
            {
               if( on[i] )
               {
                  so += row[i];
                  sa += row[i];
               }
               else if( free[i] )
                  sa += row[i];
            }
            SA[j] = sa;
            SO[j] = so;
            covered = sa > 0.0;
            opencovered = opencovered && so > 0.0;
         }
         if( !covered )
            continue;                          // a customer without an available arc: no feasible completion
         double feesOpen = 0.0, feesSize = 0.0, feesFree = 0.0;
         bool anyFree = false;
         for( int i = 0; i < F; ++i )
         {
            if( on[i] )
            {
               feesOpen += f[i];
               feesSize += std::fabs(f[i]);
            }
            else if( free[i] )
            {
               anyFree = true;
               feesSize += std::fabs(f[i]);
               feesFree += std::min(0.0, f[i]);
            }
         }
         double A = 0.0;
         for( int j = 0; j < J; ++j )
            A += D2[j] / SA[j];
         double bound = c0 + feesOpen + feesFree + A;
         double lowered = bound - margin(std::fabs(c0) + feesSize + A);
         bool haveDelta = false;
         if( opencovered )
         {
            double R = 0.0;
            for( int j = 0; j < J; ++j )
               R += D2[j] / SO[j];
            double second = 0.0, deltaFree = 0.0;
            for( int i = 0; i < F; ++i )
            {
               delta[i] = 0.0;
               if( !free[i] )
                  continue;
               double d = 0.0;
               for( int j = 0; j < J; ++j )
               {
                  const double wv = W[(size_t)j * F + i];
                  if( wv != 0.0 )
                     d += D2[j] * wv / (SO[j] * (SO[j] + wv));
               }
               delta[i] = d;
               deltaFree += d;
               second += std::min(0.0, f[i] - d);
            }
            haveDelta = true;
            const double base = c0 + feesOpen + R;
            const double secondMargin = margin(std::fabs(c0) + feesSize + R + deltaFree);
            const double secondBound = base + second;
            if( secondBound - secondMargin > lowered )
               lowered = secondBound - secondMargin;
            // The open set alone is a candidate; this only proposes incumbents.
            if( anyFree && (!haveBest || base - secondMargin < bestUpperUp) )
               offer(on);
         }
         // Prune only if the lowered bound, rounded down once more, reaches the exact incumbent price.
         if( haveBest && std::nextafter(lowered, -INFINITY) >= bestUpperUp )
            continue;
         if( !anyFree )
         {
            Price price = offer(on);
            if( price.feasible && (!haveLeaf || price.lower < leafLower) )
            {
               haveLeaf = true;
               leafLower = price.lower;
            }
            continue;
         }
         int pick = -1;
         if( haveDelta )
         {
            double score = INFINITY;
            for( int i = 0; i < F; ++i )
               if( free[i] && f[i] - delta[i] < score )
               {
                  score = f[i] - delta[i];
                  pick = i;
               }
         }
         else
         {
            int cover = -1;
            for( int i = 0; i < F; ++i )
            {
               if( !free[i] )
                  continue;
               int c = 0;
               for( int j = 0; j < J; ++j )
                  c += W[(size_t)j * F + i] > 0.0;
               if( c > cover )
               {
                  cover = c;
                  pick = i;
               }
            }
         }
         if( pick < 0 )
         {
            // Every free opening has a nonfinite score; take the first free one.
            for( int i = 0; i < F && pick < 0; ++i )
               if( free[i] )
                  pick = i;
         }
         // Open and free sets are disjoint. The child that opens the pick is searched first.
         std::vector<char> rest = free;
         rest[pick] = 0;
         std::vector<char> openOn = on;
         openOn[pick] = 1;
         stack.push_back(Node{std::move(node.on), rest});
         stack.push_back(Node{std::move(openOn), std::move(rest)});
      }
      need(haveBest, "no feasible opening");
      result.opened = best;
      result.upper = bestUpper;
      result.lower = haveLeaf && leafLower < bestLower ? leafLower : bestLower;
      result.nodes = nodes;
      return result;
   }

private:
   const Master& data;
   std::vector<double> W, D2, f;
   double c0 = 0.0;
   std::vector<Z> wlo, whi;
   int P = 0;
   int N = 0;

   static int floorLog2(const Q& v)
   {
      // floor(log2(v)) for v > 0, exactly.
      const Z n = numerator(v), d = denominator(v);
      int e = int(boost::multiprecision::msb(n)) - int(boost::multiprecision::msb(d));
      // Now 2^(e-1) < v < 2^(e+1); adjust to 2^e <= v < 2^(e+1).
      auto atLeast = [&](int k) {
         return k >= 0 ? n >= (d << k) : (n << -k) >= d;
      };
      while( !atLeast(e) )
         --e;
      while( atLeast(e + 1) )
         ++e;
      return e;
   }

   /** Binary64 master value of a mask, for the greedy start only. */
   double floatPrice(const std::vector<char>& mask) const
   {
      double v = 0.0;
      for( int i = 0; i < F; ++i )
         if( mask[i] )
            v += f[i];
      for( int j = 0; j < J; ++j )
      {
         double s = 0.0;
         for( int i = 0; i < F; ++i )
            if( mask[i] )
               s += W[(size_t)j * F + i];
         if( !(s > 0.0) )
            return INFINITY;
         v += D2[j] / s;
      }
      return v;
   }
};
}

#endif
