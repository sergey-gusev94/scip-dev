/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#ifndef SCIP_FRUSTRATEDCYCLES_LATTICE_HPP
#define SCIP_FRUSTRATEDCYCLES_LATTICE_HPP
#include "scip/frustratedcycles_model.hpp"
#include <boost/multiprecision/cpp_int.hpp>
namespace frustratedcycles
{
/** Round only the exact full-box vertex lattice, before native allowances. */
inline double latticeBound(const Model& model,double bound)
{
   using boost::multiprecision::cpp_int;
   using boost::multiprecision::cpp_rational;
   try
   {
      std::set<int> vertices;
      for(const auto& t:model.polynomial) if(degree(t.first)==2)
      { vertices.insert(t.first.first);vertices.insert(t.first.second); }
      for(int i:vertices) if(model.boxes.at(i)!=std::make_pair(0.,1.)) throw Refusal("nonunit vertex lattice box");
      cpp_rational offset=0; std::vector<cpp_rational> coefficients;
      cpp_int denominator=1;
      for(const auto& t:model.polynomial)
      {
         if(!t.second.point()) throw Refusal("uncertain vertex lattice coefficient");
         cpp_rational c(t.second.lo());
         if(degree(t.first)==0) offset+=c;
         else if(degree(t.first)==1 && !vertices.count(t.first.first))
         {
            const auto& box=model.boxes.at(t.first.first);
            double endpoint=c>=0 ? box.first : box.second;
            if(!std::isfinite(endpoint) || std::abs(endpoint)>=1e20) throw Refusal("unbounded lattice remainder");
            offset+=c*cpp_rational(endpoint);
         }
         else coefficients.push_back(c);
      }
      // Every remaining product coordinate has the captured exact unit box.
      // A multiaffine polynomial attains its full-box minimum at a vertex.
      for(const auto& c:coefficients) denominator=std::max(denominator,boost::multiprecision::denominator(c));
      cpp_int divisor=0;
      for(const auto& c:coefficients)
      {
         cpp_int value=boost::multiprecision::numerator(c)*(denominator/boost::multiprecision::denominator(c));
         if(value<0) value=-value;
         while(value!=0){cpp_int rem=divisor%value;divisor=value;value=rem;}
      }
      if(divisor==0) return bound;
      cpp_rational step=cpp_rational(divisor)/denominator;
      cpp_rational quotient=(cpp_rational(bound)-offset)/step;
      cpp_int numerator=boost::multiprecision::numerator(quotient),den=boost::multiprecision::denominator(quotient);
      cpp_int integer=numerator/den;
      if(numerator>0 && numerator%den!=0) ++integer;
      cpp_rational exact=offset+step*integer;
      double rounded=exact.convert_to<double>();
      if(!std::isfinite(rounded)) throw Refusal("lattice conversion overflow");
      if(cpp_rational(rounded)>exact) rounded=std::nextafter(rounded,-std::numeric_limits<double>::infinity());
      if(!std::isfinite(rounded) || cpp_rational(rounded)>exact) throw Refusal("lattice conversion was not outward");
      return std::max(bound,rounded);
   }
   catch(const Refusal&) {return bound;}
}
/** An upper limit on every packing bound of the model. The atom graph has no loops or repeated edges, and the
 *  checker accepts only supports of odd parity with even degrees, so each support has at least three edge
 *  incidences. A packing scaled to the capacities therefore has value at most W/3, where W is the sum of the atom
 *  capacities, and every certified bound is a double at most K + W/3, with K the upper end of the constant. That
 *  sum is taken exactly and rounded down, since outward rounding past a lattice point would cost a full lattice
 *  step, and latticeBound() is monotone in its argument. Returns infinity, no limit, for invalid capacities and
 *  when K + W/3 exceeds the binary64 range. */
inline double packingCap(const Model& model)
{
   using boost::multiprecision::cpp_int;
   using boost::multiprecision::cpp_rational;
   // Each positive double is an integer of at most 53 bits times 2^(e-53) with e-53 >= -1126, so the sum is exact
   // as an integer in units of 2^-1126.
   cpp_int capacity=0;
   for(const Atom& atom:model.atoms)
   {
      if(!std::isfinite(atom.capacity) || atom.capacity<=0.0) return std::numeric_limits<double>::infinity();
      int e=0; double m=std::frexp(atom.capacity,&e);
      capacity+=cpp_int(static_cast<long long>(std::ldexp(m,53)))<<(e-53+1126);
   }
   if(!std::isfinite(model.constant.hi())) return std::numeric_limits<double>::infinity();
   cpp_rational exact=cpp_rational(model.constant.hi())+cpp_rational(capacity,cpp_int(3)<<1126);
   double limit=exact.convert_to<double>();
   // Finite capacities can still sum past the binary64 range; a rational cannot hold the infinity that results.
   if(!std::isfinite(limit)) return std::numeric_limits<double>::infinity();
   if(cpp_rational(limit)>exact) limit=std::nextafter(limit,-std::numeric_limits<double>::infinity());
   return latticeBound(model,limit);
}
}
#endif
