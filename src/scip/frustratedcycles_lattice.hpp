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
}
#endif
