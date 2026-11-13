/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
/** @file frustratedcycles_acceptance.hpp
 *  @brief Private outward allowances; the native adapter supplies the witnesses.
 */
#ifndef SCIP_FRUSTRATEDCYCLES_ACCEPTANCE_HPP
#define SCIP_FRUSTRATEDCYCLES_ACCEPTANCE_HPP
#include "scip/frustratedcycles_graph.hpp"

namespace frustratedcycles
{
inline Interval relativeAllowance(double side, double epsilon)
{
   if( !std::isfinite(side) || !std::isfinite(epsilon) || epsilon < 0.0 || epsilon >= 1.0 )
      throw Refusal("unsupported relative tolerance");
   return Interval(epsilon)*Interval(std::max(1.0,std::abs(side)))/(Interval(1.0)-Interval(epsilon));
}

inline Interval andDeviation(double rhoi, double rhoj, double resultant, double rowallowance)
{
   if( rhoi < 0.0 || rhoj < 0.0 || resultant < 0.0 || rowallowance < 0.0 ) throw Refusal("negative AND allowance");
   Interval sum = Interval(rhoi)+Interval(rhoj);
   double rounded = std::max(resultant,(sum+Interval(rowallowance)).hi());
   return Interval(rounded)+sum+Interval(rhoi)*Interval(rhoj);
}

/** Direct Fortet corner bounds; cancellation avoids a rounded-product detour. */
inline Interval andCornerDeviation(double rhoi,double rhoj,double resultant,double rowallowance)
{
   if(rhoi<0 || rhoj<0 || resultant<0 || rowallowance<0) throw Refusal("negative AND allowance");
   return Interval(std::max(resultant,rowallowance))+Interval(std::max(rhoi,rhoj))+Interval(rhoi)*Interval(rhoj);
}

inline Interval factorDeviation(double a, double b, const std::vector<double>& coefficients,
   double factor, const std::vector<double>& partners, double zeroallowance, double oneallowance)
{
   if( !std::isfinite(a) || !std::isfinite(b) || a > 0.0 || b < 0.0 || coefficients.size()!=partners.size()
      || factor < 0.0 || zeroallowance < 0.0 || oneallowance < 0.0 ) throw Refusal("invalid factorized witness");
   Interval sum;
   for( std::size_t i = 0; i < coefficients.size(); ++i )
   {
      if( !std::isfinite(coefficients[i]) || partners[i] < 0.0 ) throw Refusal("invalid factorized coefficient");
      sum = sum+Interval(std::abs(coefficients[i]))*(Interval(1.0)+Interval(partners[i]));
   }
   Interval magnitude(std::max(std::abs(a),std::abs(b)));
   return (magnitude+sum)*Interval(factor)+Interval(std::max(zeroallowance,oneallowance));
}
}
#endif
