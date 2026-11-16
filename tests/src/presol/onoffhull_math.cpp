#undef NDEBUG
#include "scip/onoffhull_math.hpp"
#include <boost/multiprecision/cpp_dec_float.hpp>
#include <cassert>
#include <limits>
using namespace onoffhull;
int main()
{
   {
      Work work;
      work.limit = 3;
      Poly a = mul(variable(1), variable(2), &work);
      assert(work.visits == 1);
      add(a, variable(3), 1, &work);
      assert(work.visits == 2);
      try { mul(a, a, &work); assert(false); }
      catch (const Refusal &e) { assert(std::string(e.what()) == "work-limit"); }
      assert(work.exhausted && work.visits == 2);
   }
   assert(exact(0.1) * 10 != 1);
   assert(exact(std::numeric_limits<double>::denorm_min()) == Q(1) / (Z(1) << 1074));
   Algebra a(0, exact(0.001), exact(0.999));
   Poly p = mul(a.t, mul(variable(1), variable(1)));
   RF r = a.reduce({p, 2});
   assert(r.power == 1 && r.num == mul(variable(1), variable(1)));
   auto qr = divide(p, 0, a.alpha, a.beta);
   assert(qr.second.empty());
   Poly rebuilt = mul(qr.first, a.t);
   add(rebuilt, qr.second);
   assert(rebuilt == p);
   for (int i = -100; i <= 100; ++i)
   {
      Q x = Q(128 + i) / 128;
      Interval b = logarithm(x);
      assert(b.lo <= b.hi);
      using R = boost::multiprecision::cpp_dec_float_100;
      auto dec = [](const Q &q) { return numerator(q).convert_to<R>() / denominator(q).convert_to<R>(); };
      R value = log(dec(x));
      assert(dec(b.lo) <= value + R("1e-90"));
      assert(dec(b.hi) >= value - R("1e-90"));
   }
   assert(logarithm(1).lo == 0);
   Q tau = exact(1e-6), v = Q(1, 4), t = 1, z = v * v - tau / 2;
   // A natively accepted epigraph point (residual tau/2) survives a plain T
   // tangent only when the source tolerance is paid on the generated side.
   Q tangent = 2 * v * v - v * v * t - z;
   assert(tangent > 0 && tangent <= tau);
   assert(exact(down(Q(1, 3))) <= Q(1, 3));
   assert(exact(up(Q(1, 3))) >= Q(1, 3));
}
