#undef NDEBUG
#include "scip/onoffhull_math.hpp"
#include <boost/multiprecision/cpp_dec_float.hpp>
#include <cassert>
#include <limits>
#include <type_traits>
using namespace onoffhull;
static std::pair<std::string, size_t> wide_log_sum(int atoms)
{
   Work work;
   work.deadline = std::chrono::steady_clock::now() + std::chrono::seconds(10);
   Algebra alg(0, Q(1, 2), Q(1, 2), &work);
   Form accumulated(&work);
   std::string reason = "complete";
   try
   {
      for (int i = 0; i < atoms; ++i)
      {
         work.charge(alg.t.size());
         Poly argument = alg.t;
         add(argument, variable(i + 1), 1, &work);
         Form term(&work);
         addlog(term, {std::move(argument), 1}, {constant(1), 0}, alg);
         sum(accumulated, term, alg);
         assert(accumulated.logs.size() <= MAX_TERMS);
      }
   }
   catch (const Refusal &e)
   {
      reason = e.what();
   }
   assert(reason != "wall-backstop");
   assert(work.visits <= CALLBACK_WORK);
   if (atoms > static_cast<int>(MAX_TERMS))
   {
      assert(reason == "log-size");
      assert(accumulated.logs.size() == MAX_TERMS);
   }
   else
   {
      assert(reason == "complete");
      assert(accumulated.logs.size() == static_cast<size_t>(atoms));
   }
   return {reason, work.visits};
}
int main()
{
   {
      double side = 0x1.a86547aca8990p+0, point = 0x1.a865637cd7c00p+0;
      Q tau = exact(1e-6), b = exact(side), x = exact(point);
      assert((point - side) / point <= 1e-6);
      assert(x > b / (1 - tau)); // bare real-arithmetic lemma misses this native endpoint
      assert(x <= b * (1 + boundtheta(tau)));
      assert(absolutethreshold(tau) > tau);
   }
   {
      // The native product underflows on the first operand and stays zero,
      // while later factors amplify its lost value. Pay eta before each step.
      Q value = Q(1, Z(1) << 1074), error = 0;
      Q small = Q(1, Z(1) << 20), large = Q(Z(1) << 65);
      error = producterror(value, error, small, 0, value * small);
      value *= small;
      for (int i = 0; i < 5; ++i)
      {
         error = producterror(value, error, large, 0, value * large);
         value *= large;
      }
      assert(error >= value && value == Q(1, Z(1) << 769));
      assert(sumerror(0, 0, 0) >= Q(1, Z(1) << 1074));
   }
#if defined(__x86_64__) && !defined(__FAST_MATH__)
   {
      unsigned int csr = _mm_getcsr();
      int rounding = std::fegetround();
      _mm_setcsr(csr & ~0x8040u);
      assert(std::fesetround(FE_TONEAREST) == 0);
      assert(floatingenvironment());
      _mm_setcsr(_mm_getcsr() | 0x8000u);
      assert(!floatingenvironment());
      _mm_setcsr((_mm_getcsr() & ~0x8000u) | 0x0040u);
      assert(!floatingenvironment());
      _mm_setcsr(_mm_getcsr() & ~0x8040u);
      assert(std::fesetround(FE_UPWARD) == 0);
      assert(!floatingenvironment());
      assert(std::fesetround(rounding) == 0);
      _mm_setcsr(csr);
   }
#endif
   // An accumulated Form cannot silently copy its growing log map again.
   static_assert(!std::is_copy_constructible<Form>::value, "Form must be move-only");
   static_assert(!std::is_copy_assignable<Form>::value, "Form must be move-only");
   assert(wide_log_sum(512).first == "complete");
   assert(wide_log_sum(6000) == wide_log_sum(6000));
   assert(wide_log_sum(1024) == wide_log_sum(6000));
   {
      Work work;
      Algebra alg(0, Q(1, 2), Q(1, 2), &work);
      Form form(&work);
      addlog(form, {variable(1), 1}, {constant(1), 0}, alg);
      size_t visits = work.visits;
      work.limit = visits;
      try { form.logs.find({variable(2), 1}); assert(false); }
      catch (const Refusal &e) { assert(std::string(e.what()) == "work-limit"); }
      assert(work.visits == visits && work.exhausted && form.logs.size() == 1);
   }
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
