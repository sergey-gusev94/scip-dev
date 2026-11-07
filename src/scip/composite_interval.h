/* Certified elementary enclosures for the composite handler. Apache-2.0. */
#ifndef SCIP_COMPOSITE_INTERVAL_H
#define SCIP_COMPOSITE_INTERVAL_H
#include "scip/intervalarith.h"
#include <float.h>
#include <math.h>

typedef struct
{
   double lo, hi;
} CI;
static CI
ci (double l, double u)
{
   CI v = { l, u };
   return v;
}
static CI
cp (double x)
{
   return ci (x, x);
}
static CI
whole (void)
{
   return ci (-INFINITY, INFINITY);
}
static double
down (double x)
{
   return nextafter (x, -INFINITY);
}
static double
up (double x)
{
   return nextafter (x, INFINITY);
}
static int
finiteci (CI x)
{
   return isfinite (x.lo) && isfinite (x.hi) && x.lo <= x.hi;
}
static CI
ca (CI a, CI b)
{
   double l = a.lo + b.lo, u = a.hi + b.hi;
   return isnan (l) || isnan (u) ? whole () : ci (down (l), up (u));
}
static CI
cn (CI a)
{
   return ci (-a.hi, -a.lo);
}
static CI
cs (CI a, CI b)
{
   return ca (a, cn (b));
}
static CI
cm (CI a, CI b)
{
   double v[4] = { a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi }, l = INFINITY, u = -INFINITY;
   int i;
   for (i = 0; i < 4; i++)
   {
      if (isnan (v[i]))
         return whole ();
      if (v[i] < l)
         l = v[i];
      if (v[i] > u)
         u = v[i];
   }
   return ci (down (l), up (u));
}
static CI
cr (CI a)
{
   if (a.lo < 0 && a.hi > 0)
      return whole ();
   if (a.lo == 0 && a.hi == 0)
      return whole ();
   if (a.lo == 0)
      return ci (down (1 / a.hi), INFINITY);
   if (a.hi == 0)
      return ci (-INFINITY, up (1 / a.lo));
   return ci (down (1 / a.hi), up (1 / a.lo));
}
static CI
cd (CI a, CI b)
{
   return cm (a, cr (b));
}
/* |t| <= 1/8. Taylor degree 20 has absolute remainder < 2^-120:
 * exp(|t|)<=2 and 2*(1/8)^21/21! < 2^-120. Squaring encloses exp(x).
 * No libm exp or assumption on its error is used. */
static CI
cexppt (double x)
{
   CI z, t, s;
   int e, k, j;
   if (isnan (x))
      return whole ();
   if (x <= -1024)
      return ci (0, DBL_MIN); /* e>2 implies exp(-1024)<2^-1024. */
   if (x >= 1024)
      return ci (DBL_MAX, INFINITY);
   if (x == 0)
      return cp (1);
   (void)frexp (fabs (x), &e);
   k = e + 3;
   if (k < 0)
      k = 0;
   z = cp (ldexp (x, -k));
   t = cp (1);
   s = cp (1);
   for (j = 1; j <= 20; j++)
   {
      t = cd (cm (t, z), cp ((double)j));
      s = ca (s, t);
   }
   s = ca (s, ci (-0x1p-120, 0x1p-120));
   for (j = 0; j < k; j++)
      s = cm (s, s);
   if (s.lo < 0)
      s.lo = 0;
   return s;
}
static CI
ce (CI a)
{
   return ci (cexppt (a.lo).lo, cexppt (a.hi).hi);
}
/* log(m)=2 sum_{j=0}^{39} u^(2j+1)/(2j+1) + R,
 * u=(m-1)/(m+1), 1<=m<=2. The positive tail is <2^-120. */
static CI
clogseries (double m)
{
   CI u = cd (cs (cp (m), cp (1)), ca (cp (m), cp (1))), u2 = cm (u, u), t = u, s = u;
   int j;
   for (j = 1; j < 40; j++)
   {
      t = cm (t, u2);
      s = ca (s, cd (t, cp ((double)(2 * j + 1))));
   }
   return ca (cm (cp (2), s), ci (0, 0x1p-120));
}
static CI
clogpt (double x)
{
   double m;
   int e;
   CI a;
   if (x <= 0 || isnan (x))
      return whole ();
   if (isinf (x))
      return ci (DBL_MAX, INFINITY);
   if (x == 1)
      return cp (0);
   m = frexp (x, &e) * 2;
   e--;
   a = m == 1 ? cp (0) : clogseries (m);
   return ca (a, cm (cp ((double)e), clogseries (2)));
}
static CI
cl (CI a)
{
   if (a.hi <= 0)
      return ci (INFINITY, -INFINITY);
   return ci (a.lo <= 0 ? -INFINITY : clogpt (a.lo).lo, clogpt (a.hi).hi);
}
/* sqrt is only a proposal. Outward products verify both endpoints, so no
 * accuracy assumption about libm sqrt enters the certificate. */
static CI
csqrtpt (double x)
{
   double z, l, u;
   int j;
   CI a, b;
   if (x == 0)
      return cp (0);
   z = sqrt (x);
   if (!isfinite (z) || z < 0)
      return whole ();
   l = down (z);
   u = up (z);
   for (j = 0; j < 16; j++)
   {
      a = cm (cp (l), cp (l));
      b = cm (cp (u), cp (u));
      if (a.hi <= x && b.lo >= x)
         return ci (fmax (0, l), u);
      if (a.hi > x)
         l = down (l);
      if (b.lo < x)
         u = up (u);
   }
   return ce (cm (cp (.5), clogpt (x)));
}
static CI
cintpt (double x, int p)
{
   CI a = cp (x), r = cp (1);
   while (p)
   {
      if (p & 1)
         r = cm (r, a);
      p >>= 1;
      if (p)
         a = cm (a, a);
   }
   return r;
}
static CI
cw (CI a, double p)
{
   CI l, u, v;
   int n;
   if (a.lo > a.hi)
      return a;
   if (p == 0)
      return cp (1);
   if (p == floor (p) && fabs (p) > 64)
      return whole ();
   if (p == floor (p) && fabs (p) <= 64)
   {
      n = (int)fabs (p);
      l = cintpt (a.lo, n);
      u = cintpt (a.hi, n);
      if (n & 1)
         v = ci (l.lo, u.hi);
      else
         v = ci (a.lo <= 0 && a.hi >= 0 ? 0 : fmin (l.lo, u.lo), fmax (l.hi, u.hi));
      return p < 0 ? cr (v) : v;
   }
   if (a.hi < 0)
      return ci (INFINITY, -INFINITY);
   if (a.lo < 0)
      a.lo = 0;
   if (p == .5)
      return ci (csqrtpt (a.lo).lo, csqrtpt (a.hi).hi);
   if (p > 0)
   {
      l = a.lo == 0 ? cp (0) : ce (cm (cp (p), clogpt (a.lo)));
      u = ce (cm (cp (p), clogpt (a.hi)));
   }
   else
   {
      l = ce (cm (cp (p), clogpt (a.hi)));
      u = a.lo == 0 ? ci (INFINITY, INFINITY) : ce (cm (cp (p), clogpt (a.lo)));
   }
   return ci (l.lo, u.hi);
}
static int
representableci (CI v)
{
   return !isnan (v.lo) && !isnan (v.hi) && v.lo < SCIP_INTERVAL_INFINITY
          && v.hi > -SCIP_INTERVAL_INFINITY;
}
static SCIP_INTERVAL
convert (CI v)
{
   SCIP_INTERVAL r;
   /* A finite endpoint beyond the interval sentinel is not representable by
    * native interval routines. Refuse rather than return reversed endpoints. */
   if (!representableci (v))
   {
      SCIPintervalSetEntire (SCIP_INTERVAL_INFINITY, &r);
      return r;
   }
   r.inf = fmax (-SCIP_INTERVAL_INFINITY, v.lo);
   r.sup = fmin (SCIP_INTERVAL_INFINITY, v.hi);
   return r;
}
#endif
