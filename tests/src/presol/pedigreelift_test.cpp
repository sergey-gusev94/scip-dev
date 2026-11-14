/* Standalone: c++ -std=c++14 -I src tests/src/presol/pedigreelift_test.cpp -o
 * ... */
#include "scip/pedigreelift.hpp"
#undef NDEBUG
#include <cassert>
#include <iostream>
#include <random>
#include <numeric>
using namespace pedigreelift;
static std::map<Pair, Q> family() {
  return {{{0, 0}, Q(1)},
          {{1, 1}, Q(1)},
          {{2, 2}, Q(1)},
          {{0, 2}, Q(1)},
          {{1, 2}, Q(1)}};
}
static bool refuses(std::map<Pair, Q> p, Q b, Q e = Q(1, 1000000)) {
  try {
    Budget w(10);
    certify(p, {true, true, true}, b, e, e, Q(0), w);
    return false;
  } catch (const Refuse &) {
    return true;
  }
}

// Independently build the Gram matrix from parent columns, then permute it.
// Exhaustive small cases exercise all facets, definitions and tolerance
// extensions; large cases check the complete envelope and linear output size.
static void randomized() {
  std::mt19937 gen(73129);
  long accepted = 0, binary = 0, near = 0;
  for (int trial = 0; trial < 300; ++trial) {
    int nf = 4, nc = 1 + gen() % 4, n = nf + nc;
    std::vector<int> order(n);
    std::iota(order.begin(), order.end(), 0);
    std::shuffle(order.begin(), order.end(), gen);
    Q scale = trial % 3 == 0 ? Q(3, 7) : (trial % 3 == 1 ? Q(1, 2) : Q(1));
    std::map<Pair, Q> poly;
    // Founder 3 has no children; children share one or both parents.
    std::vector<std::vector<int>> col(n, std::vector<int>(nf));
    for (int f = 0; f < nf; ++f) col[f][f] = 2;
    for (int c = nf; c < n; ++c) col[c][0] = col[c][1 + gen()%2] = 1;
    for (int i = 0; i < n; ++i)
      for (int j = i; j < n; ++j) {
        int gram = i == j && i >= nf ? 2 : 0;
        for (int f = 0; f < nf; ++f) gram += col[i][f] * col[j][f];
        if (gram) poly[pair(order[i], order[j])] = scale * Q(gram, i == j ? 4 : 2);
      }
    std::vector<bool> sel(n, true);
    if (trial % 2) sel[order[0]] = false; // fixed-zero founder
    if (trial % 3) sel[order[n-1]] = false; // fixed-zero child
    Q e(1, 1000000), b = Q((gen() % 60), 4) - Q(1, 10);
    if (trial % 13 == 0) b = -Q(1, 4);
    Q rhs = b * scale;
    if (trial % 7 == 0) poly[pair(order[0],order[1])] = scale / 8;
    Lift l;
    try { Budget w(10); l = certify(poly, sel, rhs, e, e, 0, w); }
    catch (const Refuse &) { continue; }
    ++accepted;
    for (int mask = 0; mask < (1 << n); ++mask) {
      std::vector<Q> x(n);
      bool admissible = true;
      for (int i = 0; i < n; ++i) {
        x[i] = (mask >> i) & 1;
        if (!sel[i] && x[i] != 0) admissible = false;
      }
      if (!admissible) continue;
      Q q = 0;
      for (auto v : poly) q += v.second * x[v.first.first] * x[v.first.second];
      for (int perturb = 0; perturb < 4; ++perturb) {
        auto y = x; Q qy = 0;
        if (perturb) for (auto &v : y) v += Q(int(gen()%3)-1)*e;
        for (auto v : poly) qy += v.second * y[v.first.first] * y[v.first.second];
        y.resize(n+l.lo.size());
        for (auto count : l.counts) {
          Q sum=0; for (int c:count.second) sum+=y[c];
          y[count.first]=sum/2;
          assert(rational(l.lo[count.first-n]) <= -Q(count.second.size())*e/2);
          assert(rational(l.hi[count.first-n]) >= Q(count.second.size())*(1+e)/2);
        }
        for (int j = 0; j < (int)l.lo.size(); ++j) {
          if (l.counts.count(n+j)) continue;
          bool first = true; Q best;
          for (size_t r = 0; r+1 < l.rows.size(); ++r) {
            auto &row=l.rows[r]; if (!row.a.count(n+j)) continue;
            Q value = -Q(row.side);
            for (auto a : row.a) if (a.first != n+j) value += a.second*y[a.first];
            if (first || value > best) best=value;
            first=false;
          }
          assert(!first);
          y[n+j]=best;
          assert(rational(l.lo[j]) <= best && best <= rational(l.hi[j]));
        }
        Q value=0;
        for (auto a:l.rows.back().a) value+=a.second*y[a.first];
        if (!perturb) {
          ++binary; assert(value == 4*q/scale);
          assert((value <= l.side) == (q <= rhs));
        } else if (qy <= rhs+e) {
          ++near; assert(value <= l.side);
          for (size_t r=0;r+1<l.rows.size();++r) {
            Q activity=0; for(auto a:l.rows[r].a) activity+=a.second*y[a.first];
            assert(activity<=l.rows[r].side);
            if (l.rows[r].equality) assert(activity==l.rows[r].side);
          }
        }
      }
    }
    for (size_t r=0;r<l.rows.size();++r) {
      int largest=1, exponent;
      for (auto a:l.rows[r].a) largest=std::max(largest,std::abs(a.second));
      std::frexp(double(largest), &exponent); double factor=std::ldexp(1.,-exponent);
      for (auto a:l.rows[r].a) assert(rational(a.second*factor)==a.second*rational(factor));
      Q side=(r+1==l.rows.size()?l.side:Q(l.rows[r].side))*rational(factor);
      assert(rational(upper(side)) >= side);
    }
  }
  assert(accepted > 200 && binary > 3000 && near > 1000);
  std::cout << "random exact certificates=" << accepted << " binary=" << binary << " tolerance=" << near << "\n";
}
static void exactGuardThreshold() {
  auto poly = family();
  Q lambda(3, 2), e(1, 1024), tau(3, 131072), beta(5, 2097152);
  for (auto &term : poly) term.second *= lambda;
  // 4A/lambda has column sums (6,6,8). Founder 1 is fixed zero:
  // selected-column mass is 14, whereas the full mass is 20.
  Q R = 28 * e + 20 * e * e + Q(8, 3) * (tau + beta);
  Q gap = Q(1, Int(1) << 60);
  for (bool strictRoom : {false, true}) {
    Q margin = R + (strictRoom ? gap : Q(0));
    Q b = (2 - margin) / 4; // 0 < 2b < 1, hence B = 0 exactly.
    assert(0 < 2*b && 2*b < 1);
    bool accepted = false;
    try {
      Budget work(10);
      auto lift = certify(poly, {true,false,true}, lambda*b, e, tau, beta, work);
      accepted = true;
      assert(lift.side == lift.delta);
    } catch (const Refuse &) {}
    assert(accepted == strictRoom);
  }
  std::cout << "exact R threshold: equality refused, 2^-60 room accepted\n";
}
static Q epigraphMinimum(const Lift &l, const std::vector<Q> &x, int col) {
  bool first = true; Q best;
  for (auto &row : l.rows) {
    auto it=row.a.find(col);
    if (it==row.a.end() || it->second!=-1) continue;
    Q value=-row.side;
    for(auto a:row.a) if(a.first!=col) value+=a.second*x[a.first];
    if(first || value>best) best=value;
    first=false;
  }
  assert(!first);return best;
}
static void strengthContracts() {
  std::map<Pair,Q> poly={{{0,0},1},{{1,1},1},{{2,2},1},{{3,3},1},
    {{0,2},1},{{1,2},1},{{0,3},1},{{1,3},1},{{2,3},1}};
  Budget work(10);Q e(1,1000000);
  auto l=certify(poly,{true,true,true,true},10,e,e,0,work);
  // At this fractional hull point, the t=k=2 middle facet is essential.
  std::vector<Q> x={Q(2,3),0,1,0,Q(1,2),0,Q(1,2),0};
  assert(epigraphMinimum(l,x,5)==Q(17,3));
  // Lowering a count while satisfying every facet must violate a definition.
  x[0]=0;x[4]-=Q(1,4);
  x[5]=epigraphMinimum(l,x,5);x[7]=epigraphMinimum(l,x,7);
  int violations=0;
  for(size_t j=0;j<l.rows.size();++j){
    Q activity=0;for(auto a:l.rows[j].a)activity+=a.second*x[a.first];
    if(activity>(j+1==l.rows.size()?l.side:l.rows[j].side) ||
       (l.rows[j].equality && activity<l.rows[j].side))++violations;
  }
  assert(violations==1);
  Q step(1,Int(1)<<60);
  assert(budgetSide(6,2-step)==8-step);
  for(Q d:{Q(2),2+step}){
    bool refused=false;try{budgetSide(6,d);}catch(const Refuse &){refused=true;}
    assert(refused);
  }
  std::cout << "count lower definition, last middle facet and Delta threshold passed\n";
}
int main() {
  exactGuardThreshold();
  strengthContracts();
  randomized();
  try { rational(INFINITY); assert(false); } catch (const Refuse &) {}
  try { rational(-INFINITY); assert(false); } catch (const Refuse &) {}
  Q e(1, 1000000);
  Budget w(10);
  auto l = certify(family(), {true, true, true}, Q(1), e, e, Q(0), w);
  assert(l.delta == 28 * e);
  for (int bits = 0; bits < 8; ++bits) {
    std::vector<Q> x(5);
    for (int i = 0; i < 3; ++i)
      x[i] = (bits >> i) & 1;
    for (int f = 0; f < 2; ++f) {
      Q best = -100;
      for (auto &r : l.rows)
        if (r.a.count(f + 3) && r.a.at(f + 3) == -1) {
          Q v = -r.side;
          for (auto a : r.a)
            if (a.first != f + 3)
              v += a.second * x[a.first];
          best = std::max(best, v);
        }
      x[f + 3] = best;
    }
    Q value = 0;
    for (auto a : l.rows.back().a)
      value += a.second * x[a.first];
    Q q = 0;
    for (auto a : family())
      q += a.second * x[a.first.first] * x[a.first.second];
    assert(value == 4 * q);
    assert((value <= l.side) == (q <= 1));
  }
  std::vector<Q> y{1 + e, -e, 0, 4 + 8 * e, -4 * e};
  for (size_t i = 0; i < l.rows.size(); ++i) {
    Q v = 0;
    for (auto a : l.rows[i].a)
      v += a.second * y[a.first];
    assert(v <= (i + 1 == l.rows.size() ? l.side : Q(l.rows[i].side)));
  }
  // Dense families have O(k) linking entries and constant-size facets.
  for (int k : {8, 32, 147}) {
    std::map<Pair, Q> poly;
    for (int i=0;i<k+2;++i) poly[{i,i}]=1;
    for (int i=2;i<k+2;++i) {
      poly[{0,i}]=poly[{1,i}]=1;
      for(int j=i+1;j<k+2;++j) poly[{i,j}]=1;
    }
    Budget b(10);
    auto lift=certify(poly,std::vector<bool>(k+2,true),Q(k*k+10),e,e,0,b);
    assert(lift.counts.size()==2);
    long nnz=0;for(auto &r:lift.rows)nnz+=r.a.size();
    assert(nnz < 20*k+50);
    for(int count=0;count<=k;++count)for(int founder=0;founder<=1;++founder){
      Q envelope=-1;
      for(auto &row:lift.rows)if(row.a.count(k+3)&&row.a.at(k+3)==-1){
        Q v=-row.side;
        if(row.a.count(0))v+=row.a.at(0)*founder;
        if(row.a.count(k+2))v+=row.a.at(k+2)*Q(count,2);
        envelope=std::max(envelope,v);
      }
      assert(envelope==Q((2*founder+count)*(2*founder+count)));
      assert(rational(lift.lo[1])<=envelope&&envelope<=rational(lift.hi[1]));
    }
  }
  assert(refuses(family(), Q(1) - Q(1, 100000000000LL)));
  auto p = family();
  p[{0, 1}] = Q(1, 100);
  assert(refuses(p, Q(1)));
  p = family();
  p[{1, 1}] = 2;
  assert(refuses(p, Q(1)));
  p = family();
  p[{0, 1}] = 1;
  assert(refuses(p, Q(1))); // quarter grid alone is not a certificate
  assert(refuses(family(), Q(1), Q(1, 10)));
  assert(upper(Q(1, 10)) >= 0.1);
  assert(rational(upper(Q(1, 10))) >= Q(1, 10));
  try {
    Budget z(0);
    certify(family(), {true, true, true}, 1, e, e, 0, z);
    assert(false);
  } catch (const Refuse &) {
  }
  std::cout << "pedigreelift certificate and numerical tests passed\n";
}
