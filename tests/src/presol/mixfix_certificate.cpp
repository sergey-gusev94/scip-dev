/* Standalone: c++ -std=c++14 -I src -I <boost> this-file -o test && ./test */
#include "scip/mixfix_certificate.hpp"
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <cassert>
#include <iostream>
using namespace mixfix;
static Row row(Poly terms, bool equality, Q side = 0) {
   Row r;
   r.terms = terms;
   r.hasupper = true;
   r.upper = side;
   r.haslower = equality;
   r.lower = side;
   r.error = Q(1) / 10000;
   return r;
}
static Problem toy(bool mismatch, bool matchingfirst) {
   // f, S, x, y, z, inventory
   Problem p;
   p.lower.assign(6, 0);
   p.upper.assign(6, 1);
   p.boxlower.assign(6, -Q(1) / 5000);
   p.boxupper.assign(6, 1 + Q(1) / 5000);
   p.binary = {3, 4};
   p.delta = Q(1) / 100000;
   p.rows.push_back(row({{{1}, 1}, {{0}, -1}}, true));
   p.rows.push_back(row({{{1, 2}, 1}, {{0}, -Q(3) / 10}}, true));
   Row chosen = row({{{1}, 1}, {{3}, -1}}, false), specified = row({{{1}, 1}, {{4}, -20000}}, false);
   if (mismatch) {
      p.rows.push_back(matchingfirst ? specified : chosen);
      p.rows.push_back(matchingfirst ? chosen : specified);
   } else
      p.rows.push_back(row({{{1}, 1}, {{4}, -1}}, false));
   p.rows.push_back(row({{{2}, 1}, {{4}, Q(4) / 5}}, false, 1));
   return p;
}
int main() {
   int checks = 0;
   {
      Problem p = toy(true, false);
      Budget b;
      auto c = Certifier(p, b).run();
      assert(c.caps.empty());
      ++checks;
   }
   {
      Problem p = toy(true, true);
      Budget b;
      auto c = Certifier(p, b).run();
      assert(c.caps.count(1));
      assert(c.caps[1] >= Q(1) / 100);
      checks += 2;
   }
   {
      Problem p = toy(false, false);
      Budget b;
      auto c = Certifier(p, b).run();
      assert(c.caps[1] >= Q(1) / 1000000);
      assert(c.caps[1] < 1);
      checks += 2;
   }
   {
      Problem p = toy(false, false);
      p.rows.push_back(row({{{5}, 1}, {{1}, -1}}, true, -Q(1) / 10));
      Budget b;
      auto c = Certifier(p, b).run();
      assert(c.infeasible);
      assert(c.demand > c.capacity);
      checks += 2;
   }
   {
      Problem p = toy(false, false);
      p.rows.push_back(row({{{5}, 1}, {{1}, -1}, {{0}, -1}}, true, -Q(1) / 10));
      Budget b;
      auto c = Certifier(p, b).run();
      assert(!c.infeasible);
      ++checks;
   }
   {
      Problem p = toy(false, false);
      Budget b;
      b.remaining = 0;
      bool refused = false;
      try {
         Certifier(p, b).run();
      } catch (const Refusal &) {
         refused = true;
      }
      assert(refused);
      ++checks;
   }
   {
      Problem p = toy(false, false);
      p.lower[2] = -1;
      p.boxlower[2] = -1 - Q(1) / 5000;
      p.rows[1].terms[{0}] = Q(3) / 10;
      p.rows.back().terms[{2}] = -1;
      Budget b;
      auto c = Certifier(p, b).run();
      assert(c.caps.count(1));
      ++checks;
   }
   {
      Problem p = toy(false, false);
      p.rows[1].terms.erase(Term{0});
      Budget b;
      auto c = Certifier(p, b).run();
      assert(c.caps.empty());
      ++checks;
   }
   std::cout << checks << " mixing certificate assertions passed\n";
}

namespace mixfix {
// A peer keeps proof internals out of the installed API while testing their
// numerical contracts independently of the recognizer's fixture choices.
struct CertificateChecks {
   static Problem fixture() {
      Problem p;
      p.lower.assign(5,0);p.upper.assign(5,10);
      p.boxlower.assign(5,-Q(1)/100);p.boxupper.assign(5,100);
      p.binary={4};p.delta=Q(1)/1000;
      for(int j=1;j<=3;++j){Row r;r.haslower=r.hasupper=true;r.lower=r.upper=0;r.error=Q(j)/1000;p.rows.push_back(r);}
      return p;
   }
   static void run() {
      Problem p=fixture();Budget b;Certifier c(p,b);
      Record r;r.quality=0;r.stock=1;r.stockcoef=1;r.mass=0;r.volume=1;r.scale=2;r.beta=Q(1)/100;
      c.records={r};c.byquality[0]={0};c.gates[1]={4,2,7,3};
      assert(c.off(1)==Q(8)/1000);
      assert(c.deficit(0,Q(1)/2,1)==Q(81)/10000);
      Group g;g.factor=Q(3)/4;g.gamma=Q(1)/5;
      c.records[0].groups={g};c.deficits.clear();
      assert(c.deficit(0,Q(1)/2,1)==Q(581)/10000);
      // Upstream composition includes eta from both witness and signed slack.
      Record parent=r;parent.quality=2;parent.stock=3;parent.scale=1;parent.beta=0;parent.witnesses[3]={2,Q(3)/100};
      c.records.push_back(parent);c.byquality[2]={1};
      g.source=2;g.factor=1;g.gamma=0;g.members={{3,1},{2,-1}};
      c.records[0].groups={g};c.deficits.clear();
      assert(c.deficit(0,Q(1)/2,1)==Q(325)/10000);
      // Closed one-record network: internal stock cancels, external sink remains.
      c.records.resize(1);c.byquality.erase(2);
      g.source=0;g.factor=1;g.gamma=Q(1)/100;g.members={{1,1},{3,-1}};
      c.records[0].groups={g};c.gates[3]=c.gates[1];
      Row inventory;inventory.haslower=inventory.hasupper=true;inventory.lower=inventory.upper=-10;
      inventory.error=Q(1)/100;inventory.terms={{{2},1},{{3},-1}};p.rows.push_back(inventory);
      std::vector<Certifier::Target> targets={{0,3,1,Q(1)/2,Q(1)/5}};
      Result net;c.networks(targets,net);
      assert(net.infeasible && net.capacity==Q(10133)/3000+Q(8)/1000 && net.demand==Q(998)/100);
      assert(net.audit.find("inventory row=")!=std::string::npos);
      for(int change=0;change<3;++change){
         c.records[0].groups={g};
         if(change==0){Group boundary;boundary.factor=Q(499)/1000;c.records[0].groups.push_back(boundary);}
         if(change==1)c.records[0].groups[0].factor=2;
         if(change==2)c.records[0].groups[0].members[1]=2;
         Result refused;c.networks(targets,refused);assert(!refused.infeasible);
      }
      bool valid=true;c.inventory({1,3},{},valid);assert(!valid);
      // Independent cap denominator: both spec terms must be paid before division.
      {
         auto model=::toy(false,false);Budget capwork;auto cap=Certifier(model,capwork).run();
         Q radius=Q(3)/10+Q(1)/5000;
         Q d=Q(1)/10000+Q(3)/10/10000+radius/5000;
         Q top=Q(1)/5+Q(4)/5/100000+Q(1)/10000;
         assert(cap.caps.at(1)==d/(Q(3)/10-top));
         model.lower[1]=-1;Budget negwork;assert(Certifier(model,negwork).run().records==0);
      }
      // Gamma is the maximum of two distinct branch certificates.
      {
         auto model=fixture();model.lower.assign(8,0);model.upper.assign(8,1);
         model.boxlower.assign(8,-Q(1)/100);model.boxupper.assign(8,1+Q(1)/100);model.binary={5,6,7};
         model.rows={::row({{{3},1},{{0},-1},{{1},1},{{2},-1}},true),
                     ::row({{{3,4},1},{{0},-Q(9)/10},{{1},Q(9)/10},{{2},-Q(1)/2}},true),
                     ::row({{{1},1},{{7},-1}},false),::row({{{2},1},{{5},-1}},false),
                     ::row({{{5},1},{{7},1}},false,1)};
         model.rows[0].error=Q(2)/1000;model.rows[2].error=Q(3)/1000;model.rows[3].error=Q(3)/100;
         Budget w;Certifier gamma(model,w);gamma.index();Record rec;
         assert(gamma.match(1,4,3,1,1,0,rec));
         bool found=false;for(const auto &group:rec.groups)if(group.members.count(1)){assert(group.gamma==Q(43)/1000);found=true;}assert(found);
         model.rows[2].error=Q(1)/10;Record rec2;assert(gamma.match(1,4,3,1,1,0,rec2));
         for(const auto &group:rec2.groups)if(group.members.count(1))assert(group.gamma==Q(111)/1000);
         model.rows.pop_back();Budget missing;Certifier noPack(model,missing);noPack.index();Record rejected;assert(!noPack.match(1,4,3,1,1,0,rejected));
         // Constant receipt in a different group cannot accompany negative carry.
         model.rows[0].lower=model.rows[0].upper=1;model.rows[1].lower=model.rows[1].upper=Q(1)/2;
         model.rows[0].terms.erase({2});model.rows[1].terms.erase({2});
         Budget fixed;Certifier fixedReceipt(model,fixed);fixedReceipt.index();Record bad;assert(!fixedReceipt.match(1,4,3,1,1,0,bad));
      }
      // Negative witnesses pay the other negative members' bound slack.
      {
         auto model=fixture();model.rows.clear();Budget w;Certifier c2(model,w);
         Record rec=r;rec.witnesses={{1,{1,0}}};Group carry;carry.source=0;carry.factor=1;carry.gamma=Q(1)/10;carry.members={{1,1},{2,-1},{3,-1}};rec.groups={carry};c2.records={rec};
         c2.recognize();assert(c2.records[0].witnesses.at(2).second==Q(11)/100);
      }
      // A dense unsuccessful join must spend its work before copying the row.
      Problem dense=fixture();
      dense.lower.assign(1502,0);dense.upper.assign(1502,1);
      dense.boxlower=dense.lower;dense.boxupper=dense.upper;
      dense.rows.resize(2);dense.rows[0].terms={{{0,1},1},{{2},-Q(3)/10}};
      for(int j=0;j<1500;++j)dense.rows[1].terms[{j}]=1;
      Budget small;small.remaining=100;Certifier scan(dense,small);Record candidate;
      bool refused=false;try{scan.match(0,0,1,1,1,1,candidate);}catch(const Refusal& reason){refused=std::string(reason.what())=="work limit";}
      assert(refused);
      // Bounded inputs must not accumulate an unchecked large denominator.
      {
         Budget limit;Q total=Q(1)/((I(1)<<4095)-1);
         bool refused=false;try{limit.add(total,Q(1)/((I(1)<<4095)-3));}
         catch(const Refusal& reason){refused=std::string(reason.what())=="rational operand limit";}
         assert(refused);
      }
      // Exactness must survive the stub rational build profile and binary64 loss.
      Q a(I(1)<<100);assert((a+1)-a==1);assert(Q(1)/3+Q(1)/3+Q(1)/3==1);
   }
};
}
struct RunCertificateChecks { RunCertificateChecks(){mixfix::CertificateChecks::run();} } runCertificateChecks;
