// Standalone tests and full-set census using the production recognizer.
// Build: see tests/packingfloors/README.md.
#include "scip/event_packingfloors.cpp"
#include "scip/scipdefplugins.h"
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>

// Generate placements first, then derive valid premises from them. Greedy
// horizontal compaction puts several pairs at their separation limit, while
// mixed classes, negative margins and fixed boxes exercise different bounds.
static void placementChecks()
{
   std::mt19937_64 random(54891);
   auto sample = [&]() { return std::generate_canonical<double, 53>(random); };
   for(int trial = 0; trial < 2400; ++trial)
   {
      int n = 3 + trial % 5;
      std::vector<double> margins(n), x(n), y(n);
      std::vector<I> xb(n), yb(n);
      std::vector<std::vector<double>> sep(n, std::vector<double>(n));
      for(int i = 0; i < n; ++i)
      {
         margins[i] = trial % 3 == 0 ? .5 : (trial % 3 == 1 ? .25 + .25 * (i % 2) : sample() - .2);
         y[i] = 1 + margins[i] + 1.5 * sample();
         x[i] = 1 + margins[i];
         for(int j = 0; j < i; ++j)
         {
            double d = trial % 3 == 2 ? 2 * sample() : std::abs(margins[i] + margins[j]);
            sep[i][j] = sep[j][i] = d * d;
            double dy = y[i] - y[j];
            x[i] = std::max(x[i], x[j] + std::sqrt(std::max(0., d * d - dy * dy)) + 1e-12);
         }
         bool fixed = (trial + i) % 7 == 0;
         xb[i] = I(fixed ? x[i] : 1 + margins[i], fixed ? x[i] : x[i] + .1);
         yb[i] = I(fixed ? y[i] : 1 + margins[i], fixed ? y[i] : y[i] + .1);
      }
      double X = -inf, Y = -inf, a = inf, b = inf;
      for(int i = 0; i < n; ++i)
      {
         X = std::max(X, x[i] + margins[i]);
         Y = std::max(Y, y[i] + margins[i]);
         a = std::min(a, xb[i].l - margins[i]);
         b = std::min(b, yb[i].l - margins[i]);
      }
      Budget budget(2000000);
      Geometry geometry(margins, sep, xb, yb, a, b, budget);
      assert(geometry.requirement(Y) <= X + 1e-10);
      assert(geometry.requirement(X, true) <= Y + 1e-10);
   }
   // A failed minimum cannot be used as a completed lower bound.
   int interrupted = 0;
   for(int limit = 0; limit < 25; ++limit)
   {
      Budget budget(limit);
      bool refused = false;
      try
      {
         Geometry g(std::vector<double>(4, .5), {{0, 1, 1, 1}, {1, 0, 1, 1}, {1, 1, 0, 1}, {1, 1, 1, 0}},
                    std::vector<I>(4, I(.5, 1.5)), std::vector<I>(4, I(.5, 1.5)), 0, 0, budget);
         assert(g.requirement(2) <= 2 + 1e-12);
      }
      catch(Refuse&)
      {
         refused = true;
      }
      if(refused)
      {
         assert(budget.left == 0);
         ++interrupted;
      }
   }
   assert(interrupted > 0);
   // Compare the all-subset pair chains with independent exhaustive orders.
   std::vector<std::vector<double>> q{{0, .2, .6, .1}, {.2, 0, .7, .3}, {.6, .7, 0, .8}, {.1, .3, .8, 0}};
   std::vector<double> lower{.2, .3, .4, .5}, margins{.1, .1, .1, .1};
   double exact = 0;
   for(int mask = 1; mask < 16; ++mask)
   {
      std::vector<int> order;
      for(int i = 0; i < 4; ++i)
         if(mask & (1 << i))
            order.push_back(i);
      double minimum = inf;
      do
      {
         double length = lower[order.front()] + margins[order.back()];
         for(size_t k = 1; k < order.size(); ++k)
            length += q[order[k - 1]][order[k]];
         minimum = std::min(minimum, length);
      } while(std::next_permutation(order.begin(), order.end()));
      exact = std::max(exact, minimum);
   }
   std::vector<std::vector<double>> squared = q;
   for(auto& row : squared)
      for(double& v : row)
         v *= v;
   std::vector<I> boxes;
   for(double v : lower)
      boxes.push_back(I(v, 2));
   Budget budget(2000000);
   Geometry geometry(margins, squared, boxes, std::vector<I>(4, I(0)), 0, 0, budget);
   double bound = geometry.requirement(.1); // all y upper bounds are zero
   assert(bound >= exact - 1e-12);
   std::cout << "2400 near-tight placements, swapped axes, subset orders and interrupted minima passed\n";
}

static void spreadChecks()
{
   std::mt19937_64 random(67218);
   auto sample = [&]() { return std::generate_canonical<double, 53>(random); };
   for(int trial = 0; trial < 350; ++trial)
   {
      int n = 3 + trial % 7;
      double W = trial % 13 == 0 ? 0 : .2 + 2 * sample();
      double H = trial % 7 == 0 ? .001 : .2 + 2 * sample();
      std::vector<double> x(n), y(n);
      for(int i = 0; i < n; ++i)
      {
         x[i] = W * sample();
         y[i] = H * sample();
      }
      auto separation = [&]()
      {
         double value = inf;
         for(int i = 0; i < n; ++i)
            for(int j = 0; j < i; ++j)
               value = std::min(value, (x[i] - x[j]) * (x[i] - x[j]) + (y[i] - y[j]) * (y[i] - y[j]));
         return value;
      };
      double current = separation();
      for(int move = 0; move < 1500; ++move)
      {
         int i = random() % n;
         double ox = x[i], oy = y[i];
         double step = .3 / (1 + move / 150);
         x[i] = std::max(0., std::min(W, x[i] + W * step * (2 * sample() - 1)));
         y[i] = std::max(0., std::min(H, y[i] + H * step * (2 * sample() - 1)));
         double candidate = separation();
         if(candidate >= current)
            current = candidate;
         else
         {
            x[i] = ox;
            y[i] = oy;
         }
      }
      Budget budget(2000000);
      double cap = dispersionSpanCap(n, W, H, budget);
      assert(std::sqrt(current) <= cap + 1e-12);
   }
   std::cout << "350 best-spread placements preserve the production separation cap\n";
}

static SCIP_VAR* addVariable(SCIP* scip, const std::string& name, double lo, double hi, double obj = 0)
{
   SCIP_VAR* var = nullptr;
   assert(SCIPcreateVarBasic(scip, &var, name.c_str(), lo, hi, obj, SCIP_VARTYPE_CONTINUOUS) == SCIP_OKAY);
   assert(SCIPaddVar(scip, var) == SCIP_OKAY);
   SCIP_VAR* result = var;
   SCIPreleaseVar(scip, &var);
   return result;
}

static void addRow(SCIP* scip, const std::string& row)
{
   SCIP_CONS* cons = nullptr;
   SCIP_Bool success = FALSE;
   std::string text = "[nonlinear] <row" + std::to_string(SCIPgetNOrigConss(scip)) + ">: " + row + ";";
   assert(SCIPparseCons(scip, &cons, text.c_str(), TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE,
                        &success) == SCIP_OKAY);
   assert(success);
   assert(SCIPaddCons(scip, cons) == SCIP_OKAY);
   SCIPreleaseCons(scip, &cons);
}

static SCIP* synthetic(const std::string& variant, int blocks = 1, int n = 4)
{
   SCIP* scip = nullptr;
   assert(SCIPcreate(&scip) == SCIP_OKAY);
   SCIPincludeDefaultPlugins(scip);
   if(!SCIPfindEventhdlr(scip, "packingfloors"))
      SCIPincludeEventhdlrPackingfloors(scip);
   SCIPcreateProbBasic(scip, "synthetic packing");
   SCIPsetIntParam(scip, "display/verblevel", 0);
   SCIPsetIntParam(scip, "presolving/maxrounds", 0);
   SCIPsetLongintParam(scip, "limits/nodes", 20);
   SCIPsetRealParam(scip, "limits/time", 10);
   SCIPsetRealParam(scip, "limits/memory", 4000);
   SCIPsetIntParam(scip, "lp/threads", 1);
   SCIPsetBoolParam(scip, "constraints/packingfloors/enabled", TRUE);
   bool fixed = variant == "fixed carrier";
   if(fixed)
      SCIPsetIntParam(scip, "presolving/maxrounds", 1);
   addVariable(scip, "z", fixed ? 10 : -10, fixed ? 10 : 100, variant == "scaled objective" ? 2 : 1);
   if(variant == "max objective")
      SCIPsetObjsense(scip, SCIP_OBJSENSE_MAXIMIZE);
   for(int k = 0; k < blocks; ++k)
   {
      std::string prefix = "b" + std::to_string(k);
      double lb = variant == "negative sides" ? -3 : .5;
      for(int i = 0; i < n; ++i)
      {
         bool pin = variant == "fixed coordinate" && i == 0;
         addVariable(scip, prefix + "x" + std::to_string(i), lb, pin ? lb : 6);
         addVariable(scip, prefix + "y" + std::to_string(i), lb, pin ? lb : 6);
      }
      double sideHi = variant == "unbounded" ? SCIPinfinity(scip) : 6;
      double sideLo = variant == "negative sides" ? -2 : 1;
      addVariable(scip, prefix + "W", sideLo, sideHi);
      if(variant != "square")
         addVariable(scip, prefix + "H", sideLo, sideHi);
      addVariable(scip, prefix + "A", 0, 100);
      std::vector<std::string> rows;
      for(int i = 0; i < n; ++i)
      {
         std::string xi = "<" + prefix + "x" + std::to_string(i) + ">",
                     yi = "<" + prefix + "y" + std::to_string(i) + ">";
         rows.push_back(xi + " - <" + prefix + "W> <= -0.5");
         rows.push_back(yi + " - <" + prefix + "H> <= -0.5");
         for(int j = 0; j < i; ++j)
         {
            if(variant == "incomplete" && i == 1 && j == 0)
               continue;
            std::string scale = variant == "nonunit" ? "2" : "1";
            rows.push_back(scale + "*(" + xi + "-<" + prefix + "x" + std::to_string(j) + ">)^2 + " + scale + "*(" + yi +
                           "-<" + prefix + "y" + std::to_string(j) + ">)^2 >= " + scale);
         }
      }
      rows.push_back("<" + prefix + "A> - <" + prefix + "W>*<" + prefix + "H> == 0");
      rows.push_back("<z> - <" + prefix + (variant == "infinite row side" ? "A> <= 1e20" : "A> == -1.25"));
      if(variant == "permuted")
         std::reverse(rows.begin(), rows.end());
      for(auto row : rows)
      {
         if(variant == "square")
         {
            const std::string height = "<" + prefix + "H>";
            size_t position;
            while((position = row.find(height)) != std::string::npos)
               row.replace(position, height.size(), "<" + prefix + "W>");
         }
         addRow(scip, row);
      }
   }
   return scip;
}

static void syntheticChecks()
{
   for(const std::string variant :
       {"ordinary", "square", "permuted", "incomplete", "nonunit", "unbounded", "infinite row side", "negative sides",
        "max objective", "scaled objective", "fixed coordinate", "fixed carrier"})
   {
      SCIP* scip = synthetic(variant);
      Reader reader(scip);
      std::vector<Row> rows;
      auto blocks = capture(reader, rows);
      bool gateRefuses = variant == "incomplete" || variant == "nonunit" || variant == "infinite row side" ||
                         variant == "max objective" || variant == "scaled objective";
      assert(blocks.empty() == gateRefuses);
      if(!gateRefuses)
      {
         assert(blocks.size() == 1 && blocks[0].x.size() == 4); // retain fixed coordinates
         if(variant == "square")
            assert(blocks[0].W == blocks[0].H);
         assert(SCIPpresolve(scip) == SCIP_OKAY);
         Budget numeric(2000000);
         bool refused = false;
         try
         {
            Envelope env(reader);
            auto bound = certificate(reader, rows, blocks[0], env, numeric);
            assert(bound.lower <= (variant == "fixed carrier" ? 10 : 4 - 1.25));
         }
         catch(Refuse&)
         {
            refused = true;
         }
         if(variant != "fixed carrier")
            assert(refused == (variant == "unbounded" || variant == "negative sides"));
         if(variant == "fixed carrier")
         {
            Map map = mapping(scip, reader.vars[blocks[0].carrier]);
            assert(map.scalar == 0 && map.constant == 10);
         }
      }
      SCIPfree(&scip);
   }
   SCIP* scip = synthetic("ordinary", 2, 8);
   assert(SCIPsolve(scip) == SCIP_OKAY);
   auto* data = reinterpret_cast<Data*>(SCIPeventhdlrGetData(SCIPfindEventhdlr(scip, "packingfloors")));
   assert(data->blocks.size() == 2 && data->done);
   assert(data->numericremaining == 0 && data->numericblocks == 1); // exhaustion stops before block two
   SCIPfree(&scip);
   std::cout << "synthetic gates, finite and signed domains, fixed variables and shared multiple-block budget passed\n";
}

struct RestartCheck
{
   int roots = 0;
   int filter = -1;
};
static SCIP_DECL_EVENTEXEC(forceRestart)
{
   auto* probe = reinterpret_cast<RestartCheck*>(SCIPeventhdlrGetData(eventhdlr));
   if(SCIPgetDepth(scip) != 0)
      return SCIP_OKAY;
   auto* data = reinterpret_cast<Data*>(SCIPeventhdlrGetData(SCIPfindEventhdlr(scip, "packingfloors")));
   assert(data->done && data->reader->budget.left > 0);
   for(const Block& block : data->blocks)
   {
      Map m = mapping(scip, data->reader->vars[block.carrier]);
      assert(m.scalar == 1 && m.constant == 0);
      assert(SCIPvarGetLbGlobal(m.var) > 2.5); // pin actual publication in both runs
      assert(SCIPvarGetLbGlobal(m.var) <= 4 - 1.25);
   }
   if(probe->roots++ == 0)
   {
      data->reader->budget.left = 0; // the restart must get a fresh conversion budget
      SCIP_CALL(SCIPrestartSolve(scip));
   }
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(catchRestart)
{
   auto* probe = reinterpret_cast<RestartCheck*>(SCIPeventhdlrGetData(eventhdlr));
   SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, &probe->filter));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(dropRestart)
{
   auto* probe = reinterpret_cast<RestartCheck*>(SCIPeventhdlrGetData(eventhdlr));
   SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, probe->filter));
   return SCIP_OKAY;
}
static void restartCheck()
{
   SCIP* scip = synthetic("ordinary");
   RestartCheck probe;
   SCIP_EVENTHDLR* handler = nullptr;
   SCIPincludeEventhdlrBasic(scip, &handler, "testrestart", "force one restart", forceRestart,
                             reinterpret_cast<SCIP_EVENTHDLRDATA*>(&probe));
   SCIPsetEventhdlrInit(scip, handler, catchRestart);
   SCIPsetEventhdlrExit(scip, handler, dropRestart);
   assert(SCIPsolve(scip) == SCIP_OKAY);
   assert(probe.roots >= 2 && SCIPgetNRuns(scip) >= 2);
   SCIPfree(&scip);
   std::cout << "root publication and forced restart preserve a feasible bound and reset conversion work\n";
}
int main(int argc, char** argv)
{
   if(argc == 1)
   {
      placementChecks();
      spreadChecks();
      syntheticChecks();
      restartCheck();
      Budget b(2000000);
      assert(window(1, 0, 2) <= 2);
      assert(window(1, 0, 2) > 1.999999);
      assert(window(1, 1, 2) <= std::sqrt(.75));
      assert(window(1, 2, 2) == 0);
      assert(window(0, 0, 2) == 0);
      assert(composition(5, 1, 0, b) <= 4);
      assert(composition(5, 1, 0, b) > 3.999999);
      assert(window(1, std::sqrt(.75), 2) <= 1.00000000000001);
      bool refused = false;
      try
      {
         exadd(std::ldexp(1., 60), 1);
      }
      catch(Refuse&)
      {
         refused = true;
      }
      assert(refused);
      Budget tiny(0);
      refused = false;
      try
      {
         composition(4, 1, .5, tiny);
      }
      catch(Refuse&)
      {
         refused = true;
      }
      assert(refused);
      Poly p{{key(0, 0), 1}, {key(1, 1), 1}, {key(2, 2), 1}, {key(3, 3), 1}, {key(0, 1), -2}, {key(2, 3), -2}};
      assert(distance(p).size() == 2);
      p[key(4)] = 1;
      assert(distance(p).empty());
      SCIP* scip = nullptr;
      assert(SCIPcreate(&scip) == SCIP_OKAY);
      SCIPincludeDefaultPlugins(scip);
      SCIPcreateProbBasic(scip, "repeated columns");
      SCIP_VAR* v = nullptr;
      SCIPcreateVarBasic(scip, &v, "v", 0, 1, 0, SCIP_VARTYPE_CONTINUOUS);
      SCIPaddVar(scip, v);
      SCIP_VAR* vs[] = {v, v};
      double cs[] = {1, -1};
      SCIP_CONS* c = nullptr;
      SCIPcreateConsBasicLinear(scip, &c, "duplicate", 2, vs, cs, -SCIPinfinity(scip), 1);
      Reader reader(scip);
      refused = false;
      try
      {
         reader.row(c);
      }
      catch(Refuse&)
      {
         refused = true;
      }
      assert(refused);
      SCIPreleaseCons(scip, &c);
      SCIPreleaseVar(scip, &v);
      SCIPfree(&scip);
      std::cout << "geometry and stored-row tests passed\n";
      return 0;
   }
   SCIP* s = nullptr;
   if(SCIPcreate(&s) != SCIP_OKAY)
      return 1;
   SCIPincludeDefaultPlugins(s);
   SCIPsetIntParam(s, "display/verblevel", 0);
   if(std::string(argv[1]) == "plugins")
   {
      int ne = SCIPgetNEventhdlrs(s), ns = SCIPgetNSepas(s), np = SCIPgetNProps(s);
      std::vector<SCIP_SEPA*> sepas(SCIPgetSepas(s), SCIPgetSepas(s) + ns);
      std::vector<SCIP_PROP*> props(SCIPgetProps(s), SCIPgetProps(s) + np);
      std::vector<SCIP_PROP*> pre = props;
      SCIPsortPtr(reinterpret_cast<void**>(pre.data()), SCIPpropCompPresol, np);
      if(!SCIPfindEventhdlr(s, "packingfloors"))
         SCIPincludeEventhdlrPackingfloors(s);
      for(int enabled : {0, 1})
      {
         SCIPsetBoolParam(s, "constraints/packingfloors/enabled", enabled);
         assert(ns == SCIPgetNSepas(s) && np == SCIPgetNProps(s));
         assert(std::equal(sepas.begin(), sepas.end(), SCIPgetSepas(s)));
         assert(std::equal(props.begin(), props.end(), SCIPgetProps(s)));
         std::vector<SCIP_PROP*> now(SCIPgetProps(s), SCIPgetProps(s) + np);
         SCIPsortPtr(reinterpret_cast<void**>(now.data()), SCIPpropCompPresol, np);
         assert(pre == now);
      }
      std::cout << "event handlers " << ne << " -> " << SCIPgetNEventhdlrs(s) << ", separators " << ns << " -> "
                << SCIPgetNSepas(s) << ", propagators " << np << " -> " << SCIPgetNProps(s) << "\n";
      SCIPfree(&s);
      return 0;
   }
   if(std::string(argv[1]) == "witness")
   {
      if(!SCIPfindEventhdlr(s, "packingfloors"))
         SCIPincludeEventhdlrPackingfloors(s);
      SCIPsetBoolParam(s, "constraints/packingfloors/enabled", TRUE);
      assert(SCIPreadProb(s, argv[2], nullptr) == SCIP_OKAY);
      assert(SCIPpresolve(s) == SCIP_OKAY);
      auto* d = reinterpret_cast<Data*>(SCIPeventhdlrGetData(SCIPfindEventhdlr(s, "packingfloors")));
      assert(d->blocks.size() == 1);
      Block b = d->blocks[0];
      assert(b.mode == 1 && b.x.size() == 7);
      Reader& rd = *d->reader;
      std::map<int, double> values;
      double tau = 1e-6;
      for(int i = 0; i < 7; ++i)
      {
         values[b.x[i]] = .5 - tau / 4 + i * std::sqrt(1 - tau / 2);
         values[b.y[i]] = .5 - tau / 4;
      }
      double W = values[b.x.back()] + .5 - tau / 4, H = 1 - tau / 2;
      values[b.W] = W;
      values[b.H] = H;
      for(auto t : d->rows[b.product].p)
         if(t.first.second == -1 && t.second == 1)
            values[t.first.first] = W * H - tau / 4;
      values[b.carrier] = W * H - tau / 4 - b.offset;
      SCIP_SOL* sol = nullptr;
      assert(SCIPcreateSol(s, &sol, nullptr) == SCIP_OKAY);
      for(auto entry : values)
      {
         SCIP_VAR* v = nullptr;
         SCIPgetTransformedVar(s, rd.vars[entry.first], &v);
         if(SCIPvarIsActive(v))
            assert(SCIPsetSolVal(s, sol, v, entry.second) == SCIP_OKAY);
      }
      SCIP_Bool feasible = FALSE;
      assert(SCIPcheckSol(s, sol, TRUE, TRUE, TRUE, TRUE, TRUE, &feasible) == SCIP_OKAY);
      assert(feasible);
      Envelope env(rd);
      Budget numeric(2000000);
      Certificate c = certificate(rd, d->rows, b, env, numeric);
      assert(c.lower < SCIPgetSolOrigObj(s, sol));
      assert(SCIPgetSolOrigObj(s, sol) < 7 - 1.75 * std::acos(-1.));
      std::cout << "accepted tolerance witness objective=" << SCIPgetSolOrigObj(s, sol) << " floor=" << c.lower << "\n";
      SCIPfreeSol(s, &sol);
      SCIPfree(&s);
      return 0;
   }
   if(std::string(argv[1]) == "mapping")
   {
      if(!SCIPfindEventhdlr(s, "packingfloors"))
         SCIPincludeEventhdlrPackingfloors(s);
      SCIPsetBoolParam(s, "constraints/packingfloors/enabled", TRUE);
      assert(SCIPreadProb(s, argv[2], nullptr) == SCIP_OKAY);
      assert(SCIPpresolve(s) == SCIP_OKAY);
      auto* d = reinterpret_cast<Data*>(SCIPeventhdlrGetData(SCIPfindEventhdlr(s, "packingfloors")));
      assert(d->blocks.size() == 1);
      Block b = d->blocks[0];
      Envelope env(*d->reader);
      Budget numeric(2000000);
      Certificate c = certificate(*d->reader, d->rows, b, env, numeric);
      assert(std::isfinite(c.lower));
      int aggregated = 0;
      for(size_t i = 0; i < d->reader->vars.size(); ++i)
      {
         SCIP_VAR* original = d->reader->vars[i];
         if(!SCIPvarIsOriginal(original))
            continue;
         SCIP_VAR* tv = nullptr;
         SCIPgetTransformedVar(s, original, &tv);
         if(SCIPvarGetStatus(tv) != SCIP_VARSTATUS_AGGREGATED)
            continue;
         ++aggregated;
         Map m = mapping(s, original);
         assert(m.scalar != 0 && SCIPvarIsActive(m.var));
         SCIP_SOL* sol = nullptr;
         SCIPcreateSol(s, &sol, nullptr);
         double w = SCIPvarGetLbGlobal(m.var) + (SCIPvarGetUbGlobal(m.var) - SCIPvarGetLbGlobal(m.var)) / 2;
         assert(SCIPsetSolVal(s, sol, m.var, w) == SCIP_OKAY);
         double value = SCIPgetSolVal(s, sol, original);
         I enclosure = I(m.scalar) * w + m.constant + I(-m.error, m.error);
         assert(enclosure.l <= value && value <= enclosure.h);
         SCIPfreeSol(s, &sol);
      }
      assert(aggregated > 0);
      std::cout << "aggregated variables=" << aggregated << " published carrier floor=" << c.lower << "\n";
      SCIPfree(&s);
      return 0;
   }
   if(std::string(argv[1]) == "area")
   {
      assert(argc == 4);
      if(!SCIPfindEventhdlr(s, "packingfloors"))
         SCIPincludeEventhdlrPackingfloors(s);
      SCIPsetBoolParam(s, "constraints/packingfloors/enabled", TRUE);
      assert(SCIPreadProb(s, argv[2], nullptr) == SCIP_OKAY);
      assert(SCIPpresolve(s) == SCIP_OKAY);
      auto* data = reinterpret_cast<Data*>(SCIPeventhdlrGetData(SCIPfindEventhdlr(s, "packingfloors")));
      const double reference = std::stod(argv[3]);
      assert(std::isfinite(reference));
      int areas = 0;
      Budget numeric(2000000);
      data->reader->budget = Budget(100000);
      for(const Block& block : data->blocks)
      {
         if(block.mode != 1)
            continue;
         ++areas;
         Envelope envelope(*data->reader);
         Certificate bound = certificate(*data->reader, data->rows, block, envelope, numeric);
         const double floor = bound.lower + SCIPgetOrigObjoffset(s);
         std::cout << "area floor=" << floor << " reference=" << reference << std::endl;
         assert(std::isfinite(floor) && floor <= reference);
      }
      std::cout << "area certificates=" << areas << std::endl;
      SCIPfree(&s);
      return 0;
   }
   if(std::string(argv[1]) == "scan")
   {
      std::ifstream names(argv[2]);
      std::string name;
      while(std::getline(names, name))
      {
         if(name.empty() || name[0] == '#')
            continue;
         try
         {
            std::string path = std::string(argv[3]) + "/" + name + ".nl";
            if(SCIPreadProb(s, path.c_str(), nullptr) != SCIP_OKAY)
               throw Refuse();
            Reader rd(s);
            std::vector<Row> rows;
            auto blocks = capture(rd, rows);
            std::cout << name << " " << blocks.size() << "\n" << std::flush;
         }
         catch(Refuse&)
         {
            std::cout << name << " 0 refused\n" << std::flush;
         }
         SCIPfreeProb(s);
      }
      SCIPfree(&s);
      return 0;
   }
   if(!SCIPfindEventhdlr(s, "packingfloors"))
      SCIPincludeEventhdlrPackingfloors(s);
   SCIPsetBoolParam(s, "constraints/packingfloors/enabled", atoi(argv[2]));
   SCIPsetLongintParam(s, "limits/nodes", atoll(argv[3]));
   SCIPsetRealParam(s, "limits/time", atof(argv[4]));
   SCIPsetIntParam(s, "display/verblevel", 4);
   if(SCIPreadProb(s, argv[1], nullptr) != SCIP_OKAY)
      return 1;
   if(SCIPsolve(s) != SCIP_OKAY)
      return 1;
   std::cout << "RESULT " << SCIPgetStatus(s) << " " << SCIPgetPrimalbound(s) << " " << SCIPgetDualbound(s) << " "
             << SCIPgetNNodes(s) << " " << SCIPgetNLPIterations(s) << "\n";
   SCIPfree(&s);
   return 0;
}
