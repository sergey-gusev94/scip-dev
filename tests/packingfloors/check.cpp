// Standalone tests and full-set census using the production recognizer.
// Build: see tests/packingfloors/README.md.
#include "scip/event_packingfloors.cpp"
#include "scip/scipdefplugins.h"
#include <cassert>
#include <fstream>
#include <iostream>
int
main (int argc, char **argv)
{
  if (argc == 1)
    {
      Budget b (2000000);
      assert (window (1, 0, 2) <= 2);
      assert (window (1, 0, 2) > 1.999999);
      assert (window (1, 1, 2) <= std::sqrt (.75));
      assert (window (1, 2, 2) == 0);
      assert (window (0, 0, 2) == 0);
      assert (composition (5, 1, 0, b) <= 4);
      assert (composition (5, 1, 0, b) > 3.999999);
      assert (window (1, std::sqrt (.75), 2) <= 1.00000000000001);
      bool refused = false;
      try
        {
          exadd (std::ldexp (1., 60), 1);
        }
      catch (Refuse &)
        {
          refused = true;
        }
      assert (refused);
      Budget tiny (0);
      refused = false;
      try
        {
          composition (4, 1, .5, tiny);
        }
      catch (Refuse &)
        {
          refused = true;
        }
      assert (refused);
      Poly p{ { key (0, 0), 1 }, { key (1, 1), 1 },  { key (2, 2), 1 },
              { key (3, 3), 1 }, { key (0, 1), -2 }, { key (2, 3), -2 } };
      assert (distance (p).size () == 2);
      p[key (4)] = 1;
      assert (distance (p).empty ());
      SCIP *scip = nullptr;
      assert (SCIPcreate (&scip) == SCIP_OKAY);
      SCIPincludeDefaultPlugins (scip);
      SCIPcreateProbBasic (scip, "repeated columns");
      SCIP_VAR *v = nullptr;
      SCIPcreateVarBasic (scip, &v, "v", 0, 1, 0, SCIP_VARTYPE_CONTINUOUS);
      SCIPaddVar (scip, v);
      SCIP_VAR *vs[] = { v, v };
      double cs[] = { 1, -1 };
      SCIP_CONS *c = nullptr;
      SCIPcreateConsBasicLinear (scip, &c, "duplicate", 2, vs, cs,
                                 -SCIPinfinity (scip), 1);
      Reader reader (scip);
      refused = false;
      try
        {
          reader.row (c);
        }
      catch (Refuse &)
        {
          refused = true;
        }
      assert (refused);
      SCIPreleaseCons (scip, &c);
      SCIPreleaseVar (scip, &v);
      SCIPfree (&scip);
      std::cout << "geometry and stored-row tests passed\n";
      return 0;
    }
  SCIP *s = nullptr;
  if (SCIPcreate (&s) != SCIP_OKAY)
    return 1;
  SCIPincludeDefaultPlugins (s);
  SCIPsetIntParam (s, "display/verblevel", 0);
  if (std::string (argv[1]) == "plugins")
    {
      int ne = SCIPgetNEventhdlrs (s), ns = SCIPgetNSepas (s),
          np = SCIPgetNProps (s);
      std::vector<SCIP_SEPA *> sepas (SCIPgetSepas (s), SCIPgetSepas (s) + ns);
      std::vector<SCIP_PROP *> props (SCIPgetProps (s), SCIPgetProps (s) + np);
      std::vector<SCIP_PROP *> pre = props;
      SCIPsortPtr (reinterpret_cast<void **> (pre.data ()), SCIPpropCompPresol,
                   np);
      if (!SCIPfindEventhdlr (s, "packingfloors"))
        SCIPincludeEventhdlrPackingfloors (s);
      for (int enabled : { 0, 1 })
        {
          SCIPsetBoolParam (s, "constraints/packingfloors/enabled", enabled);
          assert (ns == SCIPgetNSepas (s) && np == SCIPgetNProps (s));
          assert (std::equal (sepas.begin (), sepas.end (), SCIPgetSepas (s)));
          assert (std::equal (props.begin (), props.end (), SCIPgetProps (s)));
          std::vector<SCIP_PROP *> now (SCIPgetProps (s),
                                        SCIPgetProps (s) + np);
          SCIPsortPtr (reinterpret_cast<void **> (now.data ()),
                       SCIPpropCompPresol, np);
          assert (pre == now);
        }
      std::cout << "event handlers " << ne << " -> " << SCIPgetNEventhdlrs (s)
                << ", separators " << ns << " -> " << SCIPgetNSepas (s)
                << ", propagators " << np << " -> " << SCIPgetNProps (s)
                << "\n";
      SCIPfree (&s);
      return 0;
    }
  if (std::string (argv[1]) == "witness")
    {
      if (!SCIPfindEventhdlr (s, "packingfloors"))
        SCIPincludeEventhdlrPackingfloors (s);
      SCIPsetBoolParam (s, "constraints/packingfloors/enabled", TRUE);
      assert (SCIPreadProb (s, argv[2], nullptr) == SCIP_OKAY);
      assert (SCIPpresolve (s) == SCIP_OKAY);
      auto *d = reinterpret_cast<Data *> (
          SCIPeventhdlrGetData (SCIPfindEventhdlr (s, "packingfloors")));
      assert (d->blocks.size () == 1);
      Block b = d->blocks[0];
      assert (b.mode == 1 && b.x.size () == 7);
      Reader &rd = *d->reader;
      std::map<int, double> values;
      double tau = 1e-6;
      for (int i = 0; i < 7; ++i)
        {
          values[b.x[i]] = .5 - tau / 4 + i * std::sqrt (1 - tau / 2);
          values[b.y[i]] = .5 - tau / 4;
        }
      double W = values[b.x.back ()] + .5 - tau / 4, H = 1 - tau / 2;
      values[b.W] = W;
      values[b.H] = H;
      for (auto t : d->rows[b.product].p)
        if (t.first.second == -1 && t.second == 1)
          values[t.first.first] = W * H - tau / 4;
      values[b.carrier] = W * H - tau / 4 - b.offset;
      SCIP_SOL *sol = nullptr;
      assert (SCIPcreateSol (s, &sol, nullptr) == SCIP_OKAY);
      for (auto entry : values)
        {
          SCIP_VAR *v = nullptr;
          SCIPgetTransformedVar (s, rd.vars[entry.first], &v);
          if (SCIPvarIsActive (v))
            assert (SCIPsetSolVal (s, sol, v, entry.second) == SCIP_OKAY);
        }
      SCIP_Bool feasible = FALSE;
      assert (SCIPcheckSol (s, sol, TRUE, TRUE, TRUE, TRUE, TRUE, &feasible)
              == SCIP_OKAY);
      assert (feasible);
      Envelope env (rd);
      Certificate c = certificate (rd, d->rows, b, env);
      assert (c.lower < SCIPgetSolOrigObj (s, sol));
      assert (SCIPgetSolOrigObj (s, sol) < 7 - 1.75 * std::acos (-1.));
      std::cout << "accepted tolerance witness objective="
                << SCIPgetSolOrigObj (s, sol) << " floor=" << c.lower << "\n";
      SCIPfreeSol (s, &sol);
      SCIPfree (&s);
      return 0;
    }
  if (std::string (argv[1]) == "mapping")
    {
      if (!SCIPfindEventhdlr (s, "packingfloors"))
        SCIPincludeEventhdlrPackingfloors (s);
      SCIPsetBoolParam (s, "constraints/packingfloors/enabled", TRUE);
      assert (SCIPreadProb (s, argv[2], nullptr) == SCIP_OKAY);
      assert (SCIPpresolve (s) == SCIP_OKAY);
      auto *d = reinterpret_cast<Data *> (
          SCIPeventhdlrGetData (SCIPfindEventhdlr (s, "packingfloors")));
      assert (d->blocks.size () == 1);
      Block b = d->blocks[0];
      Envelope env (*d->reader);
      Certificate c = certificate (*d->reader, d->rows, b, env);
      assert (std::isfinite (c.lower));
      int aggregated = 0;
      for (size_t i = 0; i < d->reader->vars.size (); ++i)
        {
          SCIP_VAR *original = d->reader->vars[i];
          if (!SCIPvarIsOriginal (original))
            continue;
          SCIP_VAR *tv = nullptr;
          SCIPgetTransformedVar (s, original, &tv);
          if (SCIPvarGetStatus (tv) != SCIP_VARSTATUS_AGGREGATED)
            continue;
          ++aggregated;
          Map m = mapping (s, original);
          assert (m.scalar != 0 && SCIPvarIsActive (m.var));
          SCIP_SOL *sol = nullptr;
          SCIPcreateSol (s, &sol, nullptr);
          double w
              = SCIPvarGetLbGlobal (m.var)
                + (SCIPvarGetUbGlobal (m.var) - SCIPvarGetLbGlobal (m.var))
                      / 2;
          assert (SCIPsetSolVal (s, sol, m.var, w) == SCIP_OKAY);
          double value = SCIPgetSolVal (s, sol, original);
          I enclosure = I (m.scalar) * w + m.constant + I (-m.error, m.error);
          assert (enclosure.l <= value && value <= enclosure.h);
          SCIPfreeSol (s, &sol);
        }
      assert (aggregated > 0);
      std::cout << "aggregated variables=" << aggregated
                << " published carrier floor=" << c.lower << "\n";
      SCIPfree (&s);
      return 0;
    }
  if (std::string (argv[1]) == "scan")
    {
      std::ifstream names (argv[2]);
      std::string name;
      while (std::getline (names, name))
        {
          if (name.empty () || name[0] == '#')
            continue;
          try
            {
              std::string path = std::string (argv[3]) + "/" + name + ".nl";
              if (SCIPreadProb (s, path.c_str (), nullptr) != SCIP_OKAY)
                throw Refuse ();
              Reader rd (s);
              std::vector<Row> rows;
              auto blocks = capture (rd, rows);
              std::cout << name << " " << blocks.size () << "\n" << std::flush;
            }
          catch (Refuse &)
            {
              std::cout << name << " 0 refused\n" << std::flush;
            }
          SCIPfreeProb (s);
        }
      SCIPfree (&s);
      return 0;
    }
  if (!SCIPfindEventhdlr (s, "packingfloors"))
    SCIPincludeEventhdlrPackingfloors (s);
  SCIPsetBoolParam (s, "constraints/packingfloors/enabled", atoi (argv[2]));
  SCIPsetLongintParam (s, "limits/nodes", atoll (argv[3]));
  SCIPsetRealParam (s, "limits/time", atof (argv[4]));
  SCIPsetIntParam (s, "display/verblevel", 4);
  if (SCIPreadProb (s, argv[1], nullptr) != SCIP_OKAY)
    return 1;
  if (SCIPsolve (s) != SCIP_OKAY)
    return 1;
  std::cout << "RESULT " << SCIPgetStatus (s) << " " << SCIPgetPrimalbound (s)
            << " " << SCIPgetDualbound (s) << " " << SCIPgetNNodes (s) << " "
            << SCIPgetNLPIterations (s) << "\n";
  SCIPfree (&s);
  return 0;
}
