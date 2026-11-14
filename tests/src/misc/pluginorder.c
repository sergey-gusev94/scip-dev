/* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * */
/*                                                                           */
/*                  This file is part of the program and library             */
/*         SCIP --- Solving Constraint Integer Programs                      */
/*                                                                           */
/*  Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)                      */
/*                                                                           */
/*  Licensed under the Apache License, Version 2.0 (the "License");          */
/*  you may not use this file except in compliance with the License.         */
/*  You may obtain a copy of the License at                                  */
/*                                                                           */
/*      http://www.apache.org/licenses/LICENSE-2.0                           */
/*                                                                           */
/*  Unless required by applicable law or agreed to in writing, software      */
/*  distributed under the License is distributed on an "AS IS" BASIS,        */
/*  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. */
/*  See the License for the specific language governing permissions and      */
/*  limitations under the License.                                           */
/*                                                                           */
/*  You should have received a copy of the Apache-2.0 license                */
/*  along with SCIP; see the file LICENSE. If not visit scipopt.org.         */
/*                                                                           */
/* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * */

/**@file   pluginorder.c
 * @brief  plugin registration order survives count changes, name sorts and priority changes
 */

#include <limits.h>
#include <stdio.h>
#include <string.h>
#include <criterion/criterion.h>
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/struct_scip.h"
#include "scip/benderscut.h"
#include "scip/pub_benderscut.h"
#include "scip/struct_benderscut.h"
#include "scip/disp.h"
#include "scip/struct_disp.h"
#include "scip/struct_table.h"
#include "scip/set.h"
#include "scip/struct_set.h"
#include "scip/struct_stat.h"
#include "scip/benders.h"
#include "scip/pub_benders.h"
#include "scip/struct_benders.h"
#include "scip/branch.h"
#include "scip/pub_branch.h"
#include "scip/struct_branch.h"
#include "scip/compr.h"
#include "scip/pub_compr.h"
#include "scip/struct_compr.h"
#include "scip/conflict.h"
#include "scip/pub_conflict.h"
#include "scip/struct_conflict.h"
#include "scip/cons.h"
#include "scip/pub_cons.h"
#include "scip/struct_cons.h"
#include "scip/cutsel.h"
#include "scip/pub_cutsel.h"
#include "scip/struct_cutsel.h"
#include "scip/expr.h"
#include "scip/pub_expr.h"
#include "scip/struct_expr.h"
#include "scip/heur.h"
#include "scip/pub_heur.h"
#include "scip/struct_heur.h"
#include "scip/iisfinder.h"
#include "scip/pub_iisfinder.h"
#include "scip/struct_iisfinder.h"
#include "scip/nlpi.h"
#include "scip/pub_nlpi.h"
#include "scip/struct_nlpi.h"
#include "scip/nodesel.h"
#include "scip/pub_nodesel.h"
#include "scip/struct_nodesel.h"
#include "scip/presol.h"
#include "scip/pub_presol.h"
#include "scip/struct_presol.h"
#include "scip/pricer.h"
#include "scip/pub_pricer.h"
#include "scip/struct_pricer.h"
#include "scip/prop.h"
#include "scip/pub_prop.h"
#include "scip/struct_prop.h"
#include "scip/relax.h"
#include "scip/pub_relax.h"
#include "scip/struct_relax.h"
#include "scip/sepa.h"
#include "scip/pub_sepa.h"
#include "scip/struct_sepa.h"

#define NPLUGINS 32

/* NLPI's setter takes the set first. */
#define setNlpiPriority(plugin, set, priority) SCIPsetSetPriorityNlpi(set, plugin, priority)

/* Exercise the same contract for each priority-sorted plugin type. Synthetic plugin data keep
 * callbacks out of this test; inclusion, sorting and priority setters are the real functions.
 */
#define TEST_ORDER(stem, TYPE, Include, Sort, NameSort, SetPriority, array, namearray) \
Test(pluginorder, stem) \
{ \
   SCIP_SET set = {0}; \
   TYPE plugins[NPLUGINS + 1] = {{0}}; \
   char names[NPLUGINS + 1][16]; \
   void (*namesort)(SCIP_SET*) = NameSort; \
   int n, i; \
   set.mem_arraygrowinit = 4; \
   set.mem_arraygrowfac = 1.2; \
   for( n = 0; n <= NPLUGINS; ++n ) \
   { \
      (void)snprintf(names[n], sizeof(names[n]), "plugin%02d", NPLUGINS - n); \
      plugins[n].name = names[n]; \
      cr_assert_eq(Include(&set, &plugins[n]), SCIP_OKAY); \
      if( namesort != NULL ) \
      { \
         namesort(&set); \
         cr_assert_eq(set.namearray[0], &plugins[n]); \
      } \
      Sort(&set); \
      for( i = 0; i <= n; ++i ) \
         cr_assert_eq(set.array[i], &plugins[i], "tie changed at count %d", n + 1); \
   } \
   if( namesort != NULL ) \
   { \
      namesort(&set); \
      cr_assert_eq(set.namearray[0], &plugins[NPLUGINS]); \
      Sort(&set); \
      for( i = 0; i <= NPLUGINS; ++i ) \
         cr_assert_eq(set.array[i], &plugins[i]); \
   } \
   SetPriority(&plugins[NPLUGINS], &set, INT_MAX); \
   Sort(&set); \
   cr_assert_eq(set.array[0], &plugins[NPLUGINS]); \
   SetPriority(&plugins[NPLUGINS], &set, INT_MIN); \
   Sort(&set); \
   cr_assert_eq(set.array[NPLUGINS], &plugins[NPLUGINS]); \
   SetPriority(&plugins[NPLUGINS], &set, 0); \
   Sort(&set); \
   for( i = 0; i <= NPLUGINS; ++i ) \
      cr_assert_eq(set.array[i], &plugins[i]); \
   BMSfreeMemoryArray(&set.array); \
   if( set.props != NULL ) \
      BMSfreeMemoryArray(&set.props); \
   if( set.props_presol != NULL ) \
      BMSfreeMemoryArray(&set.props_presol); \
}

TEST_ORDER(pricer, SCIP_PRICER, SCIPsetIncludePricer, SCIPsetSortPricers,
   SCIPsetSortPricersName, SCIPpricerSetPriority, pricers, pricers)
TEST_ORDER(benders, SCIP_BENDERS, SCIPsetIncludeBenders, SCIPsetSortBenders,
   SCIPsetSortBendersName, SCIPbendersSetPriority, benders, benders)
TEST_ORDER(conflicthdlr, SCIP_CONFLICTHDLR, SCIPsetIncludeConflicthdlr, SCIPsetSortConflicthdlrs,
   SCIPsetSortConflicthdlrsName, SCIPconflicthdlrSetPriority, conflicthdlrs, conflicthdlrs)
TEST_ORDER(presol, SCIP_PRESOL, SCIPsetIncludePresol, SCIPsetSortPresols,
   SCIPsetSortPresolsName, SCIPpresolSetPriority, presols, presols)
TEST_ORDER(relax, SCIP_RELAX, SCIPsetIncludeRelax, SCIPsetSortRelaxs,
   SCIPsetSortRelaxsName, SCIPrelaxSetPriority, relaxs, relaxs)
TEST_ORDER(sepa, SCIP_SEPA, SCIPsetIncludeSepa, SCIPsetSortSepas,
   SCIPsetSortSepasName, SCIPsepaSetPriority, sepas, sepas)
TEST_ORDER(cutsel, SCIP_CUTSEL, SCIPsetIncludeCutsel, SCIPsetSortCutsels,
   NULL, SCIPcutselSetPriority, cutsels, cutsels)
TEST_ORDER(prop, SCIP_PROP, SCIPsetIncludeProp, SCIPsetSortProps,
   SCIPsetSortPropsName, SCIPpropSetPriority, props, props)
TEST_ORDER(compr, SCIP_COMPR, SCIPsetIncludeCompr, SCIPsetSortComprs,
   SCIPsetSortComprsName, SCIPcomprSetPriority, comprs, comprs)
TEST_ORDER(branchrule, SCIP_BRANCHRULE, SCIPsetIncludeBranchrule, SCIPsetSortBranchrules,
   SCIPsetSortBranchrulesName, SCIPbranchruleSetPriority, branchrules, branchrules)
TEST_ORDER(iisfinder, SCIP_IISFINDER, SCIPsetIncludeIISfinder, SCIPsetSortIISfinders,
   NULL, SCIPiisfinderSetPriority, iisfinders, iisfinders)
TEST_ORDER(nlpi, SCIP_NLPI, SCIPsetIncludeNlpi, SCIPsetSortNlpis,
   NULL, setNlpiPriority, nlpis, nlpis)
TEST_ORDER(prop_presol, SCIP_PROP, SCIPsetIncludeProp, SCIPsetSortPropsPresol,
   SCIPsetSortPropsName, SCIPpropSetPresolPriority, props_presol, props)

Test(pluginorder, heuristics_keep_existing_keys)
{
   SCIP_SET set = {0};
   SCIP_HEUR plugins[3] = {{0}};
   char names[3][2] = {"z", "b", "a"};

   set.mem_arraygrowinit = 4;
   set.mem_arraygrowfac = 1.2;
   plugins[0].name = names[0];
   plugins[1].name = names[1];
   plugins[2].name = names[2];
   plugins[0].delaypos = plugins[1].delaypos = plugins[2].delaypos = -1;
   cr_assert_eq(SCIPsetIncludeHeur(&set, &plugins[0]), SCIP_OKAY);
   cr_assert_eq(SCIPsetIncludeHeur(&set, &plugins[1]), SCIP_OKAY);
   SCIPsetSortHeurs(&set);
   cr_assert_eq(set.heurs[0], &plugins[1]);
   cr_assert_eq(SCIPsetIncludeHeur(&set, &plugins[2]), SCIP_OKAY);
   SCIPsetSortHeurs(&set);
   cr_assert_eq(set.heurs[0], &plugins[2]);
   cr_assert_eq(set.heurs[1], &plugins[1]);
   cr_assert_eq(set.heurs[2], &plugins[0]);
   SCIPheurSetPriority(&plugins[0], &set, 1);
   SCIPsetSortHeursName(&set);
   SCIPsetSortHeurs(&set);
   cr_assert_eq(set.heurs[0], &plugins[0]);
   SCIPheurSetPriority(&plugins[0], &set, 0);
   SCIPsetSortHeurs(&set);
   cr_assert_eq(set.heurs[2], &plugins[0]);
   /* A delayed heuristic still precedes an undelayed heuristic. */
   plugins[0].delaypos = 0;
   set.heurssorted = FALSE;
   SCIPsetSortHeurs(&set);
   cr_assert_eq(set.heurs[0], &plugins[0]);
   BMSfreeMemoryArray(&set.heurs);
}

Test(pluginorder, expression_handlers_keep_name_key)
{
   SCIP_SET set = {0};
   SCIP_EXPRHDLR plugins[3] = {{0}};
   char names[3][2] = {"z", "b", "a"};

   set.mem_arraygrowinit = 4;
   set.mem_arraygrowfac = 1.2;
   plugins[0].name = names[0];
   plugins[1].name = names[1];
   plugins[2].name = names[2];
   cr_assert_eq(SCIPsetIncludeExprhdlr(&set, &plugins[0]), SCIP_OKAY);
   cr_assert_eq(SCIPsetIncludeExprhdlr(&set, &plugins[1]), SCIP_OKAY);
   SCIPsetSortExprhdlrs(&set);
   cr_assert_eq(set.exprhdlrs[0], &plugins[1]);
   cr_assert_eq(SCIPsetIncludeExprhdlr(&set, &plugins[2]), SCIP_OKAY);
   SCIPsetSortExprhdlrs(&set);
   cr_assert_eq(set.exprhdlrs[0], &plugins[2]);
   cr_assert_eq(set.exprhdlrs[1], &plugins[1]);
   cr_assert_eq(set.exprhdlrs[2], &plugins[0]);
   BMSfreeMemoryArray(&set.exprhdlrs);
}

Test(pluginorder, constraint_handlers_priority_round_trip)
{
   SCIP_SET set = {0};
   SCIP_CONSHDLR plugins[3] = {{0}};
   int i;

   set.mem_arraygrowinit = 4;
   set.mem_arraygrowfac = 1.2;
   for( i = 0; i < 3; ++i )
      cr_assert_eq(SCIPsetIncludeConshdlr(&set, &plugins[i]), SCIP_OKAY);
   plugins[2].sepapriority = 1;
   SCIPsetReinsertConshdlrSepaPrio(&set, &plugins[2], 0);
   cr_assert_eq(set.conshdlrs_sepa[0], &plugins[2]);
   plugins[2].sepapriority = 0;
   SCIPsetReinsertConshdlrSepaPrio(&set, &plugins[2], 1);
   for( i = 0; i < 3; ++i )
      cr_assert_eq(set.conshdlrs_sepa[i], &plugins[i]);
   plugins[0].sepapriority = -1;
   SCIPsetReinsertConshdlrSepaPrio(&set, &plugins[0], 0);
   cr_assert_eq(set.conshdlrs_sepa[2], &plugins[0]);
   plugins[0].sepapriority = 0;
   SCIPsetReinsertConshdlrSepaPrio(&set, &plugins[0], -1);
   for( i = 0; i < 3; ++i )
   {
      cr_assert_eq(set.conshdlrs[i], &plugins[i]);
      cr_assert_eq(set.conshdlrs_sepa[i], &plugins[i]);
      cr_assert_eq(set.conshdlrs_enfo[i], &plugins[i]);
   }
   BMSfreeMemoryArray(&set.conshdlrs);
   BMSfreeMemoryArray(&set.conshdlrs_sepa);
   BMSfreeMemoryArray(&set.conshdlrs_enfo);
   BMSfreeMemoryArray(&set.conshdlrs_include);
}

Test(pluginorder, node_selectors_keep_inclusion_ties)
{
   SCIP_SET set = {0};
   SCIP_STAT stat = {0};
   SCIP_NODESEL plugins[3] = {{0}};
   int i;

   set.mem_arraygrowinit = 4;
   set.mem_arraygrowfac = 1.2;
   /* Distinct standard priorities put the array in reverse inclusion order. */
   for( i = 0; i < 3; ++i )
   {
      plugins[i].stdpriority = i;
      cr_assert_eq(SCIPsetIncludeNodesel(&set, &plugins[i]), SCIP_OKAY);
   }
   cr_assert_eq(SCIPsetGetNodesel(&set, &stat), &plugins[2]);
   stat.memsavemode = TRUE;
   set.nodesel = NULL;
   cr_assert_eq(SCIPsetGetNodesel(&set, &stat), &plugins[0]);
   /* Returning to tied standard priorities restores inclusion order too. */
   for( i = 0; i < 3; ++i )
      SCIPnodeselSetStdPriority(&plugins[i], &set, 0);
   stat.memsavemode = FALSE;
   set.nodesel = NULL;
   cr_assert_eq(SCIPsetGetNodesel(&set, &stat), &plugins[0]);
   BMSfreeMemoryArray(&set.nodesels);
}

Test(pluginorder, benders_cuts_count_and_name_round_trip)
{
   SCIP_SET set = {0};
   SCIP_BENDERS benders = {0};
   SCIP_BENDERSCUT cuts[NPLUGINS + 1] = {{0}};
   SCIP_BENDERSCUT* previous[NPLUGINS + 1];
   char names[NPLUGINS + 1][16];
   int n, i, j;

   set.mem_arraygrowinit = 4;
   set.mem_arraygrowfac = 1.2;
   for( n = 0; n <= NPLUGINS; ++n )
   {
      for( i = 0; i < n; ++i )
         previous[i] = benders.benderscuts[i];
      (void)snprintf(names[n], sizeof(names[n]), "cut%02d", NPLUGINS - n);
      cuts[n].name = names[n];
      /* The review reproducer's mixed priorities swap cut05 and cut08 at ten cuts. */
      cuts[n].priority = (7*n + 2) % 3;
      cr_assert_eq(SCIPbendersIncludeBenderscut(&benders, &set, &cuts[n]), SCIP_OKAY);
      SCIPbendersSortBenderscuts(&benders);
      for( i = 0, j = 0; i <= n; ++i )
         if( benders.benderscuts[i] != &cuts[n] )
            cr_assert_eq(benders.benderscuts[i], previous[j++]);
   }
   for( i = 0; i <= NPLUGINS; ++i )
      previous[i] = benders.benderscuts[i];
   SCIPbendersSortBenderscutsName(&benders);
   SCIPbendersSortBenderscuts(&benders);
   for( i = 0; i <= NPLUGINS; ++i )
      cr_assert_eq(benders.benderscuts[i], previous[i]);
   cr_assert_eq(SCIPbendersSetBenderscutPriority(&benders, &cuts[0], INT_MIN), SCIP_OKAY);
   SCIPbendersSortBenderscuts(&benders);
   cr_assert_eq(benders.benderscuts[NPLUGINS], &cuts[0]);
   cr_assert_eq(SCIPbendersSetBenderscutPriority(&benders, &cuts[0], 2), SCIP_OKAY);
   SCIPbendersSortBenderscutsName(&benders);
   SCIPbendersSortBenderscuts(&benders);
   for( i = 0; i <= NPLUGINS; ++i )
      cr_assert_eq(benders.benderscuts[i], previous[i]);
   BMSfreeMemoryArray(&benders.benderscuts);
}

Test(pluginorder, display_priority_ties)
{
   SCIP* scip = NULL;
   SCIP_DISP displays[NPLUGINS + 1] = {{0}};
   SCIP_SET* set;
   int n, i;

   cr_assert_eq(SCIPcreate(&scip), SCIP_OKAY);
   set = scip->set;
   set->disp_width = 1;
   for( n = 0; n <= NPLUGINS; ++n )
   {
      displays[n].width = 1;
      displays[n].position = NPLUGINS - n;
      displays[n].dispstatus = SCIP_DISPSTATUS_AUTO;
      displays[n].mode = SCIP_DISPMODE_DEFAULT;
      cr_assert_eq(SCIPsetIncludeDisp(set, &displays[n]), SCIP_OKAY);
      cr_assert_eq(SCIPdispAutoActivate(set), SCIP_OKAY);
      for( i = 0; i <= n; ++i )
         cr_assert_eq(displays[i].active, i == 0);
   }
   displays[NPLUGINS].priority = INT_MAX;
   cr_assert_eq(SCIPdispAutoActivate(set), SCIP_OKAY);
   cr_assert(displays[NPLUGINS].active);
   displays[NPLUGINS].priority = 0;
   cr_assert_eq(SCIPdispAutoActivate(set), SCIP_OKAY);
   cr_assert(displays[0].active);
   /* Synthetic plugins have no destructor; SCIP owns only the pointer array. */
   set->ndisps = 0;
   cr_assert_eq(SCIPfree(&scip), SCIP_OKAY);
}

Test(pluginorder, table_position_ties)
{
   SCIP* scip = NULL;
   SCIP_TABLE tables[NPLUGINS + 1] = {{0}};
   SCIP_SET* set;
   FILE* sink = tmpfile();
   int n, i;

   cr_assert_not_null(sink);
   cr_assert_eq(SCIPcreate(&scip), SCIP_OKAY);
   set = scip->set;
   for( n = 0; n <= NPLUGINS; ++n )
   {
      cr_assert_eq(SCIPsetIncludeTable(set, &tables[n]), SCIP_OKAY);
      cr_assert_eq(SCIPprintStatistics(scip, sink), SCIP_OKAY);
      for( i = 0; i <= n; ++i )
         cr_assert_eq(set->tables[i], &tables[i]);
      /* Force a non-registration input before the next sort. */
      for( i = 0; i < (n+1)/2; ++i )
      {
         SCIP_TABLE* swap = set->tables[i];
         set->tables[i] = set->tables[n-i];
         set->tables[n-i] = swap;
      }
      set->tablessorted = FALSE;
   }
   tables[NPLUGINS].position = INT_MIN;
   cr_assert_eq(SCIPprintStatistics(scip, sink), SCIP_OKAY);
   cr_assert_eq(set->tables[0], &tables[NPLUGINS]);
   tables[NPLUGINS].position = 0;
   set->tablessorted = FALSE;
   cr_assert_eq(SCIPprintStatistics(scip, sink), SCIP_OKAY);
   for( i = 0; i <= NPLUGINS; ++i )
      cr_assert_eq(set->tables[i], &tables[i]);
   set->ntables = 0;
   cr_assert_eq(SCIPfree(&scip), SCIP_OKAY);
   fclose(sink);
}

/** apply the source's public sort states without changing how copying walks the arrays */
static void sortPlugins(SCIP_SET* set, SCIP_Bool byname)
{
   int b;

   for( b = 0; b < set->nbenders; ++b )
      if( byname ) SCIPbendersSortBenderscutsName(set->benders[b]);
      else SCIPbendersSortBenderscuts(set->benders[b]);

   if( byname ) SCIPsetSortPricersName(set); else SCIPsetSortPricers(set);
   if( byname ) SCIPsetSortBendersName(set); else SCIPsetSortBenders(set);
   if( byname ) SCIPsetSortConflicthdlrsName(set); else SCIPsetSortConflicthdlrs(set);
   if( byname ) SCIPsetSortPresolsName(set); else SCIPsetSortPresols(set);
   if( byname ) SCIPsetSortRelaxsName(set); else SCIPsetSortRelaxs(set);
   if( byname ) SCIPsetSortSepasName(set); else SCIPsetSortSepas(set);
   if( byname ) SCIPsetSortPropsName(set); else SCIPsetSortProps(set);
   if( byname ) SCIPsetSortHeursName(set); else SCIPsetSortHeurs(set);
   if( byname ) SCIPsetSortComprsName(set); else SCIPsetSortComprs(set);
   if( byname ) SCIPsetSortBranchrulesName(set); else SCIPsetSortBranchrules(set);
   if( !byname )
   {
      SCIPsetSortPropsPresol(set);
      SCIPsetSortCutsels(set);
      SCIPsetSortIISfinders(set);
      SCIPsetSortExprhdlrs(set);
      SCIPsetSortNlpis(set);
   }
}

/** compare the shared plugins, since some plugins deliberately have no copy callback */
static void checkCopiedPlugins(SCIP_SET* source, SCIP_SET* target)
{
   int p, q, c;

#define CHECK_COPIED(TYPE, array, count, Find) \
   for( p = 0, q = 0; p < source->count; ++p ) \
   { \
      TYPE* copied = Find(target, source->array[p]->name); \
      if( copied != NULL ) \
      { \
         cr_assert_eq(copied->regidx, source->array[p]->regidx, "%s", copied->name); \
         cr_assert_eq(target->array[q++], copied, "%s", copied->name); \
      } \
   } \
   cr_assert_eq(q, target->count)
   CHECK_COPIED(SCIP_PRICER, pricers, npricers, SCIPsetFindPricer);
   CHECK_COPIED(SCIP_BENDERS, benders, nbenders, SCIPsetFindBenders);
   CHECK_COPIED(SCIP_CONSHDLR, conshdlrs, nconshdlrs, SCIPsetFindConshdlr);
   CHECK_COPIED(SCIP_CONFLICTHDLR, conflicthdlrs, nconflicthdlrs, SCIPsetFindConflicthdlr);
   CHECK_COPIED(SCIP_PRESOL, presols, npresols, SCIPsetFindPresol);
   CHECK_COPIED(SCIP_RELAX, relaxs, nrelaxs, SCIPsetFindRelax);
   CHECK_COPIED(SCIP_SEPA, sepas, nsepas, SCIPsetFindSepa);
   CHECK_COPIED(SCIP_CUTSEL, cutsels, ncutsels, SCIPsetFindCutsel);
   CHECK_COPIED(SCIP_PROP, props, nprops, SCIPsetFindProp);
   CHECK_COPIED(SCIP_PROP, props_presol, nprops, SCIPsetFindProp);
   CHECK_COPIED(SCIP_HEUR, heurs, nheurs, SCIPsetFindHeur);
   CHECK_COPIED(SCIP_COMPR, comprs, ncomprs, SCIPsetFindCompr);
   CHECK_COPIED(SCIP_NODESEL, nodesels, nnodesels, SCIPsetFindNodesel);
   CHECK_COPIED(SCIP_BRANCHRULE, branchrules, nbranchrules, SCIPsetFindBranchrule);
   CHECK_COPIED(SCIP_IISFINDER, iisfinders, niisfinders, SCIPsetFindIISfinder);
   CHECK_COPIED(SCIP_EXPRHDLR, exprhdlrs, nexprhdlrs, SCIPsetFindExprhdlr);
   CHECK_COPIED(SCIP_NLPI, nlpis, nnlpis, SCIPsetFindNlpi);
   CHECK_COPIED(SCIP_DISP, disps, ndisps, SCIPsetFindDisp);
   CHECK_COPIED(SCIP_TABLE, tables, ntables, SCIPsetFindTable);
   CHECK_COPIED(SCIP_CONSHDLR, conshdlrs_sepa, nconshdlrs, SCIPsetFindConshdlr);
   CHECK_COPIED(SCIP_CONSHDLR, conshdlrs_enfo, nconshdlrs, SCIPsetFindConshdlr);
   CHECK_COPIED(SCIP_CONSHDLR, conshdlrs_include, nconshdlrs, SCIPsetFindConshdlr);
#undef CHECK_COPIED
   for( p = 0; p < target->nbenders; ++p )
   {
      SCIP_BENDERS* tb = target->benders[p];
      SCIP_BENDERS* sb = SCIPsetFindBenders(source, tb->name);
      SCIPbendersSortBenderscuts(sb);
      SCIPbendersSortBenderscuts(tb);
      for( c = 0, q = 0; c < sb->nbenderscuts; ++c )
      {
         SCIP_BENDERSCUT* copy = SCIPfindBenderscut(tb, sb->benderscuts[c]->name);
         if( copy != NULL )
         {
            cr_assert_eq(copy->regidx, sb->benderscuts[c]->regidx);
            cr_assert_eq(tb->benderscuts[q++], copy);
         }
      }
      cr_assert_eq(q, tb->nbenderscuts);
   }
}

Test(pluginorder, default_copies_all_source_states)
{
   int state;
   for( state = 0; state < 3; ++state )
   {
      SCIP* source = NULL;
      SCIP* target = NULL;
      SCIP_Bool valid;
      FILE* sink = tmpfile();

      cr_assert_not_null(sink);
      cr_assert_eq(SCIPcreate(&source), SCIP_OKAY);
      cr_assert_eq(SCIPincludeDefaultPlugins(source), SCIP_OKAY);
      if( state != 0 )
         sortPlugins(source->set, state == 2);
      cr_assert_eq(SCIPcreate(&target), SCIP_OKAY);
      cr_assert_eq(SCIPsetCopyPlugins(source->set, target->set,
         TRUE, TRUE, TRUE, TRUE, TRUE, TRUE, TRUE, TRUE, TRUE, TRUE,
         TRUE, TRUE, TRUE, TRUE, TRUE, TRUE, TRUE, TRUE, TRUE, &valid), SCIP_OKAY);
      sortPlugins(source->set, FALSE);
      sortPlugins(target->set, FALSE);
      cr_assert_eq(SCIPprintStatistics(source, sink), SCIP_OKAY);
      cr_assert_eq(SCIPprintStatistics(target, sink), SCIP_OKAY);
      sortPlugins(source->set, FALSE);
      sortPlugins(target->set, FALSE);
      checkCopiedPlugins(source->set, target->set);
      cr_assert_eq(SCIPfree(&target), SCIP_OKAY);
      cr_assert_eq(SCIPfree(&source), SCIP_OKAY);
      fclose(sink);
   }
}

static SCIP_DECL_SEPAEXECLP(noopSepa)
{
   *result = SCIP_DIDNOTRUN;
   return SCIP_OKAY;
}

static SCIP_DECL_SEPACOPY(copySepa)
{
   SCIP_CALL( SCIPincludeSepaBasic(scip, NULL, SCIPsepaGetName(sepa), "test", SCIPsepaGetPriority(sepa),
      1, 1.0, FALSE, FALSE, noopSepa, NULL, NULL) );
   SCIP_CALL( SCIPsetSepaCopy(scip, SCIPfindSepa(scip, SCIPsepaGetName(sepa)), copySepa) );
   return SCIP_OKAY;
}

Test(pluginorder, partial_copy_preserves_indices_and_callback_order)
{
   int state;
   for( state = 0; state < 3; ++state )
   {
      SCIP* source = NULL;
      SCIP* target = NULL;
      SCIP_SEPA* plugins[4];
      SCIP_SEPA* copy;
      SCIP_Bool valid;
      const char* names[] = {"z", "b", "a", "y"};
      const char* callbackorder[3];
      int i, j;

      cr_assert_eq(SCIPcreate(&source), SCIP_OKAY);
      cr_assert_eq(SCIPcreate(&target), SCIP_OKAY);
      for( i = 0; i < 4; ++i )
      {
         cr_assert_eq(SCIPincludeSepaBasic(source, &plugins[i], names[i], "test", i%2,
            1, 1.0, FALSE, FALSE, noopSepa, NULL, NULL), SCIP_OKAY);
         if( i != 1 )
            cr_assert_eq(SCIPsetSepaCopy(source, plugins[i], copySepa), SCIP_OKAY);
      }
      if( state != 0 )
         sortPlugins(source->set, state == 2);
      for( i = 0, j = 0; i < 4; ++i )
         if( source->set->sepas[i] != plugins[1] )
            callbackorder[j++] = source->set->sepas[i]->name;
      /* Reserve an unrelated pre-existing target plugin as well as a skipped source index. */
      cr_assert_eq(SCIPincludeSepaBasic(target, NULL, "existing", "test", 0,
         1, 1.0, FALSE, FALSE, noopSepa, NULL, NULL), SCIP_OKAY);
      cr_assert_eq(SCIPsetCopyPlugins(source->set, target->set,
         FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, TRUE, FALSE, FALSE, FALSE,
         FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, &valid), SCIP_OKAY);
      for( i = 0; i < 3; ++i )
      {
         cr_assert_str_eq(target->set->sepas[i+1]->name, callbackorder[i]);
         copy = SCIPfindSepa(target, callbackorder[i]);
         cr_assert_eq(copy->regidx, SCIPfindSepa(source, callbackorder[i])->regidx);
      }
      cr_assert_eq(SCIPincludeSepaBasic(target, &copy, "later", "test", 0,
         1, 1.0, FALSE, FALSE, noopSepa, NULL, NULL), SCIP_OKAY);
      for( i = 0; i < target->set->nsepas-1; ++i )
         cr_assert_lt(target->set->sepas[i]->regidx, copy->regidx);
      SCIPsetSortSepas(target->set);
      cr_assert_eq(SCIPfree(&target), SCIP_OKAY);
      cr_assert_eq(SCIPfree(&source), SCIP_OKAY);
   }
}

static SCIP_DECL_CONSHDLRCOPY(copyTestConshdlr);
static SCIP_DECL_CONSENFOLP(testEnfolp) { *result = SCIP_FEASIBLE; return SCIP_OKAY; }
static SCIP_DECL_CONSENFOPS(testEnfops) { *result = SCIP_FEASIBLE; return SCIP_OKAY; }
static SCIP_DECL_CONSCHECK(testCheck) { *result = SCIP_FEASIBLE; return SCIP_OKAY; }
static SCIP_DECL_CONSLOCK(testLock) { return SCIP_OKAY; }
static SCIP_DECL_CONSCOPY(testCopyCons) { *valid = FALSE; return SCIP_OKAY; }

static SCIP_RETCODE includeCopyConshdlr(SCIP* scip, const char* name)
{
   SCIP_CONSHDLR* handler = NULL;
   SCIP_CALL( SCIPincludeConshdlrBasic(scip, &handler, name, "copy order test", 0, 0, 0, TRUE,
      testEnfolp, testEnfops, testCheck, testLock, NULL) );
   SCIP_CALL( SCIPsetConshdlrCopy(scip, handler, copyTestConshdlr, testCopyCons) );
   return SCIP_OKAY;
}

static SCIP_DECL_CONSHDLRCOPY(copyTestConshdlr)
{
   SCIP_CALL( includeCopyConshdlr(scip, SCIPconshdlrGetName(conshdlr)) );
   *valid = TRUE;
   return SCIP_OKAY;
}

Test(pluginorder, copied_constraint_handlers_restore_priority_arrays)
{
   SCIP* source = NULL;
   SCIP* target = NULL;
   SCIP_Bool valid;
   SCIP_CONSHDLR** arrays[4];
   SCIP_CONSHDLR* existing;
   SCIP_CONSHDLR* first;
   SCIP_CONSHDLR* second;
   int a;

   cr_assert_eq(SCIPcreate(&source), SCIP_OKAY);
   cr_assert_eq(SCIPcreate(&target), SCIP_OKAY);
   cr_assert_eq(includeCopyConshdlr(source, "source-z"), SCIP_OKAY);
   cr_assert_eq(includeCopyConshdlr(source, "source-a"), SCIP_OKAY);
   cr_assert_eq(includeCopyConshdlr(target, "existing"), SCIP_OKAY);
   cr_assert_eq(SCIPcreateProbBasic(source, "source"), SCIP_OKAY);
   cr_assert_eq(SCIPcopyPlugins(source, target,
      FALSE, FALSE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, FALSE,
      FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, &valid), SCIP_OKAY);
   cr_assert(valid);
   first = SCIPfindConshdlr(target, "source-z");
   second = SCIPfindConshdlr(target, "source-a");
   existing = SCIPfindConshdlr(target, "existing");
   cr_assert_lt(first->regidx, second->regidx);
   cr_assert_lt(second->regidx, existing->regidx);
   arrays[0] = target->set->conshdlrs;
   arrays[1] = target->set->conshdlrs_sepa;
   arrays[2] = target->set->conshdlrs_enfo;
   arrays[3] = target->set->conshdlrs_include;
   /* Priority arrays are ready immediately, without a getter or explicit test-side sort. */
   for( a = 0; a < 3; ++a )
   {
      cr_assert_eq(arrays[a][0], first);
      cr_assert_eq(arrays[a][1], second);
      cr_assert_eq(arrays[a][2], existing);
   }
   /* The fourth array records actual inclusion and copy callback order. */
   cr_assert_eq(arrays[3][0], existing);
   cr_assert_eq(arrays[3][1], first);
   cr_assert_eq(arrays[3][2], second);
   cr_assert_eq(includeCopyConshdlr(target, "later"), SCIP_OKAY);
   cr_assert_str_eq(target->set->conshdlrs[3]->name, "later");
   cr_assert_str_eq(target->set->conshdlrs_sepa[3]->name, "later");
   cr_assert_str_eq(target->set->conshdlrs_enfo[3]->name, "later");
   cr_assert_str_eq(target->set->conshdlrs_include[3]->name, "later");
   cr_assert_eq(SCIPfree(&target), SCIP_OKAY);
   cr_assert_eq(SCIPfree(&source), SCIP_OKAY);
}

static SCIP_DECL_NODESELSELECT(testSelect) { *selnode = NULL; return SCIP_OKAY; }
static SCIP_DECL_NODESELCOMP(testCompareNodes) { return 0; }
static SCIP_DECL_NODESELCOPY(copyTestNodesel);

static SCIP_RETCODE includeCopyNodesel(SCIP* scip, const char* name)
{
   SCIP_NODESEL* nodesel = NULL;
   SCIP_CALL( SCIPincludeNodeselBasic(scip, &nodesel, name, "copy order test", 0, 0,
      testSelect, testCompareNodes, NULL) );
   SCIP_CALL( SCIPsetNodeselCopy(scip, nodesel, copyTestNodesel) );
   return SCIP_OKAY;
}

static SCIP_DECL_NODESELCOPY(copyTestNodesel)
{
   SCIP_CALL( includeCopyNodesel(scip, SCIPnodeselGetName(nodesel)) );
   return SCIP_OKAY;
}

static SCIP_DECL_DISPOUTPUT(testDispOutput) { return SCIP_OKAY; }
static SCIP_DECL_DISPCOPY(copyTestDisp);

static SCIP_RETCODE includeCopyDisp(SCIP* scip, const char* name)
{
   SCIP_CALL( SCIPincludeDisp(scip, name, "copy order test", "d", SCIP_DISPSTATUS_AUTO,
      copyTestDisp, NULL, NULL, NULL, NULL, NULL, testDispOutput, NULL, 1, 0, 0, FALSE) );
   return SCIP_OKAY;
}

static SCIP_DECL_DISPCOPY(copyTestDisp)
{
   SCIP_CALL( includeCopyDisp(scip, SCIPdispGetName(disp)) );
   return SCIP_OKAY;
}

Test(pluginorder, copied_node_and_display_arrays_restore_ties)
{
   SCIP* source = NULL;
   SCIP* target = NULL;
   SCIP_Bool valid;

   cr_assert_eq(SCIPcreate(&source), SCIP_OKAY);
   cr_assert_eq(SCIPcreate(&target), SCIP_OKAY);
   cr_assert_eq(includeCopyNodesel(source, "source-z"), SCIP_OKAY);
   cr_assert_eq(includeCopyNodesel(source, "source-a"), SCIP_OKAY);
   cr_assert_eq(includeCopyDisp(source, "source-z"), SCIP_OKAY);
   cr_assert_eq(includeCopyDisp(source, "source-a"), SCIP_OKAY);
   cr_assert_eq(includeCopyNodesel(target, "existing"), SCIP_OKAY);
   cr_assert_eq(includeCopyDisp(target, "existing"), SCIP_OKAY);
   cr_assert_eq(SCIPsetIntParam(target, "display/width", 1), SCIP_OKAY);
   cr_assert_eq(SCIPcreateProbBasic(source, "source"), SCIP_OKAY);
   cr_assert_eq(SCIPcopyPlugins(source, target,
      FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, FALSE,
      FALSE, TRUE, FALSE, FALSE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &valid), SCIP_OKAY);
   cr_assert(valid);
   cr_assert_str_eq(target->set->nodesels[0]->name, "source-z");
   cr_assert_str_eq(target->set->nodesels[1]->name, "source-a");
   cr_assert_str_eq(target->set->nodesels[2]->name, "existing");
   cr_assert_str_eq(target->set->disps[0]->name, "source-z");
   cr_assert_str_eq(target->set->disps[1]->name, "source-a");
   cr_assert_str_eq(target->set->disps[2]->name, "existing");
   cr_assert(target->set->disps[0]->active);
   cr_assert(!target->set->disps[1]->active);
   cr_assert(!target->set->disps[2]->active);
   cr_assert_eq(SCIPfree(&target), SCIP_OKAY);
   cr_assert_eq(SCIPfree(&source), SCIP_OKAY);
}

static SCIP_DECL_BENDERSCOPY(copyTestBenders);
static SCIP_DECL_BENDERSGETVAR(testGetVar) { *mappedvar = NULL; return SCIP_OKAY; }
static SCIP_DECL_BENDERSCREATESUB(testCreateSub) { return SCIP_OKAY; }
static SCIP_DECL_BENDERSCUTEXEC(testCutExec) { *result = SCIP_DIDNOTRUN; return SCIP_OKAY; }
static SCIP_DECL_BENDERSCUTCOPY(copyTestCut);

static SCIP_RETCODE includeCopyCut(SCIP* scip, SCIP_BENDERS* benders, const char* name, SCIP_Bool copy)
{
   SCIP_BENDERSCUT* cut = NULL;
   SCIP_CALL( SCIPincludeBenderscutBasic(scip, benders, &cut, name, "copy order test", 0, FALSE,
      testCutExec, NULL) );
   if( copy )
   {
      SCIP_CALL( SCIPsetBenderscutCopy(scip, cut, copyTestCut) );
   }
   return SCIP_OKAY;
}

static SCIP_DECL_BENDERSCUTCOPY(copyTestCut)
{
   SCIP_CALL( includeCopyCut(scip, benders, SCIPbenderscutGetName(benderscut), TRUE) );
   return SCIP_OKAY;
}

static SCIP_RETCODE includeCopyBenders(SCIP* scip, const char* name)
{
   SCIP_BENDERS* benders = NULL;
   SCIP_CALL( SCIPincludeBendersBasic(scip, &benders, name, "copy order test", 0,
      FALSE, FALSE, FALSE, FALSE, testGetVar, testCreateSub, NULL) );
   SCIP_CALL( SCIPsetBendersCopy(scip, benders, copyTestBenders) );
   return SCIP_OKAY;
}

static SCIP_DECL_BENDERSCOPY(copyTestBenders)
{
   SCIP_BENDERS* target;
   SCIP_CALL( includeCopyBenders(scip, SCIPbendersGetName(benders)) );
   target = SCIPfindBenders(scip, SCIPbendersGetName(benders));
   SCIP_CALL( includeCopyCut(scip, target, "target-only", FALSE) );
   SCIP_CALL( SCIPactivateBenders(scip, target, 0) );
   return SCIP_OKAY;
}

Test(pluginorder, active_benders_copy_keeps_indices_unique)
{
   int state;
   for( state = 0; state < 3; ++state )
   {
      SCIP* source = NULL;
      SCIP* target = NULL;
      SCIP_BENDERS* existing;
      SCIP_BENDERS* first;
      SCIP_BENDERS* second;
      SCIP_BENDERS* later;
      SCIP_Bool valid;
      int indices[16];
      int nindices = 0;
      int p, c, i, j;

      cr_assert_eq(SCIPcreate(&source), SCIP_OKAY);
      cr_assert_eq(SCIPcreate(&target), SCIP_OKAY);
      cr_assert_eq(includeCopyBenders(source, "source-z"), SCIP_OKAY);
      cr_assert_eq(includeCopyBenders(source, "source-a"), SCIP_OKAY);
      for( p = 0; p < 2; ++p )
      {
         cr_assert_eq(includeCopyCut(source, source->set->benders[p], "cut-z", TRUE), SCIP_OKAY);
         cr_assert_eq(includeCopyCut(source, source->set->benders[p], "skipped", FALSE), SCIP_OKAY);
         cr_assert_eq(includeCopyCut(source, source->set->benders[p], "cut-a", TRUE), SCIP_OKAY);
      }
      cr_assert_eq(includeCopyBenders(target, "existing"), SCIP_OKAY);
      existing = SCIPfindBenders(target, "existing");
      cr_assert_eq(includeCopyCut(target, existing, "existing-cut", FALSE), SCIP_OKAY);
      cr_assert_eq(SCIPcreateProbBasic(source, "source"), SCIP_OKAY);
      cr_assert_eq(SCIPcreateProbBasic(target, "target"), SCIP_OKAY);
      cr_assert_eq(SCIPactivateBenders(source, SCIPfindBenders(source, "source-z"), 0), SCIP_OKAY);
      cr_assert_eq(SCIPactivateBenders(source, SCIPfindBenders(source, "source-a"), 0), SCIP_OKAY);
      cr_assert_eq(SCIPactivateBenders(target, existing, 0), SCIP_OKAY);
      if( state != 0 )
         sortPlugins(source->set, state == 2);
      cr_assert_eq(SCIPsetBoolParam(target, "benders/copybenders", TRUE), SCIP_OKAY);
      cr_assert_eq(SCIPcopyBenders(source, target, NULL, FALSE, &valid), SCIP_OKAY);
      /* Active Benders copies retain the API's existing validity result. */
      cr_assert(!valid);
      first = SCIPfindBenders(target, "source-z");
      second = SCIPfindBenders(target, "source-a");
      cr_assert_eq(first->regidx, SCIPfindBenders(source, "source-z")->regidx);
      cr_assert_eq(second->regidx, SCIPfindBenders(source, "source-a")->regidx);
      cr_assert_lt(first->regidx, second->regidx);
      cr_assert_lt(second->regidx, existing->regidx);
      cr_assert_neq(SCIPbendersComp(existing, first), 0);
      SCIPsetSortBenders(target->set);
      cr_assert_eq(target->set->benders[0], first);
      cr_assert_eq(target->set->benders[1], second);
      cr_assert_eq(target->set->benders[2], existing);
      for( p = 0; p < target->set->nbenders; ++p )
      {
         SCIP_BENDERS* tb = target->set->benders[p];
         SCIP_BENDERS* sb = SCIPfindBenders(source, tb->name);
         indices[nindices++] = tb->regidx;
         SCIPbendersSortBenderscuts(tb);
         for( c = 0; c < tb->nbenderscuts; ++c )
         {
            SCIP_BENDERSCUT* cut = tb->benderscuts[c];
            SCIP_BENDERSCUT* sourcecut = sb != NULL ? SCIPfindBenderscut(sb, cut->name) : NULL;
            indices[nindices++] = cut->regidx;
            if( sourcecut != NULL )
               cr_assert_eq(cut->regidx, sourcecut->regidx);
            if( c > 0 )
               cr_assert_lt(tb->benderscuts[c-1]->regidx, cut->regidx);
         }
      }
      cr_assert_eq(includeCopyBenders(target, "later"), SCIP_OKAY);
      later = SCIPfindBenders(target, "later");
      for( i = 0; i < nindices; ++i )
      {
         cr_assert_lt(indices[i], later->regidx);
         for( j = i+1; j < nindices; ++j )
            cr_assert_neq(indices[i], indices[j]);
      }
      cr_assert_eq(SCIPfree(&target), SCIP_OKAY);
      cr_assert_eq(SCIPfree(&source), SCIP_OKAY);
   }
}
