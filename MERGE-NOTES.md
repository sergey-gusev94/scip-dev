# Option zonotopes integration

Apply this patch to main when merging the feature. Reflection-rescue audits
rowless constraint handlers against a closed allowlist; the frozen baseline
does not contain that presolver, so this change cannot live in its source here.

```diff
diff --git a/src/scip/presol_reflectionrescue.cpp b/src/scip/presol_reflectionrescue.cpp
--- a/src/scip/presol_reflectionrescue.cpp
+++ b/src/scip/presol_reflectionrescue.cpp
@@ -179 +179,3 @@
-   const char* rowless[] = {"integral", "exactsol", "fixedvar", "benders", "benderslp", "countsols", "components", nullptr};
+   /* optionzonotopes only captures data. Its constraint-handler callbacks
+    * never change bounds, rows or solutions, with either switch setting. */
+   const char* rowless[] = {"integral", "exactsol", "fixedvar", "benders", "benderslp", "countsols", "components", "optionzonotopes", nullptr};
```

The unconditional entry is intentional. The handler owns no constraints,
always returns feasible from check/enforcement, adds no locks, and only reads
the model during capture. Its exit releases captured references and prints
diagnostics. The separate root separator can publish relaxation rows after
presolve; it neither registers an event handler nor alters the original model.
No event-handler allowlist entry is needed.

Validate the merged result with reflection-rescue's activation witness
`autocorr_bern25-19` under main defaults, with option zonotopes off and on.
Use `tools/check_activation.py`'s native solve and activity parser. Keep this
feature default off and do not merge main into the decision-run branch.
