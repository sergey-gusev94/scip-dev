# Neighborhood tours: main integration

Apply this patch to main when integrating the feature. The frozen baseline
does not contain reflection-rescue, so its source cannot be patched on this
baseline-based branch.

```diff
diff --git a/src/scip/presol_reflectionrescue.cpp b/src/scip/presol_reflectionrescue.cpp
--- a/src/scip/presol_reflectionrescue.cpp
+++ b/src/scip/presol_reflectionrescue.cpp
@@ -193,7 +193,8 @@ void plugins(SCIP* scip)
    const struct { const char* name; const char* parameter; } domain_events[] = {
       {"packingfloors", "constraints/packingfloors/enabled"},
       {"dualgap", "constraints/dualgap/enabled"},
-      {"frustratedcycles", "separating/frustratedcycles/enabled"}};
+      {"frustratedcycles", "separating/frustratedcycles/enabled"},
+      {"neighborhoodtours", "presolving/neighborhoodtours/enabled"}};
    for( int i = 0; i < SCIPgetNConshdlrs(scip); ++i )
    {
       SCIP_CONSHDLR* handler = SCIPgetConshdlrs(scip)[i];
```

The entry is conditional. The enabled event callback calls
`SCIPupdateLocalDualbound` and `SCIPupdateNodeLowerbound` and temporarily
changes `presolving/maxrestarts`. Do not put it in the unconditional event
allowlist. With the switch off, the handler subscribes to no events and
changes no bounds, rows, solutions or restart settings.

Resolve build-list and default-plugin registration overlaps by retaining
both main's plugins and neighborhood tours. Keep the feature default off;
do not merge main into the baseline-based decision-run branch.

Check the patched main-based build on reflection-rescue's activation witness
`autocorr_bern25-19` with main defaults, first with
`presolving/neighborhoodtours/enabled=FALSE`, then with it `TRUE`. Use the
native solve and the activity parser in `tools/check_activation.py` from
minlp-bench. The off arm must retain reflection-rescue activity. The on arm
must report reflection-rescue's refusal
`custom or active domain-changing event handler`; that conservative refusal
is the intended contract for an enabled handler that can change bounds.
Also check the unpatched merged build: it refuses in both arms, reproducing
the integration defect. The exact build identities and local results belong
in the topic's validation manifest.
