"""End-to-end recognition and no-submit identity. Pass a built SCIP binary.

Run through slot.sh. Each of two sequential native solves uses solver.sh caps.
"""

import pathlib
import re
import subprocess
import sys
import tempfile

binary = pathlib.Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory(prefix="allocation-check-") as tmp:
    work = pathlib.Path(tmp)
    (work / "cost.lp").write_text("""Minimize
 obj: v + 100 z1 + 100 z2
Subject To
 demand: x1 + x2 = 1
 link1: x1 - z1 <= 0
 link2: x2 - z2 <= 0
 cost: - v + [ 1000 x1^2 + 1000 x2^2 ] <= 0
Bounds
 0 <= x1 <= 1
 0 <= x2 <= 1
 0 <= v
Binary
 z1 z2
End
""")
    results = []
    for on, efficacy in [(False, 1e6), (True, 1e6)]:
        settings = work / "settings.set"
        settings.write_text(
            "limits/time=20\nlimits/nodes=1\nparallel/maxnthreads=1\nlp/threads=1\n"
            "presolving/maxrounds=0\nnlhdlr/perspective/enabled=FALSE\n"
            f"separating/minefficacy={efficacy}\nseparating/minefficacyroot={efficacy}\n"
            f"nlhdlr/perspective/separateonly={'TRUE' if on else 'FALSE'}\n"
        )
        r = subprocess.run(
            [
                str(pathlib.Path.home() / "agent-tools/solver.sh"),
                "30",
                str(binary),
                "-s",
                str(settings),
                "-c",
                f"read {work / 'cost.lp'}",
                "-c",
                "set heuristics emphasis off",
                "-c",
                "optimize",
                "-c",
                "display statistics",
                "-c",
                "quit",
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        text = r.stdout
        assert "SCIP Status" in text, text
        stats = {}
        for key in ["SCIP Status", "Primal Bound", "Dual Bound", "Solving Nodes"]:
            stats[key] = re.search(r"^\s*" + key + r"\s*:\s*(.*)", text, re.M).group(1)
        stats["LP"] = [
            line.split(":", 1)[1].split()[1:3]
            for line in text.splitlines()
            if re.match(r"\s*(primal LP|dual LP)\s*:", line)
        ]
        activity = re.search(
            r"\[allocationprojection\] candidates=(\d+).*?rows=(\d+)", text
        )
        if on:
            assert activity and int(activity[1]) == 2, text
            assert (int(activity[2]) == 0) == (efficacy == 1e6), text
        results.append(stats)
    assert results[0] == results[1], results[:2]
print("production recognition and candidate/no-submit identity passed")
