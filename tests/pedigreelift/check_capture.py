"""Run with: python3 tests/pedigreelift/check_capture.py SCIP SCRATCH_DIRECTORY.

The NL reader represents 0.5*x as a constant-variable product. This fixture
pins capture before binary-square simplification, scoring modes, refusal and
one-shot activity over restarts. Certificate arithmetic has a separate C++ test.
"""

import pathlib
import re
import subprocess
import sys

binary, scratch = sys.argv[1:]
scratch = pathlib.Path(scratch)
scratch.mkdir(parents=True, exist_ok=True)
model = scratch / "scaled.cip"
model.write_text("""STATISTICS
  Problem name     : scaled
  Variables        : 3 (3 binary, 0 integer, 0 implicit integer, 0 continuous)
  Constraints      : 1 initial, 1 maximal
OBJECTIVE
  Sense            : minimize
VARIABLES
  [binary] <x>: obj=-1, original bounds=[0,1]
  [binary] <y>: obj=1, original bounds=[0,1]
  [binary] <c>: obj=0, original bounds=[0,1]
CONSTRAINTS
  [nonlinear] <q>: (<x>)^2 + (<y>)^2 + (<c>)^2 + (0.5*<x>)*(2*<c>) + (0.5*<y>)*(2*<c>) <= 1;
END
""")
for scoring in ("n", "a", "g"):
    settings = scratch / "capture.set"
    settings.write_text(
        "presolving/pedigreelift/enabled = TRUE\n"
        f"constraints/nonlinear/violscale = {scoring}\n"
        "limits/time = 60\nlimits/memory = 4096\nlp/threads = 1\n"
    )
    out = subprocess.run(
        [
            binary,
            "-s",
            str(settings),
            "-c",
            f"read {model}",
            "-c",
            "optimize",
            "-c",
            "quit",
        ],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    markers = re.findall(
        r"^\[feature\] name=pedigreelift applicable=1 acted=1 seconds=[0-9.]+$",
        out,
        re.MULTILINE,
    )
    assert len(markers) == 1, out
    assert "optimal solution found" in out, out
print("native scaled capture and all nonlinear scoring modes passed")
model.write_text(model.read_text().replace("<= 1;", "+ 0.01*<x>*<y> <= 1;"))
out = subprocess.run(
    [
        binary,
        "-s",
        str(settings),
        "-c",
        f"read {model}",
        "-c",
        "optimize",
        "-c",
        "quit",
    ],
    capture_output=True,
    text=True,
    check=True,
).stdout
assert re.search(
    r"^\[feature\] name=pedigreelift applicable=0 acted=0 seconds=[0-9.]+$",
    out,
    re.MULTILINE,
), out
assert "optimal solution found" in out, out
print("native non-quarter refusal passed")

# Both infinity directions must refuse; negative finite sides still certify.
base = model.read_text().replace("+ 0.01*<x>*<y> <= 1;", "<= 1;")
for side, acted in (("1e20", 0), ("-1e20", 0), ("-0.25", 1)):
    model.write_text(base.replace("<= 1;", f"<= {side};"))
    out = subprocess.run(
        [binary, "-s", str(settings), "-c", f"read {model}", "-c", "optimize", "-c", "quit"],
        capture_output=True, text=True, check=True,
    ).stdout
    assert re.search(rf"name=pedigreelift applicable={acted} acted={acted} seconds=", out), out
print("native infinite-side refusals and negative finite side passed")
