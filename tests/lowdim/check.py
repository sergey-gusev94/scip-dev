"""Native publication/refusal regression checks; run with --binary and --scratch."""

import argparse
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("--binary", required=True)
parser.add_argument("--scratch", type=Path, required=True)
args = parser.parse_args()
args.scratch.mkdir(parents=True, exist_ok=True)


def solve(
    name,
    sense="minimize",
    row="x^2 - z <= 0",
    extra="",
    seed=None,
    fixed=False,
    affine=False,
):
    model = args.scratch / (name + ".cip")
    model.write_text(f"""STATISTICS
  Problem name : {name}
OBJECTIVE
  Sense : {sense}
VARIABLES
  [continuous] <x>: obj={-1 if affine else 0}, original bounds=[-1,1]
  [continuous] <z>: obj=1, original bounds=[-inf,+inf]
{("  [continuous] <fixed>: obj=13, original bounds=[1,1]" + chr(10)) if fixed else ""}CONSTRAINTS
  [nonlinear] <carrier>: {row.replace("x", "<x>").replace("z", "<z>")};
{extra + chr(10) if extra else ""}END
""")
    cmd = [
        args.binary,
        "-c",
        "set presolving lowdim enabled TRUE",
        "-c",
        "set limits time 60",
        "-c",
        f"read {model}",
    ]
    if fixed:
        cmd += ["-c", "set heuristics trivial freq -1"]
    if seed is not None:
        point = args.scratch / (name + ".sol")
        point.write_text(
            f"solution status: unknown\nobjective value: {seed}\nx 0\nz {seed}\n"
        )
        cmd += ["-c", f"read {point}"]
    cmd += ["-c", "optimize", "-c", "quit"]
    result = subprocess.run(
        ["/home/sgusev/agent-tools/solver.sh", "70", *cmd],
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=True,
    )
    (args.scratch / (name + ".log")).write_text(result.stdout)
    assert "ERROR" not in result.stdout, result.stdout
    match = re.search(
        r"\[feature\] name=low-dimension-engine applicable=([01]) acted=([01]) seconds=(\S+)",
        result.stdout,
    )
    assert match, result.stdout
    return result.stdout, tuple(map(int, match.group(1, 2))), float(match.group(3))


for name, sense, row in [
    ("epigraph", "minimize", "x^2 - z <= 0"),
    ("scaled_carrier", "minimize", "2*x^2 - 2*z <= 0"),
    ("hypograph", "maximize", "x^2 + z <= 0"),
]:
    text, activity, _ = solve(name, sense, row)
    assert activity == (1, 1), text
    assert "optimal solution found" in text

# These premise rows can be scaled or aggregated by later presolvers. There is
# no proved map from their accepted envelope back to the source, so no unpaid
# partial certificate may be published.
for name, extra in [
    ("gcd_row", "  [linear] <premise>: 6<x> <= 3;"),
    ("aggregated_row", "  [linear] <premise>: <x> == 0;"),
]:
    text, activity, seconds = solve(name, extra=extra)
    assert activity == (0, 0), text
    assert seconds <= 0.05, text

text, activity, _ = solve("incumbent_guard", seed=-1e-7)
assert activity[1] == 0, text
assert "stage=witness" in text, text
print(
    "native lowdim: closure, both objective senses, carrier scaling, incumbent guard and premise refusal passed"
)

text, activity, _ = solve("fixed_objective_units", fixed=True)
assert activity == (1, 1), text
assert "optimal solution found" in text
assert re.search(r"Primal Bound\s*:\s*\+1\.3000", text), text

text, activity, _ = solve("affine_objective", affine=True)
assert activity == (1, 1), text
assert re.search(r"Primal Bound\s*:\s*-2\.5000", text), text
