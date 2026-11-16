"""Native publication/refusal regression checks; run with --binary and --scratch."""

import argparse
from pathlib import Path
import re
import subprocess
import shutil

parser = argparse.ArgumentParser()
parser.add_argument("--binary", required=True)
parser.add_argument("--scratch", type=Path, required=True)
args = parser.parse_args()
args.scratch.mkdir(parents=True, exist_ok=True)
solver_sh = shutil.which("solver.sh") or str(Path.home() / "agent-tools/solver.sh")
assert Path(solver_sh).is_file(), "solver.sh must be on PATH or in ~/agent-tools"


def solve(
    name,
    sense="minimize",
    row="x^2 - z <= 0",
    extra="",
    seed=None,
    seed_x=0,
    fixed=False,
    affine=False,
    offset=0,
    extra_vars="",
    settings=(),
):
    model = args.scratch / (name + ".cip")
    model.write_text(f"""STATISTICS
  Problem name : {name}
OBJECTIVE
  Sense : {sense}
  Offset : {offset}
VARIABLES
  [continuous] <x>: obj={-1 if affine else 0}, original bounds=[-1,1]
  [continuous] <z>: obj=1, original bounds=[-inf,+inf]
{(extra_vars + chr(10)) if extra_vars else ""}{("  [continuous] <fixed>: obj=13, original bounds=[1,1]" + chr(10)) if fixed else ""}CONSTRAINTS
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
    for setting in settings:
        cmd += ["-c", setting]
    if fixed or seed is not None:
        cmd += ["-c", "set heuristics trivial freq -1"]
    if seed is not None:
        point = args.scratch / (name + ".sol")
        point.write_text(
            f"solution status: unknown\nobjective value: {offset + seed}\nx {seed_x}\nz {seed}\n"
        )
        cmd += ["-c", f"read {point}"]
    cmd += ["-c", "optimize", "-c", "quit"]
    result = subprocess.run(
        [solver_sh, "70", *cmd],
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

# This incumbent is accepted at feastol but lies below the proved bound by
# more than the objective epsilon. A one-ULP allowance is too large at 1e8.
from fractions import Fraction

text, activity, _ = solve("large_offset", offset=1e8)
assert activity == (1, 1), text
proof = re.search(r"lowdim rational objective: lower=(\S+) witness=(\S+)", text)
assert proof, text
assert Fraction(proof[2]) - Fraction(proof[1]) <= Fraction(1, 10**9), text
text, activity, _ = solve("large_offset_incumbent", offset=1e8, seed=-1e-8)
assert activity[1] == 0 and "stage=witness" in text, text

text, activity, _ = solve("fixed_objective_units", fixed=True)
assert activity == (1, 1), text
assert "optimal solution found" in text
assert re.search(r"Primal Bound\s*:\s*\+1\.3000", text), text

text, activity, _ = solve(
    "distinct_columns",
    row="2*(x^2 + (<y> - 1)^2) - 2*z <= 0",
    extra_vars="  [continuous] <y>: obj=0, original bounds=[-1,1]",
)
assert activity == (1, 1), text
objective = re.search(r"Primal Bound\s*:\s*(\S+)", text)
assert objective and abs(float(objective[1])) <= 1e-9, text

text, activity, _ = solve("affine_objective", affine=True)
assert activity == (1, 1), text
assert re.search(r"Primal Bound\s*:\s*-2\.5000", text), text

# The complete objective is exactly 2-k(x), but a binary64 objective cache can
# lose the constant between large opposing physical objective terms. A claimed
# closure must agree with the native reported value as well as the exact proof.
model = args.scratch / "objective_cancellation.cip"
model.write_text("""STATISTICS
  Problem name : objective_cancellation
OBJECTIVE
  Sense : minimize
  Offset : 2
VARIABLES
  [continuous] <y>: obj=1099511627776, original bounds=[0.5,0.5]
  [continuous] <z>: obj=1, original bounds=[-inf,+inf]
  [continuous] <u>: obj=-1099511627776, original bounds=[0.5,0.5]
  [continuous] <x>: obj=0, original bounds=[-1,1]
CONSTRAINTS
  [nonlinear] <carrier>: -1099511627776*<y> + 1099511627776*<u> - 1e-6*(1+2*(<x>^2)^0.5+1.25*<x>^2)*exp(-2*(<x>^2)^0.5) - <z> <= 0;
END
""")
command = [
    args.binary,
    "-c",
    "set presolving lowdim enabled TRUE",
    "-c",
    "set limits time 60",
    "-c",
    "set heuristics trivial freq -1",
    "-c",
    f"read {model}",
    "-c",
    "presolve",
    "-c",
    "quit",
]
text = subprocess.run(
    [solver_sh, "70", *command],
    text=True,
    stdout=subprocess.PIPE,
    stderr=subprocess.STDOUT,
    check=True,
).stdout
(args.scratch / "objective_cancellation.log").write_text(text)
assert "ERROR" not in text, text
assert "stage=reported-objective" in text, text
assert "lowdim certificate:" not in text, text

# A tied or slightly better tolerance-feasible incumbent is not the exact
# witness. Storage of another solution cannot authorize closing on that best.
for sense, sign in (("minimize", -1), ("maximize", 1)):
    for constant in ("0", "1/3"):
        row = f"{constant} + x^2 {"-" if sign < 0 else "+"} z <= 0"
        seed_value = 0 if constant == "0" else -sign * (1 / 3)
        text, activity, _ = solve(
            f"best_witness_{sense}_{constant.replace('/', '_')}",
            sense=sense, row=row, seed=seed_value, seed_x=1e-4,
        )
        assert "lowdim certificate:" not in text, text

# A retained carrier at the same physical inputs must stay on the exact
# feasible side. This binary64 value is immediately below the outward 1/3
# witness and satisfies SCIP's tolerance, but not the stored exact row.
below_third = float.fromhex("0x1.5555555555555p-2")
assert Fraction(below_third) < Fraction(1, 3)
for sense, seed_value in (("minimize", below_third), ("maximize", -below_third)):
    text, activity, _ = solve(
        f"retained_inward_third_{sense}", sense=sense,
        row="1/3 + x^2 - z <= 0" if sense == "minimize" else "1/3 + x^2 + z <= 0",
        seed=seed_value, seed_x=0,
    )
    assert activity[0] == 1, text
    assert "lowdim certificate:" not in text, text

# Same physical coordinates and a higher carrier supply a separately certified
# stored witness, even when SCIP's epsilon prevents replacing that incumbent.
for sense, seed_value in (("minimize", 3.5e-10), ("maximize", -3.5e-10)):
    text, activity, _ = solve(
        f"same_inputs_slack_{sense}", sense=sense,
        row="x^2 - z <= 0" if sense == "minimize" else "x^2 + z <= 0",
        seed=seed_value,
    )
    assert activity == (1, 1), text

text, activity, _ = solve(
    "strong_duality_disabled", settings=("set misc allowstrongdualreds FALSE",)
)
assert activity == (0, 0) and "lowdim certificate:" not in text, text

guards = Path(args.binary).with_name("lowdim_guard_test")
assert guards.is_file(), "build the lowdim_guard_test CMake target"
subprocess.run(
    [solver_sh, "70", str(guards), str(args.scratch)],
    check=True,
)
