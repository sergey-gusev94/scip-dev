"""Native source-acceptance contracts; set SCIP_TEST_BINARY to the candidate CLI."""
import math
import os
from pathlib import Path
import re
import subprocess

import pytest

BINARY = os.environ.get("SCIP_TEST_BINARY")
# Override the wrapper for another checkout or machine. Its first argument is
# the wall-clock cap; the campaign wrapper also imposes a 5 GiB address-space cap.
WRAPPER = os.environ.get("SCIP_TEST_WRAPPER", str(Path.home()/"agent-tools"/"solver.sh"))
pytestmark = pytest.mark.skipif(not BINARY, reason="SCIP_TEST_BINARY required")


def run(tmp_path, body, solution=None, extra=()):
    model = tmp_path/"model.lp"
    model.write_text(body)
    commands = [f"read {model}", "set presolving onehotfloor enabled TRUE",
                "set limits nodes 0", "set limits time 30",
                "set presolving partitionpatterns enabled FALSE", "set heuristics emphasis off", *extra]
    if solution:
        point = tmp_path/"point.sol"
        point.write_text(solution)
        commands.append(f"read {point}")
    commands += ["optimize", "display solution", "display statistics", "quit"]
    command = [WRAPPER, "45", BINARY]
    for text in commands:
        command += ["-c", text]
    p = subprocess.run(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       timeout=50, env=dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1"))
    assert p.returncode == 0, p.stdout
    assert "ERROR" not in p.stdout and "not available" not in p.stdout, p.stdout
    return p.stdout


ASSIGNMENT = """Minimize
 obj: z
Subject To
 item1: a + b = 1
 item2: c + d = 1
 bin1: a + c = 1
 bin2: b + d = 1
 cost: [ 7 a * c + 3 a * d + 3 b * c + 7 b * d - 100000 a * b - 100000 c * d ] - z <= 0
Bounds
 z free
Binary
 a b c d
End
"""


def test_paid_assignment_bound_is_refused(tmp_path):
    d = 5e-7
    objective = 3+8*d-8*d*d-200000*d*(1-d)
    solution = "\n".join(f"{v} {x:.17g}" for v, x in
                          [("a", 1-d), ("b", d), ("c", d), ("d", 1-d), ("z", objective-2.5e-7)])+"\n"
    output = run(tmp_path, ASSIGNMENT, solution, ["set presolving onehotfloor gridbound FALSE"])
    assert "applicable=1 acted=0" in output, output
    assert "paid_bound_refused=1" in output
    assert "conditional_bound=" not in output and "attainer_stored=" not in output


def test_default_grid_bound_installs_below_accepted_point(tmp_path):
    d = 5e-7
    objective = 3+8*d-8*d*d-200000*d*(1-d)
    solution = "\n".join(f"{v} {x:.17g}" for v, x in
                          [("a", 1-d), ("b", d), ("c", d), ("d", 1-d), ("z", objective-2.5e-7)])+"\n"
    # The grid bound is on by default, so this test sets no switch.
    output = run(tmp_path, ASSIGNMENT, solution,
                 ["set limits nodes 1",
                  # Other presolvers would solve this small model before the root.
                  "set presolving emphasis off", "set presolving onehotfloor maxrounds 1",
                  "set presolving maxrounds 1"])
    assert "accepted as candidate" in output, output
    assert "pending=1" in output and "installed=1 reason=installed" in output, output
    assert "applicable=1 acted=1" in output, output
    paid = float(re.search(r"paid_bound=(\S+)", output).group(1))
    dual = float(re.search(r"Dual Bound\s*:\s*(\S+)", output).group(1))
    assert 2.5 < paid <= objective-2.5e-7 and dual >= paid, output


def test_grid_bound_pays_outward_integrality_radius(tmp_path):
    # Binary64 0.999999 passes SCIP's integrality test at feastol 1e-6, although its
    # distance to 1 exceeds the tolerance.
    d = 1e-6
    objective = 3+8*d-8*d*d-200000*d*(1-d)
    solution = "\n".join(f"{v} {x:.17g}" for v, x in
                          [("a", 1-d), ("b", d), ("c", d), ("d", 1-d), ("z", objective-2.5e-7)])+"\n"
    output = run(tmp_path, ASSIGNMENT, solution,
                 ["set presolving onehotfloor gridbound TRUE", "set limits nodes 1",
                  "set presolving emphasis off", "set presolving onehotfloor maxrounds 1",
                  "set presolving maxrounds 1"])
    assert "accepted as candidate" in output, output
    assert "pending=1" in output and "installed=1 reason=installed" in output, output
    paid = float(re.search(r"paid_bound=(\S+)", output).group(1))
    dual = float(re.search(r"Dual Bound\s*:\s*(\S+)", output).group(1))
    primal = float(re.search(r"Primal Bound\s*:\s*(\S+)", output).group(1))
    assert paid <= objective-2.5e-7 and paid <= primal and dual >= paid, output


def test_nonzero_side_noise_branch_refuses(tmp_path):
    huge = 2**50
    body = f"""Minimize
 obj: z
Subject To
 item: x + y = 1
 bin1: {huge} x <= {huge-1}
 bin2: {huge} y <= {huge}
 cost: [ x * y ] - z <= 0
Bounds
 z free
Binary
 x y
End
"""
    output = run(tmp_path, body, "x 1\ny 0\nz 0\n",
                 ["set numerics feastol 1e-17", "set constraints linear advanced checkrelmaxabs TRUE"])
    assert "name=onehotfloor applicable=0 acted=0" in output, output


def test_original_fixed_domain_refuses(tmp_path):
    body = ASSIGNMENT.replace(" z free", " z free\n a = 0")
    output = run(tmp_path, body)
    assert "name=onehotfloor applicable=0 acted=0" in output, output


def test_maximization_refuses(tmp_path):
    output = run(tmp_path, ASSIGNMENT.replace("Minimize", "Maximize"))
    assert "name=onehotfloor applicable=0 acted=0" in output, output


@pytest.mark.parametrize("premise", ["item1: 2 a + 2 b = 2",
                                      "item1: a + b + c - d = 0"])
def test_scaled_or_unsupported_aggregated_premise_refuses(tmp_path, premise):
    # No mapped presolved-row envelope is assumed. A scaled or aggregated
    # premise outside the exact unit-row grid/DAG grammar must stay inert.
    output = run(tmp_path, ASSIGNMENT.replace("item1: a + b = 1", premise))
    assert "name=onehotfloor applicable=0 acted=0" in output, output


DAG = """Minimize
 obj: z
Subject To
 source: a + b = 1
 middle1: -a + c = 0
 middle2: -b + d = 0
 sink: -c - d = -1
 cost: 2 a + 5 b + 3 c + d + [ 2 a * c - 3 b * d ] - z <= 0
Bounds
 z free
Binary
 a b c d
End
"""


def test_complete_path_stores_attainer_and_solves_in_presolve(tmp_path):
    output = run(tmp_path, DAG)
    assert "attainer_stored=1" in output and "conditional_bound=3 completed=1" in output
    assert "presolving solved problem" in output
    assert re.search(r"Primal Bound\s*:\s*[+]?3[.]0+e[+]00", output)
    assert re.search(r"Dual Bound\s*:\s*[+]?3[.]0+e[+]00", output)


def test_lower_incumbent_refuses_before_attainer_storage(tmp_path):
    output = run(tmp_path, DAG, "a 0\nb 1\nc 0\nd 1\nz 2.9999995\n")
    assert "reason=refused completed=0" in output
    assert "conditional_bound=" not in output and "attainer_stored=" not in output
    assert "applicable=1 acted=0" in output


def test_shifted_path_one_ulp_lower_incumbent_refuses(tmp_path):
    optimum = 2**30+3
    incumbent = math.nextafter(optimum, -math.inf)
    assert optimum-incumbent > 1e-9
    body = DAG.replace("- z <= 0", f"- z <= {-2**30}")
    output = run(tmp_path, body, f"a 0\nb 1\nc 0\nd 1\nz {incumbent:.17g}\n")
    assert "reason=refused completed=0" in output, output
    assert "attainer_stored=" not in output and "conditional_bound=" not in output
    assert "applicable=1 acted=0" in output


def test_exact_witness_outside_carrier_domain_refuses(tmp_path):
    output = run(tmp_path, DAG.replace("z free", "-100 <= z <= 2.9999995"))
    assert "reason=refused completed=0" in output
    assert "conditional_bound=" not in output and "attainer_stored=" not in output
    assert "applicable=1 acted=0" in output


@pytest.mark.parametrize("capacity", ["4 a + 2 c <= 4", "2 a + 2 c <= 2"])
def test_admitted_scaled_grid_publishes_no_paid_bound(tmp_path, capacity):
    body = ASSIGNMENT.replace("bin1: a + c = 1", "bin1: "+capacity).replace(
        "bin2: b + d = 1", "bin2: "+capacity.replace("a", "b").replace("c", "d"))
    output = run(tmp_path, body, extra=["set presolving onehotfloor gridbound FALSE", "set limits nodes 1"])
    assert "applicable=1 acted=0" in output and "paid_bound_refused=1" in output
    assert "conditional_bound=" not in output


def test_supplied_equal_objective_incumbent_finishes_on_exact_witness(tmp_path):
    output = run(tmp_path, DAG, "a 0\nb 0.9999995\nc 0\nd 0.9999995\nz 3\n")
    assert "accepted as candidate" in output, output
    # SCIP may replace the supplied point. A completion must end on the exact
    # witness, never on the original near-binary point with the same objective.
    assert "conditional_bound=3 completed=1" in output, output
    values = dict((name, float(value)) for name, value in re.findall(
        r"^(a|b|c|d|z)\s+([+-]?[0-9.eE+-]+)\s", output, re.M))
    assert {name: values.get(name, 0) for name in ("a", "b", "c", "d", "z")} == {
        "a": 0, "b": 1, "c": 0, "d": 1, "z": 3}, output


def test_near_binary_duplicate_cannot_authorize_exact_cutoff(tmp_path):
    output = run(tmp_path, DAG, "a 0\nb 0.9999999999\nc 0\nd 0.9999999999\nz 3\n")
    assert "accepted as candidate" in output, output
    assert "reason=refused completed=0" in output
    assert "applicable=1 acted=0" in output
    assert "conditional_bound=" not in output and "attainer_stored=" not in output


def test_stricter_objective_limit_cannot_authorize_exact_cutoff(tmp_path):
    output = run(tmp_path, DAG, extra=["set limits objective 2.5"])
    assert "reason=refused completed=0" in output, output
    assert "applicable=1 acted=0" in output
    assert "conditional_bound=" not in output and "attainer_stored=" not in output
