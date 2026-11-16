"""Native source-acceptance contracts; set SCIP_TEST_BINARY to the candidate CLI."""
import os
from pathlib import Path
import re
import subprocess

import pytest

BINARY = os.environ.get("SCIP_TEST_BINARY")
pytestmark = pytest.mark.skipif(not BINARY, reason="SCIP_TEST_BINARY required")


def run(tmp_path, body, solution=None, extra=()):
    model = tmp_path/"model.lp"
    model.write_text(body)
    commands = [f"read {model}", "set presolving onehotfloor enabled TRUE",
                "set limits nodes 0", "set limits time 30", *extra]
    if solution:
        point = tmp_path/"point.sol"
        point.write_text(solution)
        commands.append(f"read {point}")
    commands += ["optimize", "display statistics", "quit"]
    command = ["/home/sgusev/agent-tools/solver.sh", "45", BINARY]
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


def test_original_accepted_near_binary_point_keeps_weakened_bound(tmp_path):
    d = 5e-7
    objective = 3+8*d-8*d*d-200000*d*(1-d)
    solution = "\n".join(f"{v} {x:.17g}" for v, x in
                          [("a", 1-d), ("b", d), ("c", d), ("d", 1-d), ("z", objective-2.5e-7)])+"\n"
    output = run(tmp_path, ASSIGNMENT, solution)
    assert "acted=1" in output, output
    scalar = float(re.search(r"conditional_bound=([^ ]+)", output)[1])
    assert scalar < objective-2.5e-7 < 3
    assert "completion_credit=0" not in output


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
