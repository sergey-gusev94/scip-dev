"""CLI contract checks. Run with SCIP_BIN pointing at the feature build.

Each subprocess goes through the shared machine's bounded solver wrapper.
"""

import os
import re
import subprocess
from pathlib import Path

import pytest
from pyscipopt import Model

BIN = os.environ.get("SCIP_BIN")
pytestmark = pytest.mark.skipif(
    not BIN, reason="set SCIP_BIN to the feature executable"
)
WRAPPER = str(Path.home() / "agent-tools/solver.sh")


def run(path, on=True, solution=None):
    args = [
        WRAPPER,
        "30",
        BIN,
        "-c",
        f"read {path}",
        "-c",
        f"set presolving logspace enabled {str(on).upper()}",
        "-c",
        "set limits time 20",
    ]
    if solution:
        args += ["-c", f"read {solution}"]
    args += ["-c", "optimize", "-c", "display statistics", "-c", "quit"]
    p = subprocess.run(
        args,
        capture_output=True,
        text=True,
        timeout=35,
        env={**os.environ, "OMP_NUM_THREADS": "1", "OPENBLAS_NUM_THREADS": "1"},
    )
    assert p.returncode == 0, p.stdout + p.stderr
    assert "ERROR:" not in p.stderr, p.stderr
    return p.stdout


def value(text):
    return float(re.findall(r"Primal Bound\s*:\s*([+\-\d.eE]+)", text)[-1])


def test_addition_preserves_original_objective_and_incoming_solution(tmp_path):
    m = Model()
    m.hideOutput()
    x = m.addVar("x", "I", lb=1, ub=5)
    y = m.addVar("y", "I", lb=1, ub=5)
    m.addCons(x * y >= 3.5)
    m.setObjective(3 * x + 2 * y)
    path = tmp_path / "product.cip"
    m.writeProblem(str(path))
    sol = tmp_path / "incoming.sol"
    sol.write_text("x 2\ny 2\n")
    out = run(path, solution=sol)
    assert "acted=1" in out and "optimal solution found" in out
    assert value(out) == pytest.approx(10)
    assert "feasible solution given by solution candidate storage" in out


def test_zero_code_and_cancellation_refuse_without_modification(tmp_path):
    m = Model()
    m.hideOutput()
    n = m.addVar("n", lb=0, ub=3)
    v = m.addVar("v", lb=1, ub=2)
    b = m.addVar("b", "B")
    c = m.addVar("c", "B")
    t = m.addVar("t", lb=0)
    m.addCons(n == b + 2 * c)
    m.addCons(n * v**0.6 <= t)
    m.setObjective(t)
    path = tmp_path / "zero.cip"
    m.writeProblem(str(path))
    on = run(path)
    off = run(path, False)
    assert "acted=1" not in on and "[feature]" not in off
    assert value(on) == value(off) == 0


def test_private_count_graph_matches_original(tmp_path):
    m = Model()
    m.hideOutput()
    n = m.addVar("n", lb=1, ub=4)
    v = m.addVar("v", lb=1, ub=4)
    z = m.addVar("z", lb=1, ub=4)
    b = m.addVar("b", "B")
    c = m.addVar("c", "B")
    t = m.addVar("t", lb=0)
    m.addCons(n == 1 + b + 2 * c)
    m.addCons(n * z >= 4)
    m.addCons(v >= z)
    m.addCons(n * v**0.6 <= t)
    m.setObjective(t)
    path = tmp_path / "count.cip"
    m.writeProblem(str(path))
    on = run(path)
    off = run(path, False)
    assert "acted=1" in on
    assert value(on) == pytest.approx(value(off), rel=1e-5)


def test_transformed_candidate_auxiliary_completion(tmp_path):
    harness = os.environ.get("SCIP_LOGSPACE_HARNESS")
    if not harness:
        pytest.skip("set SCIP_LOGSPACE_HARNESS to the linked API test")
    m = Model()
    m.hideOutput()
    x = m.addVar("x", lb=1, ub=5)
    y = m.addVar("y", lb=1, ub=5)
    m.addCons(x * y >= 3.5)
    m.setObjective(3 * x + 2 * y)
    path = tmp_path / "continuous.cip"
    m.writeProblem(str(path))
    result = subprocess.run(
        [WRAPPER, "30", harness, str(path)], capture_output=True, text=True, timeout=35
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert result.stdout.count("acted=1") == 2  # freeTransform permits a fresh block


def test_accepted_premises_have_containing_log_allowances(tmp_path):
    harness = os.environ.get("SCIP_LOGSPACE_HARNESS")
    if not harness:
        pytest.skip("set SCIP_LOGSPACE_HARNESS to the linked API test")
    m = Model()
    m.hideOutput()
    x = m.addVar("x", lb=0, ub=3e-6)
    y = m.addVar("y", lb=0, ub=3e-6)
    z = m.addVar("z", lb=1, ub=2)
    m.addCons(z <= 1e6 * x)
    m.addCons(z <= 1e6 * y)
    m.addCons(y <= x)
    m.addCons(x * y >= 1e-13)
    m.setObjective(x + y + z)
    path = tmp_path / "allowance.cip"
    m.writeProblem(str(path))
    result = subprocess.run(
        [WRAPPER, "30", harness, str(path), "tolerance"],
        capture_output=True,
        text=True,
        timeout=35,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert result.stdout.count("acted=1") == 2
