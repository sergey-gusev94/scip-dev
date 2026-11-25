"""CLI contract checks. Run with SCIP_BIN pointing at the feature build.

Each subprocess goes through the shared machine's bounded solver wrapper.
"""

import os
import platform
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
    assert "name=logspace applicable=1 acted=1" in out and "optimal solution found" in out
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
    assert "name=logspace applicable=1 acted=1" not in on and "[feature] name=logspace " not in off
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
    assert "name=logspace applicable=1 acted=1" in on
    assert value(on) == pytest.approx(value(off), rel=1e-5)


def test_large_count_coefficients_preserve_the_optimum(tmp_path):
    m = Model()
    m.hideOutput()
    n = m.addVar("n", "I", lb=10_000_000, ub=10_000_002)
    x = m.addVar("x", lb=1, ub=4)
    m.addCons(n * x >= 35_000_000)
    m.addCons(n * x <= 40_000_000)
    m.setObjective(3 * n + 2 * x)
    path = tmp_path / "large-count.cip"
    m.writeProblem(str(path))
    on, off = run(path), run(path, False)
    assert "name=logspace applicable=1 acted=1" in on
    assert "optimal solution found" in on and "optimal solution found" in off
    assert value(on) == pytest.approx(30_000_007, rel=1e-9)
    assert value(on) == pytest.approx(value(off), rel=1e-9)


@pytest.mark.parametrize("mode", [None, "repeated", "unchecked", "modifiable", "downward",
    pytest.param("sse-downward", marks=pytest.mark.skipif(platform.machine() != "x86_64",
                                                          reason="MXCSR is x86-64 only"))])
def test_transformed_candidate_auxiliary_completion(tmp_path, mode):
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
    args = [WRAPPER, "30", harness, str(path)]
    if mode is not None:
        args.append(mode)
    result = subprocess.run(args, capture_output=True, text=True, timeout=35)
    assert result.returncode == 0, result.stdout + result.stderr
    # Unsupported premises refuse; otherwise freeTransform permits a fresh
    # block with the same physical candidate.
    assert result.stdout.count("name=logspace applicable=1 acted=1") == (0 if mode is not None else 2)
    if mode in ("downward", "sse-downward"):
        # The platform check refuses before recognition.
        assert "name=logspace applicable=0 acted=0" in result.stdout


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
    assert result.stdout.count("name=logspace applicable=1 acted=1") == 2


@pytest.mark.parametrize("mode", ["restart", "reoptimization", "aggregation", "objective-aggregation"])
def test_logspace_presolve_lifecycle(tmp_path, mode):
    harness = os.environ.get("SCIP_LOGSPACE_HARNESS")
    if not harness:
        pytest.skip("set SCIP_LOGSPACE_HARNESS to the linked API test")
    m = Model()
    m.hideOutput()
    if mode in ("aggregation", "objective-aggregation"):
        b = m.addVar("b", "B")
        q = m.addVar("q", "B")
        n = m.addVar("n", lb=1, ub=2)
        v = m.addVar("v", lb=1, ub=4)
        t = m.addVar("t", lb=0)
        m.addCons(n == 1 + b)
        m.addCons(n * v**0.6 <= t)
        m.setObjective(q + t)
    else:
        x = m.addVar("x", "I", lb=1, ub=5)
        y = m.addVar("y", lb=1, ub=5)
        m.addCons(x * y >= 3.5)
        m.setObjective(3 * x + 2 * y)
    path = tmp_path / f"{mode}.cip"
    m.writeProblem(str(path))
    result = subprocess.run(
        [WRAPPER, "30", harness, str(path), mode],
        capture_output=True, text=True, timeout=35,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert result.stdout.count("name=logspace applicable=1 acted=1") == (mode != "reoptimization")
    if mode == "reoptimization":
        assert "name=logspace applicable=0 acted=0" in result.stdout


def test_adoption_checks_source_after_presolve_fixes_an_auxiliary(tmp_path):
    harness = os.environ.get("SCIP_LOGSPACE_HARNESS")
    if not harness:
        pytest.skip("set SCIP_LOGSPACE_HARNESS to the linked API test")
    m = Model()
    m.hideOutput()
    x = m.addVar("x", lb=1, ub=5)
    y = m.addVar("y", lb=1, ub=5)
    z = m.addVar("z", lb=-1, ub=1)
    m.addCons(x * y >= 3.5)
    m.addCons(10 * z >= 0, name="source-singleton")
    m.setObjective(3 * x + 2 * y + z)
    path = tmp_path / "adoption.cip"
    m.writeProblem(str(path))
    result = subprocess.run(
        [WRAPPER, "30", harness, str(path), "adoption"],
        capture_output=True,
        text=True,
        timeout=35,
    )
    assert result.returncode == 0, result.stdout + result.stderr


def test_direct_integer_table_includes_smallest_positive_interpretation(tmp_path):
    m = Model()
    m.hideOutput()
    n = m.addVar("n", "I", lb=1, ub=2)
    y = m.addVar("y", lb=0.5, ub=2)
    m.addCons(n * y == 1)
    m.setObjective(n + y)
    path = tmp_path / "direct_integer.cip"
    m.writeProblem(str(path))
    out = run(path)
    assert "name=logspace applicable=1 acted=1" in out
    assert value(out) == pytest.approx(2, abs=1e-5)


def test_submitting_nothing_keeps_nodes_and_lp_iterations_identical(tmp_path):
    m = Model()
    m.hideOutput()
    x = m.addVar("x", lb=-1, ub=1)
    y = m.addVar("y", lb=-1, ub=1)
    t = m.addVar("t", lb=-1, ub=1)
    m.addCons(x * y <= t)
    m.setObjective(t)
    path = tmp_path / "signed.cip"
    m.writeProblem(str(path))
    on = run(path)
    off = run(path, False)
    assert "name=logspace applicable=1 acted=1" not in on

    def measured(out):
        rows = [
            l.split(":")[1].split()[2]
            for l in out.splitlines()
            if l.startswith(
                (
                    "  primal LP ",
                    "  dual LP ",
                    "  lex dual LP ",
                    "  barrier LP ",
                    "  diving/probing LP",
                    "  strong branching ",
                )
            )
        ]
        return (
            value(out),
            re.findall(r"Dual Bound\s*:\s*([^\n]+)", out)[-1],
            re.findall(r"Solving Nodes\s*:\s*([^\n]+)", out)[-1],
            rows,
        )

    assert measured(on) == measured(off)


def test_changed_stored_linear_row_is_omitted(tmp_path):
    m = Model()
    m.hideOutput()
    x = m.addVar("x", lb=1, ub=10)
    y = m.addVar("y", lb=0.5, ub=2)
    m.addCons(x**1e-10 * y >= 1)
    m.setObjective(y)
    path = tmp_path / "small_slope.cip"
    m.writeProblem(str(path))
    on = run(path)
    off = run(path, False)
    assert "omitted changed stored row <logspace_row_0>" in on
    assert value(on) == pytest.approx(value(off), rel=1e-5)


def test_free_carrier_positivity_uses_the_source_row_allowance(tmp_path):
    m = Model()
    m.hideOutput()
    x = m.addVar("x", lb=1, ub=1.001)
    y = m.addVar("y", lb=1, ub=1.001)
    t = m.addVar("t", lb=-m.infinity())
    c = 1e-6 * (1 + 1e-11) / (1 - 1e-6 / (1 - 1e-6))
    m.addCons(c * x**0.5 * y**0.5 <= t)
    m.setObjective(t)
    path = tmp_path / "small_carrier.cip"
    m.writeProblem(str(path))
    out = run(path)
    assert "name=logspace applicable=1 acted=1" not in out


def test_cancelled_source_factors_keep_their_positive_domain(tmp_path):
    m = Model()
    m.hideOutput()
    x = m.addVar("x", lb=-1, ub=1)
    n = m.addVar("n", "I", lb=1, ub=2)
    y = m.addVar("y", lb=0.5, ub=1.5)
    m.addCons(x**2 * x**-2 <= n * y)
    m.addCons(n**0.5 * y**0.5 >= 0.5)
    m.setObjective(n + y)
    path = tmp_path / "cancelled_source_factor.cip"
    m.writeProblem(str(path))
    out = run(path)
    assert "name=logspace applicable=1 acted=1" not in out


def test_nonzero_linear_side_uses_its_source_acceptance(tmp_path):
    harness = os.environ.get("SCIP_LOGSPACE_HARNESS")
    if not harness:
        pytest.skip("set SCIP_LOGSPACE_HARNESS to the linked API test")
    m = Model()
    m.hideOutput()
    n = m.addVar("n", "I", lb=1, ub=2)
    y = m.addVar("y", lb=1, ub=2)
    v = m.addVar("v", lb=1, ub=2)
    t = m.addVar("t", lb=0)
    m.addCons(n * y >= 1)
    m.addCons(v - t <= -1e6)
    m.setObjective(t)
    path = tmp_path / "relative_linear_side.cip"
    m.writeProblem(str(path))
    result = subprocess.run(
        [WRAPPER, "30", harness, str(path), "linear"],
        capture_output=True, text=True, timeout=35,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert result.stdout.count("name=logspace applicable=1 acted=1") == 2


@pytest.mark.parametrize("sign", [1, -1])
def test_infinite_equality_side_uses_only_the_finite_direction(tmp_path, sign):
    path = tmp_path / "infinite_side.cip"
    path.write_text(f"""STATISTICS
  Problem name : infinite_side
OBJECTIVE
  Sense : minimize
VARIABLES
  [continuous] <x>: obj=-1, original bounds=[1,1000000000000]
  [continuous] <y>: obj=-1, original bounds=[1,1000000000000]
CONSTRAINTS
  [nonlinear] <c1>: {sign}*<x>*<y> == {sign}e21;
  [nonlinear] <c2>: 0.1*<x>*<y> >= 1e21;
END
""")
    off, on = run(path, False), run(path)
    assert "name=logspace applicable=1 acted=1" in on
    for output in (off, on):
        assert "optimal solution found" in output
        assert value(output) == pytest.approx(-2e12, rel=1e-9)


@pytest.mark.skipif(platform.machine() != "x86_64", reason="glibc x86-64 premise")
def test_interposed_pow_refuses(tmp_path):
    """The pow premise names glibc's own libm; a preloaded pow refuses."""
    harness = os.environ.get("SCIP_LOGSPACE_HARNESS")
    if not harness:
        pytest.skip("set SCIP_LOGSPACE_HARNESS to the linked API test")
    source = tmp_path / "pow.c"
    source.write_text("#include <math.h>\n#include <dlfcn.h>\ndouble pow(double x, double y)\n"
                      "{ double (*real)(double, double) = dlsym(RTLD_NEXT, \"pow\"); return real(x, y); }\n")
    library = tmp_path / "libpow.so"
    try:
        subprocess.run(["cc", "-shared", "-fPIC", "-O1", str(source), "-o", str(library), "-ldl"],
                       check=True, capture_output=True)
    except (OSError, subprocess.CalledProcessError):
        pytest.skip("no C compiler for the preload library")
    m = Model()
    m.hideOutput()
    x = m.addVar("x", lb=1, ub=5)
    y = m.addVar("y", lb=1, ub=5)
    m.addCons(x * y >= 3.5)
    m.setObjective(3 * x + 2 * y)
    path = tmp_path / "continuous.cip"
    m.writeProblem(str(path))
    env = {**os.environ, "LD_PRELOAD": str(library)}
    result = subprocess.run([WRAPPER, "30", harness, str(path)], capture_output=True, text=True,
                            timeout=35, env=env)
    # The harness then requires added rows and fails; the refusal is what counts.
    assert "name=logspace applicable=1 acted=1" not in result.stdout, result.stdout + result.stderr
    assert "name=logspace applicable=0 acted=0" in result.stdout

