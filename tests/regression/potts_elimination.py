#!/usr/bin/env python3
"""Exercise the actual default-plugin integration against exact finite optima.

Usage: python tests/regression/potts_elimination.py /path/to/bin/scip
The caller can supply --baseline to check deterministic disabled equivalence.
This test does not use elapsed solve time as evidence.
"""
import argparse
import itertools
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile


def model(path, unary, edges, sense="minimize", extra=None, perturb=False, variable="integer", gauge=True):
    n, q = len(unary), len(unary[0])
    terms = ["7"]
    for g in range(n):
        for a in range(q):
            if unary[g][a]:
                terms.append(f"({unary[g][a]}*<x{g*q+a}>)")
    for (g, h), weight in edges.items():
        for a in range(q):
            for b in range(q):
                # Nonconstant row/column potentials exercise the exact Potts gauge.
                cost = weight * (a == b) + (a - 2 * b if gauge else 0)
                if perturb and g == 0 and h == 1 and a == 1 and b == 2:
                    cost += 1
                if cost:
                    terms.append(f"({cost}*<x{g*q+a}>*<x{h*q+b}>)")
    lines = ["STATISTICS", "  Problem name : potts-test", "OBJECTIVE", f"  Sense : {sense}", "VARIABLES"]
    lines += [f"  [{variable}] <x{i}>: obj=0, original bounds=[0,1]" for i in range(n*q)]
    lines += ["  [continuous] <z>: obj=1, original bounds=[-100000,100000]", "CONSTRAINTS"]
    lines += [f"  [linear] <g{g}>: " + "+".join(f"<x{g*q+a}>" for a in range(q)) + " == 1;" for g in range(n)]
    lines += ["  [nonlinear] <obj>: " + "+".join(terms) + "-<z> == 0;"]
    if extra:
        lines += [extra]
    lines += ["END"]
    path.write_text("\n".join(lines) + "\n")
    values = []
    for labels in itertools.product(range(q), repeat=n):
        if extra and labels[0] != 0:
            continue
        value = 7 + sum(unary[g][a] for g, a in enumerate(labels))
        value += sum(w*(labels[g] == labels[h]) + (labels[g] - 2*labels[h] if gauge else 0) for (g, h), w in edges.items())
        if perturb and labels[0] == 1 and labels[1] == 2:
            value += 1
        values.append(value)
    return (min if sense == "minimize" else max)(values)


def solve(binary, path, enabled=False):
    settings = path.with_suffix(".set")
    settings.write_text("lp/threads = 1\nparallel/maxnthreads = 1\nlimits/time = 20\nlimits/nodes = 1000\nrandomization/randomseedshift = 0\nrandomization/permutationseed = 0\nrandomization/lpseed = 0\n"
                        + f"presolving/pottselimination/enabled = {'TRUE' if enabled else 'FALSE'}\n")
    run = subprocess.run([str(binary), "-s", str(settings), "-c", f"read {path}", "-c", "optimize",
                          "-c", "display statistics", "-c", "quit"], text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, timeout=30,
                         env={**os.environ, **{key: "1" for key in ["OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"]}})
    if run.returncode:
        raise AssertionError(run.stdout)
    if re.search(r"(?im)^.*(?:ERROR:|unknown parameter|error reading)", run.stdout):
        raise AssertionError(run.stdout)
    def field(name):
        match = re.search(r"^\s*" + name + r"\s*:\s*([^\n]+)", run.stdout, re.M)
        if not match:
            raise AssertionError(f"missing {name}:\n{run.stdout}")
        return match.group(1).strip()
    status = field("SCIP Status")
    if "optimal solution found" not in status:
        raise AssertionError(run.stdout)
    objective = float(field("Primal Bound").split()[0])
    bound = float(field("Dual Bound").split()[0])
    nodes = field("Solving Nodes")
    # LP statistics contain a floating time column. Keep counts, excluding time.
    lpsection = run.stdout.split("LP                 :", 1)[1].split("NLP relaxation", 1)[0]
    iterations = re.findall(r"^\s*(primal LP|dual LP|lex dual LP|barrier LP|resolve instable|diving/probing LP|strong branching|conflict analysis)\s*:\s*([^\n]+)", lpsection, re.M)
    counts = [(name, int(row.split()[1]), int(row.split()[2])) for name, row in iterations]
    return (status, objective, bound, nodes, counts), run.stdout


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("scip", type=Path)
    parser.add_argument("--baseline", type=Path)
    args = parser.parse_args()
    rng = random.Random(619)
    checked = 0
    with tempfile.TemporaryDirectory(prefix="scip-potts-") as directory:
        root = Path(directory)
        for case in range(12):
            n, q = 3 + case % 3, 2 + case % 2
            unary = [[rng.randrange(-5, 6) for _ in range(q)] for _ in range(n)]
            edges = {(i, i+1): rng.choice([-3,-2,-1,1,2,3]) for i in range(n-1)}
            if case % 3 == 0:
                edges[(0, n-1)] = -2
            path = root / f"case{case}.cip"
            sense = "maximize" if case % 2 else "minimize"
            expected = model(path, unary, edges, sense, variable="binary" if case % 3 else "integer")
            actual, output = solve(args.scip, path, True)
            assert actual[1:3] == (expected, expected), (case, expected, output)
            assert "pottselimination: exact objective" in output, output
            checked += 1
            if case < 4:
                off, offout = solve(args.scip, path)
                assert "pottselimination: exact objective" not in offout
                assert off == solve(args.scip, path)[0]
                if args.baseline:
                    assert off == solve(args.baseline, path)[0], (case, off, solve(args.baseline, path)[0])
        path = root / "canonical.cip"
        unary = [[g,g,g] for g in range(5)]
        edges = {(i,i+1): (-1 if i%2 else 3) for i in range(4)}
        expected = model(path, unary, edges, gauge=False)
        actual, output = solve(args.scip, path, True)
        assert actual[1:3] == (expected, expected), output
        assert "label quotient 1" in output, output
        checked += 1
        unary = [[1,0,2], [0,2,-1], [1,-2,3]]
        edges = {(0,1):2, (1,2):-3}
        for name, extra, perturb in [("side", "  [linear] <extra>: <x0> == 1;", False),
                                     ("nonpotts", None, True)]:
            path = root / f"{name}.cip"
            expected = model(path, unary, edges, extra=extra, perturb=perturb)
            actual, output = solve(args.scip, path, True)
            assert actual[1:3] == (expected, expected), output
            assert "pottselimination: exact objective" not in output, output
            checked += 1
        path = root / "zero-log.cip"
        expected = model(path, unary, edges)
        path.write_text(path.read_text().replace("-<z> == 0;", "+0*log(<x0>+1)-<z> == 0;"))
        actual, output = solve(args.scip, path, True)
        assert actual[1:3] == (expected, expected), output
        assert "pottselimination: exact objective" not in output, output
        checked += 1
    print(f"Potts native integration: {checked} exact optimum/refusal cases passed; disabled checks passed")


if __name__ == "__main__":
    main()
