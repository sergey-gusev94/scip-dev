"""Run the native adapter driver and baseline cutoff regression.

Usage: python3 tests/test_trimlosscells.py PROBE BASELINE_PUBLICATION NL_DIR OUT_DIR
The two executables are built against the candidate and pinned baseline,
respectively. OUT_DIR is scratch, outside the checkout.
"""
from fractions import Fraction as F
from pathlib import Path
import json
import math
import os
import re
import subprocess
import sys

probe, publication, directory, output = map(Path, sys.argv[1:])
output.mkdir(parents=True, exist_ok=True)
env = {**os.environ, "OMP_NUM_THREADS": "1", "OPENBLAS_NUM_THREADS": "1"}


def run(label, args):
    text = subprocess.check_output(
        [str(Path.home() / "agent-tools/solver.sh"), "90", *map(str, args)], env=env, text=True
    )
    (output / (label + ".log")).write_text(text)
    return text


run("native-acceptance", [probe, "--selftest"])
run("persistent-adoption", [probe, "--adoption", directory / "tls12.nl"])
targets = {
    "tln2": ([15, 15], 2, 5, 2),
    "tln4": ([12] * 4, 34, 8, 2),
    "tln5": ([15] * 5, 78, 10, 2),
    "tln6": ([16] * 6, 51, 15, 2),
    "tln7": ([15] * 7, 94, 14, 4),
    "tln12": ([48] * 12, 63, 86, 9),
    "tls2": ([8, 7], 2, 5, 2),
    "tls4": ([8, 7, 4, 2], 34, 8, 2),
    "tls5": ([9, 6, 6, 3, 2], 78, 10, 2),
    "tls6": ([9, 9, 8, 7, 4, 2], 51, 15, 2),
    "tls7": ([9, 9, 9, 8, 8, 6, 5], 94, 14, 4),
    "tls12": ([9] * 9 + [8] * 3, 63, 86, 12),
}
proofs = {}
for name, (caps, patterns, rolls, slots) in targets.items():
    text = run(name, [probe, "--test", directory / (name + ".nl")])
    proof = json.loads(next(line[6:] for line in text.splitlines() if line.startswith("PROOF ")))
    scan = json.loads(next(line[5:] for line in text.splitlines() if line.startswith("SCAN ")))
    assert scan["accepted"] and sorted(scan["caps"], reverse=True) == caps
    assert scan["patterns"] == patterns
    exact = F(rolls) + sum((F(j / 10) for j in range(1, slots + 1)), F(0))
    assert F(proof["cost"]) == exact
    assert proof["verdicts"][-1] == [rolls, slots, True]
    assert proof["work"] <= 10**10 and proof["seconds"] <= 5
    if name == "tln12":
        assert proof["verdicts"][:-1] == [
            [86, 5, False], [86, 6, False], [87, 5, False],
            [86, 7, False], [87, 6, False], [88, 5, False],
            [86, 8, False], [87, 7, False], [88, 6, False],
        ]
    # The public baseline driver uses NL column indices; the native adapter's
    # capture order follows SCIP's variable groups instead.
    point = [None] * len(proof["point"])
    for variable, value in zip(proof["names"], proof["point"]):
        point[int(variable[1:])] = str(float(F(value)))
    assert all(v is not None for v in point)
    path = output / (name + ".point")
    path.write_text(str(len(point)) + "\n" + "\n".join(point) + "\n")
    safe = math.nextafter(float(exact - F(proof["delta"])), -math.inf)
    proof["baseline_bound"] = safe
    proofs[name] = proof
    if name in ("tls5", "tls6", "tls7", "tls12", "tln7", "tln12"):
        result = run(name + "-baseline", [publication, directory / (name + ".nl"), path, safe, 1, 1])
        assert re.search(r"result status=1 .*checked=1 stored=1 published=1", result)

control = proofs["tls7"]
result = run("nonintegral-open", [publication, directory / "tls7.nl", output / "tls7.point", control["baseline_bound"], 1, 0])
assert "publication integral=0" in result
assert "result status=20 " in result
values = dict(re.findall(r"(primal|dual)=([^ ]+)", result))
assert float(values["dual"]) < float(values["primal"])
# A structurally admitted objective that remains nonintegral under the
# default scaling rules must retain its certified open interval as well.
text = run("nonintegral-native", [probe, "--test-nonintegral", directory / "tln7.nl"])
control = json.loads(next(line[6:] for line in text.splitlines() if line.startswith("PROOF ")))
point = [None] * len(control["point"])
for variable, value in zip(control["names"], control["point"]):
    point[int(variable[1:])] = str(float(F(value)))
assert all(v is not None for v in point)
path = output / "nonintegral-native.point"
path.write_text(str(len(point)) + "\n" + "\n".join(point) + "\n")
safe = math.nextafter(float(F(control["cost"]) - F(control["delta"])), -math.inf)
result = run("nonintegral-default-scaling", [publication, directory / "tln7.nl", path, safe, 1, 2])
assert "publication integral=0" in result and "result status=20 " in result
values = dict(re.findall(r"(primal|dual)=([^ ]+)", result))
assert float(values["dual"]) < float(values["primal"])
proofs["nonintegral-control"] = control
(output / "proofs.json").write_text(json.dumps(proofs, indent=2) + "\n")
print("12 native NL certificates, 288 labelled oracle models, refusal and native acceptance tests passed")
print("baseline: six optimal cutoff closures; nonintegral objective retains an open gap")
