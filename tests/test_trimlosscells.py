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

probe, publication, directory, output = (Path(x).resolve() for x in sys.argv[1:])
output.mkdir(parents=True, exist_ok=True)
env = {**os.environ, "OMP_NUM_THREADS": "1", "OPENBLAS_NUM_THREADS": "1"}


def run(label, args):
    text = subprocess.check_output(
        [str(Path.home() / "agent-tools/solver.sh"), "90", *map(str, args)], env=env, text=True
    )
    (output / (label + ".log")).write_text(text)
    return text


run("native-acceptance", [probe, "--selftest"])
published=run("persistent-adoption", [probe, "--adoption", directory / "tls12.nl"])
cert=dict(re.findall(r"(z|deltaq|maperror|safe)=([^\s]+)", published))
assert F(cert["safe"]) == F(cert["z"])-F(cert["deltaq"])-F(cert["maperror"])
assert F(cert["deltaq"])>0 and F(cert["maperror"])>0
expected=float(F(cert["safe"]))
while F(expected)>F(cert["safe"]): expected=math.nextafter(expected,-math.inf)
expected=math.nextafter(expected,-math.inf)
actual=float(re.search(r"work=\d+ bound=([^\s]+)",published).group(1))
assert actual==expected and actual<float(F(cert["z"]))
guard=run("incumbent-guard", [probe, "--publication-incumbent", directory / "tln7.nl"])
assert "refusal=incumbent below bound" in guard and "incumbent guard test passed" in guard
assert "[feature] name=trim-loss-cells applicable=1 acted=0 " in guard
scaled=run("default-scaled-publication", [probe, "--publication", directory / "tln7.nl"])
cert=dict(re.findall(r"(z|deltaq|maperror|safe)=([^\s]+)", scaled))
observed_line=next(line for line in scaled.splitlines() if line.startswith("PUBLICATION "))
observed=dict(re.findall(r"(internal|local|dual|scale|offset)=([^\s]+)", observed_line))
assert F(observed["scale"]) != 1 and F(observed["offset"]) == 0
internal=(F(cert["safe"])-F(observed["offset"]))/F(observed["scale"])
expected=float(internal)
while F(expected)>internal: expected=math.nextafter(expected,-math.inf)
expected=math.nextafter(expected,-math.inf)
assert float(observed["internal"]) == expected
printed=float(re.search(r"work=\d+ bound=([^\s]+)", scaled).group(1))
for name in ("local", "dual"):
    assert F(cert["z"])-F(1,1000) < F(observed[name]) <= F(printed)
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
    widths, demands, lower, width, knife = {
        "2": ([460, 570], [8, 7], 1700, 1900, 5),
        "4": ([330, 360, 385, 415], [8, 7, 12, 11], 1700, 1900, 5),
        "5": ([330, 360, 370, 415, 435], [12, 6, 15, 6, 9], 1800, 2000, 5),
        "6": ([330, 360, 380, 430, 490, 530], [8, 16, 12, 7, 14, 16], 2100, 2200, 5),
        "7": ([550, 630, 685, 720, 760, 810, 850], [8, 11, 15, 5, 8, 12, 6], 3200, 3400, 6),
        "12": ([350, 450, 550, 650, 700, 740, 800, 840, 910, 960, 1010, 1060],
               [10, 28, 48, 28, 40, 30, 21, 22, 8, 8, 9, 8], 2000, 2100, 5),
    }[name[3:]]
    assert scan["demand"] == demands and scan["knife"] == knife
    assert (scan["weights"], scan["width"]) in ((widths, width), ([1] * len(widths), knife))
    content_caps = {"2": [4, 3], "4": [4, 5, 4, 2], "5": [3, 5, 5, 4, 3],
                      "6": [2, 3, 3, 5, 3, 4], "7": [6, 5, 4, 4, 4, 4, 4],
                      "12": [6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1]}[name[3:]]
    for i, domains in enumerate(scan["content_domains"]):
        cap = content_caps[i] if name.startswith("tls") else knife
        assert all(domain == list(range(cap + 1)) for domain in domains)
    def compositions(length, remaining):
        if length == 0:
            yield ()
        else:
            for first in range(remaining + 1):
                for rest in compositions(length - 1, remaining - first):
                    yield (first, *rest)
    expected = {p for p in compositions(len(widths), knife)
                if lower <= sum(w * v for w, v in zip(widths, p)) <= width}
    assert set(map(tuple, scan["pattern_vectors"])) == expected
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

# A weakening larger than the native integral objective step must stay open.
result = run("integral-wide-open", [publication, directory / "tls7.nl", output / "tls7.point",
                                    float(F(proofs["tls7"]["cost"]) - F(15, 100)), 1, 1])
assert "publication integral=1" in result and "result status=20 " in result
# A safe frontier bound is not a fabricated feasible incumbent.
result = run("witness-free-open", [publication, directory / "tls12.nl", output / "tls12.point",
                                   proofs["tls12"]["baseline_bound"], 0, 1])
assert "stored=0 published=1" in result and "result status=20 " in result

control = proofs["tls7"]
result = run("nonintegral-open", [publication, directory / "tls7.nl", output / "tls7.point", control["baseline_bound"], 1, 0])
assert "publication integral=0" in result
assert "result status=20 " in result
values = dict(re.findall(r"(primal|dual)=([^ ]+)", result))
assert float(values["dual"]) < float(values["primal"])
# The baseline receives only the paid bound, even on a complete proof.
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
# On that same objective the candidate can close with the certified witness.
closed = run("nonintegral-completion", [probe, "--completion", directory / "tln7.nl"])
assert re.search(r"^\[trim-loss-cells\] work=.* exact=1$", closed, re.M)
bound = float(re.search(r"work=\d+ bound=([^\s]+)", closed).group(1))
assert F(bound) <= F(control["cost"]) < F(math.nextafter(bound, math.inf))
stopped = run("solution-limit", [probe, "--solution-limit", directory / "tln7.nl"])
assert "[trim-loss-cells] refusal=cancelled" in stopped
assert "[feature] name=trim-loss-cells applicable=1 acted=1 " in stopped
for case in ("better-incumbent", "completion-reserve"):
    paid = run(case, [probe, "--" + case, directory / "tln7.nl"])
    assert re.search(r"^\[trim-loss-cells\] work=.* exact=0$", paid, re.M)
    cert = dict(re.findall(r"(z|deltaq|maperror|safe)=([^\s]+)", paid))
    actual = float(re.search(r"PUBLICATION internal=([^\s]+)", paid).group(1))
    assert F(actual) <= F(cert["safe"]) == F(cert["z"]) - F(cert["deltaq"]) - F(cert["maperror"])
proofs["nonintegral-control"] = control
(output / "proofs.json").write_text(json.dumps(proofs, indent=2) + "\n")
print("12 native NL certificates, 288 labelled oracle models, refusal and native acceptance tests passed")
print("baseline: six optimal cutoff closures; nonintegral objective retains an open gap")
