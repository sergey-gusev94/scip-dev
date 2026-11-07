"""Generate small original-row models; no MINLPLib files are required."""

import sys
from pathlib import Path

out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
for kind, duplicate, variant in [
    (1, False, ""),
    (2, False, ""),
    (3, False, ""),
    (3, True, "-duplicate"),
    (1, False, "-scaled"),
    (2, False, "-zero-loss"),
    (2, False, "-late"),
    (3, False, "-near"),
]:
    vs = []
    rs = []

    def var(name, lb=0, ub="+inf", obj=0, typ="continuous", vs=vs):
        vs.append(f"  [{typ}] <{name}>: obj={obj}, original bounds=[{lb},{ub}]")

    def row(name, body, sense="== 0", linear=False, rs=rs):
        body = body.replace("*<", " <") if linear else body
        rs.append(
            f"  [{'linear' if linear else 'nonlinear'}] <{name}>: {body} {sense};"
        )

    var("lambda", obj=-1)
    for i in range(2):
        for t in range(3):
            var(f"k{i}{t}", 0 if kind == 1 else 0.12)
            floor = (
                0
                if kind == 1
                or variant == "-zero-loss"
                or (variant == "-late" and (i != 0 or t != 1))
                else 0.01
            )
            var(f"p{i}{t}", floor)
    for t in range(3):
        for i in range(2):
            row(
                f"e{i}{t}",
                f"<lambda>*<p{i}{t}>-0.5*<p0{t}>*<k0{t}>-0.5*<p1{t}>*<k1{t}>",
            )
            row(f"peak{i}{t}", f"<p{i}{t}>*<k{i}{t}>", "<= 0.6")
            if t < 2:
                rate = (
                    "0.000000000931322574615478515625"
                    if variant == "-near"
                    else "0.125"
                )
                row(f"b{i}{t}", f"<k{i}{t + 1}>-<k{i}{t}>+{rate}*<p{i}{t}>*<k{i}{t}>")
        row(f"n{t}", f"<p0{t}>*<k0{t}>+<p1{t}>*<k1{t}>", "== 1")
    if kind == 1:
        var("average", -10, 10)
    for i in range(2):
        var(f"f{i}", 0, 1, typ="integer")
        donors = range(1) if kind == 1 or variant == "-late" else range(2)
        for j in donors:
            var(f"y{i}{j}", 0, 1, typ="integer")
        row(
            f"assign{i}",
            f"<f{i}>+" + "+".join(f"<y{i}{j}>" for j in donors),
            "== 1",
            True,
        )
        if kind == 1:
            amount = f"<y{i}0>*<average>"
        elif kind == 2:
            amount = "+".join(f"<y{i}{j}>*<k{j}2>" for j in donors)
        else:
            for j in donors:
                var(f"z{i}{j}")
                row(
                    f"cap{i}{j}",
                    f"<z{i}{j}>-1.2*<y{i}{0 if duplicate else j}>",
                    "<= 0",
                    True,
                )
                row(f"donor{i}{j}", f"<z{i}{j}>-<k{j}2>", "<= 0", True)
            amount = "+".join(f"<z{i}{j}>" for j in donors)
        body = f"<k{i}0>-1.2*<f{i}>-(" + amount + ")"
        if variant == "-scaled":
            body = "0.0000002384185791015625*(" + body + ")"
        row(f"reload{i}", body)
    if kind == 1:
        row("fresh", "<f0>+<f1>", "== 1", True)
        row("old", "<y00>+<y10>", "== 1", True)
        row("average", "<average>-<f0>*<k02>-<f1>*<k12>")
    name = f"f{kind}" + variant
    (out / (name + ".cip")).write_text(
        "STATISTICS\nOBJECTIVE\n  Sense : minimize\nVARIABLES\n"
        + "\n".join(vs)
        + "\nCONSTRAINTS\n"
        + "\n".join(rs)
        + "\nEND\n"
    )

from edge_fixtures import generate

generate(out)

# A dense epigraph inequality must be refused without rational row capture.
(out / "epigraph.cip").write_text(
    "STATISTICS\nOBJECTIVE\n  Sense : minimize\nVARIABLES\n"
    "  [continuous] <carrier>: obj=-1, original bounds=[0,+inf]\n"
    + "\n".join(f"  [integer] <x{i}>: obj=0, original bounds=[0,1]" for i in range(12))
    + "\nCONSTRAINTS\n  [linear] <budget>: "
    + "+".join(f"<x{i}>" for i in range(12))
    + " == 1;\n  [nonlinear] <epigraph>: "
    + "+".join(f"<x{i}>*<x{j}>" for i in range(12) for j in range(12))
    + "-<carrier> <= 0;\nEND\n"
)

# Equivalent small-core versions of the review's pad-under/pad-over fixtures.
base = (out / "f2.cip").read_text()
for name, count in [("pad-under", 50), ("pad-over", 70)]:
    variables = "\n".join(
        f"  [continuous] <pad{i}>: obj=0, original bounds=[0,+inf]" for i in range(1000)
    )
    body = "+".join(f"<pad{i}>" for i in range(1000))
    rows = "\n".join(f"  [nonlinear] <padrow{j}>: {body} == 1;" for j in range(count))
    text = base.replace("CONSTRAINTS\n", variables + "\nCONSTRAINTS\n")
    (out / (name + ".cip")).write_text(text.replace("\nEND\n", "\n" + rows + "\nEND\n"))
