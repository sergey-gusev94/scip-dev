"""Accepted-point regressions for role ownership and publication allowances.

The scaled-eigen and selector-copy constructions follow the code panel's toys.
"""

from pathlib import Path


def generate(out):
    source = Path(__file__).with_name("data")
    base = (source / "physical-alias.cip").read_text()
    values = (source / "physical-alias.values").read_text()
    for role in ["flux", "fuel", "shared", "average"]:
        text = base
        point_text = values
        if role in ["fuel", "average"]:
            lines = [line for line in text.splitlines() if " <alias" not in line]
            text = "\n".join(lines) + "\n"
            target = "k00" if role == "fuel" else "average"
            text = text.replace(
                "END",
                f" [nonlinear] <role_alias>: 0.0000000000000008881784197001252*(<{target}>-<b00>) == 0;\nEND",
            )
        elif role == "shared":
            text = (
                "\n".join(
                    line.replace("<b01>", "<b00>") if " <alias" in line else line
                    for line in text.splitlines()
                )
                + "\n"
            )
        if role == "fuel":
            text = text.replace(
                "original bounds=[-100,+inf]", "original bounds=[0,+inf]"
            )
            text = text.replace(
                "<k00>: obj=0, original bounds=[0,+inf]",
                "<k00>: obj=0, original bounds=[-100,+inf]",
            )
            point = {
                line.split()[0]: float(line.split()[1]) for line in values.splitlines()
            }
            fuel = [[1.2, 1.195, 1.190], [1.190, 1.185, 1.180]]
            power = [[0.5, 0.5, 1.0], [0.5, 0.5, 0.0]]
            for i in range(2):
                for t in range(3):
                    point[f"k{i}{t}"] = fuel[i][t]
                    point[f"p{i}{t}"] = power[i][t] / fuel[i][t]
            point["lambda"] = point["average"] = fuel[0][-1]
            point_text = "".join(f"{name} {value!r}\n" for name, value in point.items())
        (out / f"alias-{role}.cip").write_text(text)
        (out / f"alias-{role}.values").write_text(point_text)

    def write(name, variables, rows, point):
        text = "STATISTICS\nOBJECTIVE\n Sense : minimize\nVARIABLES\n"
        text += "\n".join(variables) + "\nCONSTRAINTS\n" + "\n".join(rows) + "\nEND\n"
        (out / (name + ".cip")).write_text(text)
        (out / (name + ".values")).write_text(
            "".join(f"{key} {value!r}\n" for key, value in point.items())
        )

    variables = []
    rows = []

    def var(name, lb=0, ub="+inf", binary=False):
        variables.append(
            f" [ {'integer' if binary else 'continuous'} ] <{name}>: obj={-1 if name == 'lambda' else 0}, original bounds=[{lb},{1 if binary else ub}]".replace(
                "[ ", "["
            ).replace(" ]", "]")
        )

    def row(name, body, sense="== 0"):
        rows.append(f" [nonlinear] <{name}>: {body} {sense};")

    for mixed in [False, True]:
        variables = []
        rows = []
        point = {}
        rate = 2.0**-30

        var("lambda")
        for i in range(2):
            count = 1 if mixed and i == 1 else 200
            for t in range(3):
                var(f"k{i}{t}", 0.12)
                var(f"p{i}{t}")
                fuel = 1.2 * (1 + count * 5e-7) - (t * rate if i == 0 else 0)
                point[f"k{i}{t}"] = fuel
                point[f"p{i}{t}"] = 1 / fuel if i == 0 else 0.0
                row(f"peak{i}{t}", f"<k{i}{t}>*<p{i}{t}>", "<= 2")
                if t < 2:
                    row(
                        f"burn{i}{t}",
                        f"<k{i}{t + 1}>-<k{i}{t}>+{rate!r}*<k{i}{t}>*<p{i}{t}>",
                    )
            for j in range(count):
                var(f"f{i}_{j}", binary=True)
                var(f"c{i}_{j}", -10, 10)
                row(f"alias{i}_{j}", f"<c{i}_{j}>-<f{i}_{j}>")
                point[f"f{i}_{j}"] = float(j == 0)
                point[f"c{i}_{j}"] = float(j == 0) + 5e-7
            amount = ""
            assignment = "+".join(f"<f{i}_{j}>" for j in range(count))
            if mixed and i == 1:
                var("donor", binary=True)
                var("amount")
                row("amount_cap", "<amount>-1.2*<donor>", "<= 0")
                row("donor_cap", "<amount>-<k02>", "<= 0")
                point.update(donor=0.0, amount=0.0)
                amount = "-<amount>"
                assignment += " +<donor>"
            row(f"assign{i}", assignment, "== 1")
            row(
                f"reload{i}",
                f"<k{i}0>-"
                + "-".join(f"1.2*<c{i}_{j}>" for j in range(count))
                + amount,
            )
            row(f"eigen{i}", f"<lambda>*<p{i}2>-<k{i}2>*<p{i}2>")
        for t in range(3):
            row(f"norm{t}", f"<k0{t}>*<p0{t}>+<k1{t}>*<p1{t}>", "== 1")
        point["lambda"] = point["k02"]
        write("fresh-mixed" if mixed else "fresh-only", variables, rows, point)

    for kind, scale in [(3, 1e-4), (2, 1e-2), (2, 1e-5)]:
        variables = []
        rows = []
        point = {}
        error = 0.999e-6
        rate = 2.0**-20 if kind == 3 else 0.1
        var("lambda")
        for i in range(2):
            for t in range(2):
                var(f"k{i}{t}", 0.1, 10)
                var(f"p{i}{t}", 0.5 if kind == 2 and t == 0 else 0, 100)
            var(f"f{i}", binary=True)
            var(f"y{i}", binary=True)
            row(f"node{i}", f"<f{i}>+<y{i}>", "== 1")
            point[f"f{i}"] = 1.0
            point[f"y{i}"] = 0.0
            if kind == 3:
                var(f"z{i}", 0, 10)
                row(f"cap{i}", f"<z{i}>-1.2*<y{i}>", "<= 0")
                point[f"z{i}"] = 0.0
            else:
                var(f"x{i}", -1, 2)
                row(f"copy{i}", f"{scale!r}*(<x{i}>-<y{i}>)")
                point[f"x{i}"] = error / scale
        terminal = (1.2 + error - rate * (1 + error) + error) / (
            1 - (error / scale if kind == 2 else 0)
        )
        initial = terminal + rate * (1 + error) - error
        for i in range(2):
            amount = f"<z{i}>" if kind == 3 else f"<x{i}>*<k{1 - i}1>"
            row(f"reload{i}", f"<k{i}0>-1.2*<f{i}>-" + amount)
            row(f"burn{i}", f"<k{i}1>-<k{i}0>+{rate!r}*<k{i}0>*<p{i}0>")
            for t in range(2):
                row(f"peak{i}{t}", f"<k{i}{t}>*<p{i}{t}>", "<= 1.5")
            es = scale if kind == 3 else 1.0
            row(f"eigen{i}", f"{es!r}*(<lambda>*<p{i}1>-<k{i}1>*<p{i}1>)")
            point.update(
                {
                    f"k{i}0": initial,
                    f"k{i}1": terminal,
                    f"p{i}0": (1 + error) / initial,
                    f"p{i}1": (1 + error) / terminal,
                }
            )
        for t in range(2):
            row(f"norm{t}", f"0.5*<k0{t}>*<p0{t}>+0.5*<k1{t}>*<p1{t}>", "== 1")
        point["lambda"] = (
            terminal + error / (scale if kind == 3 else 1.0) / point["p01"]
        )
        name = (
            "edge-eigen"
            if kind == 3
            else "edge-copy"
            if scale == 1e-2
            else "edge-copy-refuse"
        )
        write(name, variables, rows, point)
