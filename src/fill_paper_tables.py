"""Write the certificate entries and the pivots into the marked regions of paper/recht_re_m4.tex.

Source: workspace/certificate_exact.json and workspace/ldlt_exact.json.  Safe to run repeatedly.
The result is checked by src/check_paper.py, which reads the LaTeX source back.
"""
import ast
import json
import re
from pathlib import Path

import sympy as sp

from check_paper import json_entries

ROOT = Path(__file__).resolve().parent.parent
TEX = ROOT / "paper" / "recht_re_m4.tex"
CERT = json.loads((ROOT / "workspace" / "certificate_exact.json").read_text(encoding="utf-8"))
LDL = json.loads((ROOT / "workspace" / "ldlt_exact.json").read_text(encoding="utf-8"))
BLOCKS = {"g": "A0_triv", "h": "A0_std", "t": "A1_triv", "s": "A1_std"}


def tex(e):
    """LaTeX for a parsed arithmetic expression, keeping its factored form."""
    if isinstance(e, ast.Constant):
        return str(e.value)
    if isinstance(e, ast.Name):
        return e.id
    if isinstance(e, ast.UnaryOp):
        o = e.operand
        is_sum = isinstance(o, ast.BinOp) and isinstance(o.op, (ast.Add, ast.Sub))
        return f"-({tex(o)})" if is_sum else "-" + tex(o)
    a, b = tex(e.left), tex(e.right)
    if isinstance(e.op, ast.Add):
        return f"{a}+{b}"
    if isinstance(e.op, ast.Sub):
        return f"{a}-{b}"
    par = lambda x, t: f"({t})" if isinstance(x, ast.BinOp) and isinstance(x.op, (ast.Add, ast.Sub)) else t
    if isinstance(e.op, ast.Mult):
        return par(e.left, a) + par(e.right, b)
    if isinstance(e.op, ast.Pow):
        return f"{par(e.left, a)}^{{{b}}}"
    sign = ""
    if a.startswith("-") and not (isinstance(e.left, ast.BinOp) and isinstance(e.left.op, (ast.Add, ast.Sub))):
        sign, a = "-", a[1:]
        if a.startswith("(") and a.endswith(")") and a.count("(") == 1:
            a = a[1:-1]
    return f"{sign}\\frac{{{a}}}{{{b}}}"


def conv(text):
    e = ast.parse(text, mode="eval").body
    if isinstance(e, ast.BinOp) and isinstance(e.op, ast.Div) and isinstance(e.left, ast.UnaryOp):
        inner = e.left.operand
        return f"-\\frac{{{tex(inner)}}}{{{tex(e.right)}}}"
    return tex(e)


def cert(sign):
    out = []
    for letter, block in BLOCKS.items():
        gram = CERT[f"{sign}:{block}"]["gram"]
        rows = [f"{letter}_{{{i}{j}}}&={conv(gram[i][j])}"
                for i in range(len(gram)) for j in range(i, len(gram))]
        out.append("\\begin{align*}\n" + "\\\\\n".join(rows) + "\n\\end{align*}\n")
    e = json_entries(sign)
    rows = [f"\\rho_{r}&={conv(str(sp.factor(e[f'rho{r}'])))}" for r in (0, 1)]
    out.append("\\begin{align*}\n" + "\\\\\n".join(rows) + "\n\\end{align*}\n")
    return "".join(out)


def pivots(sign):
    out = []
    for letter, block in BLOCKS.items():
        b = LDL[f"{sign}:{block}"]
        out.append(f"\\medskip\\noindent\\emph{{Matrix ${letter}$.}}\n")
        for q in range(b["rank"]):
            d = b["D_in_s"][q]
            lists = [", ".join(str(a) if a >= 0 else f"$-${-a}" for a in d[k]) for k in ("num", "den")]
            out.append(f"\\pivot{{{letter}}}{{{q + 1}}}{{{b['perm'][q]}}}{{{lists[0]}}}{{{lists[1]}}}\n")
    return "".join(out)


t = TEX.read_text(encoding="utf-8")
for sign in "UL":
    for kind, body in (("CERT", cert(sign)), ("PIVOTS", pivots(sign))):
        t, k = re.subn(rf"(% BEGIN {kind} {sign}\n).*?(% END {kind} {sign}\n)",
                       lambda m: m.group(1) + body + m.group(2), t, flags=re.S)
        assert k == 1
TEX.write_text(t, encoding="utf-8", newline="\n")
