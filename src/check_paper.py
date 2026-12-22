"""Exact checks of the formulas printed in paper/recht_re_m4.tex.

The entries are read back from the LaTeX source, never from the generator, and compared with
workspace/certificate_exact.json.  The 30 scalar equations of the paper and the pivots are then
checked with the entries read from the LaTeX source.

usage: check_paper.py [U|L|text|core]      (no argument: all parts, run as parallel processes)
  core  the same equations with entries taken from the JSON file (does not need the paper)
"""
import itertools
import json
import re
import subprocess
import sys
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parent.parent
TEX = ROOT / "paper" / "recht_re_m4.tex"
n, s = sp.symbols("n s")
CERT = json.loads((ROOT / "workspace" / "certificate_exact.json").read_text(encoding="utf-8"))
LDL = json.loads((ROOT / "workspace" / "ldlt_exact.json").read_text(encoding="utf-8"))
BLOCKS = {"g": "A0_triv", "h": "A0_std", "t": "A1_triv", "s": "A1_std"}


def is_zero(e):
    return sp.cancel(sp.together(e)) == 0


def json_entries(sign):
    out = {}
    for letter, block in BLOCKS.items():
        gram = CERT[f"{sign}:{block}"]["gram"]
        for i, j in itertools.product(range(len(gram)), repeat=2):
            out[f"{letter}{i}{j}"] = sp.sympify(gram[i][j], locals={"n": n})
    q0 = sp.sympify(CERT[f"{sign}:A0_sym2"]["gram"][0][0], locals={"n": n})
    q1 = sp.sympify(CERT[f"{sign}:A1_sym2"]["gram"][0][0], locals={"n": n})
    out["rho0"] = sp.factor(q0 / (n * (n - 1) * (n - 2) * (n - 3)))
    out["rho1"] = sp.factor(sp.cancel(q1 / ((n - 1) * (n - 2) * (n - 3) * (n - 4))))
    return out


# ---------------------------------------------------------------- reading LaTeX

def group(t, i):
    depth = 0
    for j in range(i, len(t)):
        depth += (t[j] == "{") - (t[j] == "}")
        if depth == 0:
            return t[i + 1:j], j + 1
    raise ValueError(t)


def tex_to_sym(t):
    t = re.sub(r"\\[dt]frac", r"\\frac", t)
    t = re.sub(r"\\(?:bigl|bigr|left|right|,|;|!|quad)", "", t)
    while "\\frac" in t:
        i = t.rindex("\\frac")
        a, j = group(t, i + 5)
        b, k = group(t, j)
        t = f"{t[:i]}(({a})/({b})){t[k:]}"
    t = re.sub(r"\^\{(\d+)\}", r"**\1", t)
    t = re.sub(r"\^(\d)", r"**\1", t)
    t = re.sub(r"\s+", "", t)
    if not re.fullmatch(r"[n0-9+\-*/()]+", t):
        raise ValueError(f"unparsed LaTeX: {t}")
    t = re.sub(r"(?<=[n)])(?=[n(])", "*", t)
    t = re.sub(r"(?<=\d)(?=[n(])", "*", t)
    t = re.sub(r"(?<=\))(?=\d)", "*", t)
    return sp.sympify(t, locals={"n": n})


def section(sign, kind):
    tex = TEX.read_text(encoding="utf-8")
    m = re.search(rf"% BEGIN {kind} {sign}\n(.*?)% END {kind} {sign}\n", tex, re.S)
    return m.group(1)


def tex_entries(sign):
    out = {}
    for m in re.finditer(r"([ghts])_\{(\d)(\d)\}\s*&=\s*(.*?)(?=\\\\|,?\s*\\end\{|&\s*[ghts]_)",
                         section(sign, "CERT"), re.S):
        c, i, j, body = m.groups()
        body = body.strip().rstrip("&,. ")
        assert f"{c}{i}{j}" not in out
        out[f"{c}{i}{j}"] = out[f"{c}{j}{i}"] = tex_to_sym(body)
    for r, body in re.findall(r"\\rho_(\d)\s*&=\s*(.*?)(?=\\\\|,?\s*\\end\{|&\s*\\rho)",
                              section(sign, "CERT"), re.S):
        out[f"rho{r}"] = tex_to_sym(body.strip().rstrip("&,. "))
    return out


# ---------------------------------------------------------------- the 30 equations

def overlap(u, v, m):
    return [16, -8 * (m - 3), 8 * (m - 2) * (m - 3)][len(set(u) & set(v))]


def K0(c, u, v):
    """Coefficient of u^* A_0 v; u, v are words (strings of letters)."""
    if len(u) == 2 and u[0] == u[1] or len(v) == 2 and v[0] == v[1]:
        return 0
    if not u and not v:
        return c["g00"]
    if not u or not v:
        return c["g01"]
    d = lambda i, j: (1 if u[i] == v[j] else 0) - 1 / n
    std = c["h00"] * d(0, 0) + c["h01"] * (d(0, 1) + d(1, 0)) + c["h11"] * d(1, 1)
    return c["g11"] + std / (n - 1) + c["rho0"] * overlap(u, v, n)


def K1(c, k, u, v):
    """Coefficient of u^* A_k v for k >= 1."""
    def types(w):
        if any(w[i] == w[j] for i in range(len(w)) for j in range(i)) or w == k:
            return None
        if not w:
            return 0, []
        if len(w) == 1:
            return 1, [(0, w)]
        if w[0] == k:
            return 2, [(1, w[1])]
        if w[1] == k:
            return 3, [(2, w[0])]
        return 4, [(3, w[0]), (4, w[1])]
    a, b = types(u), types(v)
    if a is None or b is None:
        return 0
    r = c[f"t{a[0]}{b[0]}"]
    for i, x in a[1]:
        for j, y in b[1]:
            r += c[f"s{i}{j}"] * ((1 if x == y else 0) - 1 / (n - 1)) / (n - 2)
    if a[0] == b[0] == 4:
        r += c["rho1"] * overlap(u, v, n - 1)
    return r


def coefficient(c, w):
    """Coefficient of the word w on the right side of the identity."""
    e = 0
    for i in range(len(w) + 1):
        if i in (0, 2) and len(w) - i in (0, 2):
            e += K0(c, w[:i][::-1], w[i:])
    for i in range(len(w)):
        u, v = w[:i][::-1], w[i + 1:]
        if len(u) <= 2 and len(v) <= 2:
            e += K1(c, w[i], u, v) / n
            if len(u) != 1 and len(v) != 1:
                e -= K0(c, u, v)
    return e


def patterns(length):
    def go(w, m):
        if len(w) == length:
            yield w
            return
        for i in range(m + 1):
            yield from go(w + "abcde"[i], max(m, i + 1))
    yield from go("", 0)


def canon(w):
    """Representative of a word up to renaming of the letters and reversal."""
    out = []
    for v in (w, w[::-1]):
        names = {}
        for ch in v:
            names.setdefault(ch, "abcde"[len(names)])
        out.append("".join(names[ch] for ch in v))
    return min(out)


def check_equations(sign, c):
    eps = 1 if sign == "U" else -1
    ok, count, nontrivial = True, 0, set()
    generic = {k: sp.Symbol("c_" + "".join(sorted(k)) if k[0] != "r" else k) for k in c}
    for length in range(6):
        for w in patterns(length):
            target = 0
            if length == 0:
                target = (n - 1) * (n - 2) * (n - 3) / n ** 3
            if w == "abcd":
                target = -eps
            e = coefficient(c, w)
            count += 1
            if coefficient(generic, w) != 0:
                nontrivial.add(canon(w))
            if not is_zero(e - target):
                ok = False
                print(sign, "FAIL at word", w or "1")
    print(f"{sign}: coefficients of all {count} word patterns correct in Q(n): {ok}"
          f" ({len(nontrivial)} nontrivial up to reversal)", flush=True)
    ok &= len(nontrivial) == 30
    if TEX.exists():
        tab = re.search(r"condition & words(.*?)\\bottomrule", TEX.read_text(encoding="utf-8"), re.S).group(1)
        listed = [canon(w) for w in re.findall(r"\$([a-e]+)\$", tab)] + [""]
        same = len(listed) == 30 and set(listed) == nontrivial
        print(f"{sign}: the table lists exactly these 30 patterns: {same}", flush=True)
        ok &= same
    g01, q = c["g01"], n - 1
    explicit = [c["t00"] - n * c["g00"], c["t01"] + n * g01, c["t02"] - n * g01,
                2 * c["t03"] + c["t11"] + c["s00"] / q - 2 * n * g01,
                2 * c["t04"] + c["t11"] - c["s00"] / (q * (n - 2)) - 2 * n * g01,
                c["g11"] - (c["h00"] + 2 * c["h01"] + c["h11"]) / (n * q) + 16 * c["rho0"]
                + 2 / n * (c["t14"] - (c["s03"] + c["s04"]) / (q * (n - 2))) + eps]
    ex = all(is_zero(e) for e in explicit)
    print(f"{sign}: equations displayed in the paper: {ex}", flush=True)
    return ok and ex


# ---------------------------------------------------------------- pivots

def check_pivots(sign, c):
    """Gaussian elimination in the printed order gives the printed pivots; positivity on s >= 0."""
    ok = True
    names = {"g": ["", "ab"], "h": ["xy", "yx"], "t": ["", "a", "1a", "a1", "ab"],
             "s": ["x", "1x", "x1", "xy", "yx"]}
    printed = re.findall(r"\\pivot\{([ghts])\}\{(\d)\}\{(\d)\}\{([^}]*)\}\{([^}]*)\}",
                         section(sign, "PIVOTS"))
    for letter in "ghts":
        rows = [p for p in printed if p[0] == letter]
        size = len(names[letter])
        order = [int(p[2]) for p in rows]
        assert [int(p[1]) for p in rows] == list(range(1, len(rows) + 1))
        rest = [i for i in range(size) if i not in order]
        G = {(i, j): sp.cancel(c[f"{letter}{i}{j}"].subs(n, s + 4))
             for i in range(size) for j in range(size)}
        for _, r, i, num, den in rows:
            i = int(i)
            P, Q = ([sp.Integer(int(x)) for x in t.replace("$", "").split(",")] for t in (num, den))
            val = sum(a * s ** k for k, a in enumerate(P)) / sum(a * s ** k for k, a in enumerate(Q))
            good = is_zero(G[i, i] - val)
            mixed = any(a < 0 for a in P)
            good &= all(a >= 0 for a in Q) and Q[0] > 0 and P[0] > 0
            if mixed:
                good &= sign + letter + r == "Lg2" and P == [911, 2288, -1534, 400, 175]
            if not good:
                print(sign, letter, r, "pivot FAIL")
            ok &= good
            left = [a for a in range(size) if (a, a) in G and a != i]
            G = {(a, b): sp.cancel(G[a, b] - G[a, i] * G[i, b] / G[i, i])
                 for a in left for b in left}
        ok &= len(rest) <= 1 and all(v == 0 for v in G.values())
        ok &= {(a, b) for a in rest for b in rest} == set(G)
    for r in ("rho0", "rho1"):
        num, den = sp.fraction(sp.cancel(c[r].subs(n, s + 4)))
        for q in (num, den):
            co = sp.Poly(q, s).all_coeffs()
            ok &= all(a >= 0 for a in co) and co[-1] > 0
    ok &= sp.expand(1600 * (400 * s ** 2 - 1534 * s + 2288) - (800 * s - 1534) ** 2 - 1307644) == 0
    print(f"{sign}: {len(printed)} printed pivots and the weights rho correct and positive: {ok}",
          flush=True)
    return ok


def check_kernels(sign, c):
    vec = {"s": [0, 1, -1, 1, -1]}
    if sign == "U":
        vec["t"] = [1, (n - 1) / n, (n - 1) / n ** 2, (n - 1) / n ** 2, (n - 1) * (n - 2) / n ** 2]
    ok = all(is_zero(sum(c[f"{l}{i}{j}"] * v[j] for j in range(5))) for l, v in vec.items()
             for i in range(5))
    print(f"{sign}: kernel vectors correct: {ok}", flush=True)
    return ok


# ---------------------------------------------------------------- text checks

def check_text():
    ok = True
    tex = TEX.read_text(encoding="utf-8")
    bib = (ROOT / "paper" / "references.bib").read_text(encoding="utf-8")
    body = re.sub(r"(?<!\\)%.*", "", tex)
    depth = 0
    for ch in re.sub(r"\\[{}]", "", body):
        depth += (ch == "{") - (ch == "}")
        ok &= depth >= 0
    ok &= depth == 0
    stack = []
    for kind, env in re.findall(r"\\(begin|end)\{([^}]*)\}", body):
        if kind == "begin":
            stack.append(env)
        elif not stack or stack.pop() != env:
            ok = False
            print("environment mismatch at", env)
    ok &= not stack
    dollars = re.sub(r"\\\$", "", body)
    ok &= dollars.count("$") % 2 == 0
    for par in re.split(r"\n\s*\n", dollars):
        if par.count("$") % 2:
            ok = False
            print("odd number of $ in:", par.strip()[:90])
    ok &= len(re.findall(r"\\\[", body)) == len(re.findall(r"\\\]", body))
    ok &= len(re.findall(r"\\left(?![a-zA-Z])", body)) == len(re.findall(r"\\right(?![a-zA-Z])", body))
    cites = {k.strip() for g in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}", body) for k in g.split(",")}
    keys = set(re.findall(r"@\w+\{([^,]+),", bib))
    labels = re.findall(r"\\label\{([^}]*)\}", body)
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]*)\}", body))
    print("cited, not in .bib:", cites - keys, "| in .bib, not cited:", keys - cites)
    print("undefined refs:", refs - set(labels), "| unused labels:", set(labels) - refs)
    ok &= cites == keys and refs <= set(labels) and len(labels) == len(set(labels))
    ok &= bib.count("{") == bib.count("}")
    defined = set(re.findall(r"\\(?:newcommand|DeclareMathOperator)\*?\{\\(\w+)\}", body))
    print("defined macros:", sorted(defined), "| control words used:",
          sorted(set(re.findall(r"\\([a-zA-Z]+)", body)) - defined))
    banned = r"audit_lean|SHA-?256|TargetProp|hypotheses_nonvacuous|--mode|solution_loc|first Lean iteration|共\s*\d+\s*行|\bclearly\b|\bobviously\b|easy to see|straightforward|\bsimilarly\b|left to the reader"
    for f in (TEX, ROOT / "articles" / "RechtRe4.md", ROOT / "articles" / "RechtRe4_zh.md"):
        if f.exists():
            t = f.read_text(encoding="utf-8")
            hits = re.findall(banned, t, re.I)
            odd = [p.strip()[:60] for p in re.split(r"\n\s*\n", t.replace("$$", "")) if p.count("$") % 2]
            print(f.name, "banned phrases:", hits, "| non-ASCII:", bool(re.search(r"[^\x00-\x7f]", t)),
                  "| odd $:", odd)
            ok &= not hits and not odd
        else:
            print(f.name, "missing")
            ok = False
    ok &= not re.search(r"[^\x00-\x7f]", tex)
    print("text checks:", ok)
    return ok


def main(part):
    if part == "core":
        res = []
        for sign in "UL":
            c = json_entries(sign)
            res += [check_equations(sign, c), check_kernels(sign, c)]
        return all(res)
    if part == "text":
        return check_text()
    c, j = tex_entries(part), json_entries(part)
    same = c.keys() == j.keys() and all(is_zero(c[k] - j[k]) for k in j)
    print(f"{part}: all {len(c)} entries read from the paper equal the certificate: {same}", flush=True)
    return all([same, check_equations(part, c), check_kernels(part, c), check_pivots(part, c)])


if __name__ == "__main__":
    if len(sys.argv) > 1:
        sys.exit(0 if main(sys.argv[1]) else 1)
    procs = [subprocess.Popen([sys.executable, __file__, p]) for p in ("U", "L", "text")]
    codes = [p.wait() for p in procs]
    print("ALL CHECKS PASSED" if not any(codes) else f"FAILURE {codes}")
    sys.exit(any(codes))
