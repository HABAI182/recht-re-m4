"""Step 30: write the generated Lean modules AutoMath/RechtReP0Core/Weights.lean and AutoMath/RechtRe8/{L,U}*.lean.

Reads workspace/s28_m8_int_{L,U}.json. Hand-written modules (all other names) are never touched.
usage: python s30_m8_gen_lean.py"""
import json, os, re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WS = os.path.join(ROOT, "workspace")
CORE, P0, RE8 = "AutoMath.RechtReL7Core", "AutoMath.RechtReP0Core", "AutoMath.RechtRe8"

# ------------------------------------------------------------------ text
def wrap(s, width=98):
    """break at spaces; continuation lines are indented by two more columns than the first line"""
    lead = s[:len(s) - len(s.lstrip(" "))]
    out, line = [], ""
    for tok in s.strip(" ").replace("decide +kernel", "decide\0+kernel").split(" "):
        if line and len(line) + 1 + len(tok) > width:
            out.append(line)
            line = lead + "  " + tok
        else:
            line = line + " " + tok if line else lead + tok
    return "\n".join(out + [line]).replace("\0", " ")
ints = lambda p: "[" + ", ".join(map(str, p)) + "]"
nest = lambda X, f: "[" + ", ".join(f(x) for x in X) + "]"
SERIAL = "\n-- The checks run one after the other, which bounds the memory.\nset_option Elab.async false\n"
HEAVY = "\n-- Only the check for a copyright header is disabled.\nset_option linter.style.header false\n"
class Out:
    def __init__(self, base):
        self.base, self.names = base, []
    def put(self, mod, imports, title, ns, body, opens=(CORE, P0), heavy=False, serial=False):
        s = "module\n\n" + "".join("public import %s\n" % i for i in imports) + (HEAVY if heavy else SERIAL if serial else "") + "\n/-!\n# %s\n-/\n\n@[expose] public section\n\nnamespace %s\n" % (title, ns)
        s += "".join("\nopen %s" % o for o in opens) + ("\n" if opens else "") + body.rstrip("\n") + "\n\nend %s\n" % ns
        self.raw(mod, s)
    def raw(self, mod, s):
        f = os.path.join(self.base, *mod.split(".")) + ".lean"
        os.makedirs(os.path.dirname(f), exist_ok=True)
        old = open(f, encoding="utf8").read() if os.path.exists(f) else None
        if old != s:                                                        # unchanged files keep their time stamp
            open(f, "w", encoding="utf8", newline="\n").write(s)
        self.names.append(mod)

def rgs_from(length, k):
    if length == 0:
        return [[]]
    return [[x] + r for x in range(k + 1) for r in rgs_from(length - 1, k if x < k else k + 1)]
def used(k, w):
    for x in w:
        k = max(k, x + 1)
    return k
inj = lambda w: len(set(w)) == len(w)

# ------------------------------------------------------------------ RechtReP0Core.Weights: data common to both sides
def weights_module(o, data):
    s = ""
    for c, lv in enumerate(data["h"][0]["levels"]):
        s += "\n/-- The permutations of `%d` positions. -/\n" % c + wrap("def perms%d : List (List Nat) := %s" % (c, nest(lv["perms"], ints))) + "\n"
    for lv in data["h"][0]["levels"]:
        for S in lv["shapes"]:
            g = nest(S["gens"], lambda x: nest(x, lambda t: "(%d, %s)" % (t[0], ints(t[1]))))
            s += "\n/-- The shape `%s`: %d element%s of the group algebra. -/\n" % (S["mu"], S["f"], "" if S["f"] == 1 else "s")
            s += wrap("def shape%s : Shape := ⟨%d, %s, %s⟩" % (S["mu"], lv["c"], g, nest(S["W"], lambda r: nest(r, ints)))) + "\n"
    for h in (0, 1):
        for c, lv in enumerate(data["h"][h]["levels"]):
            s += "\n/-- The %d slots with %d position%s, %s marked letter. -/\n" % (len(lv["slots"]), c, "" if c == 1 else "s", "one" if h else "no")
            s += wrap("def slots%d_%d : List Slot := %s" % (h, c, nest(lv["slots"], lambda p: "(%s, %s)" % (ints(p[0]), ints(p[1]))))) + "\n"
    for c, lv in enumerate(data["h"][0]["levels"]):
        for S in lv["shapes"]:
            s += "\ntheorem shape%s_ok : shape%s.ok perms%d = true := by\n  decide +kernel\n" % (S["mu"], S["mu"], c)
    for h in (0, 1):
        for c in range(5):
            s += "\ntheorem slots%d_%d_ok : slotsOk %d slots%d_%d = true := by\n  decide +kernel\n" % (h, c, c, h, c)
    o.put(P0 + ".Weights", [P0 + ".Defs"], "Shapes, weights and slots\n\nThe twelve shapes with at most four boxes. The elements of the group algebra are translates of Young\nsymmetrizers. The weights are the coefficients of their products.", P0, s, opens=(CORE,))

# ------------------------------------------------------------------ one side
def code(u, v):
    c = 0
    for x in u:
        c = 8 * c + x + 1
    c *= 8
    for x in v:
        c = 8 * c + x + 1
    return c
def tree_lit(items):
    if not items:
        return ".leaf"
    i = len(items) // 2
    return "(.node %d %s %s %s)" % (items[i][0], ints(items[i][1]), tree_lit(items[:i]), tree_lit(items[i + 1:]))
def z_shift_len(p):
    return len(p) + 1 if p else 0

def side_modules(o, data):
    side, n0, m, ns = data["side"], data["n0"], data["m"], "%s.%s" % (RE8, data["side"])
    mod = lambda x: "%s.%s%s" % (RE8, side, x)
    # ---- kernels
    for h in (0, 1):
        items, s, parts = sorted((code(u, v), p) for u, v, p in data["h"][h]["kernel"]), "", []
        assert len(set(k for k, _ in items)) == len(items)
        def tree(it):
            if len(it) > 40:
                i = len(it) // 2
                a, b = tree(it[:i]), tree(it[i + 1:])
                rhs = ".node %d %s %s %s" % (it[i][0], ints(it[i][1]), a, b)
            else:
                rhs = tree_lit(it)[1:-1]
            parts.append(rhs)
            return "t%d_%d" % (h, len(parts) - 1)
        tree(items)
        for q, rhs in enumerate(parts[:-1]):
            s += "\n/-- Part %d of the kernel with %d marked letters. -/\n" % (q, h) + wrap("noncomputable def t%d_%d : IntTree := %s" % (h, q, rhs)) + "\n"
        s += "\n/-- The kernel with %d marked letters. -/\n" % h + wrap("noncomputable def t%d : IntTree := %s" % (h, parts[-1])) + "\n"
        o.put(mod("Kernel%d" % h), [CORE + ".Defs"], "The kernel with %d marked letters, side %s" % (h, side), ns, s, opens=(CORE,))
    # ---- tables and matrices
    dat = ""
    for nm, p in (("Q", data["Q"]), ("R", data["R"]), ("D0", data["h"][0]["D"]), ("D1", data["h"][1]["D"])):
        dat += "\n/-- Polynomial `%s`. -/\n" % nm + wrap("noncomputable def %s : ZPoly := %s" % (nm, ints(p))) + "\n"
    imp = [P0 + ".Weights"]
    for h in (0, 1):
        for c, lv in enumerate(data["h"][h]["levels"]):
            tag, s = "%d_%d" % (h, c), ""
            for i, r in enumerate(lv["X"]):
                s += "\n/-- Row %d. -/\n" % i + wrap("noncomputable def X%s_%d : List (List ZPoly) := %s" % (tag, i, nest(r, lambda x: nest(x, ints)))) + "\n"
            s += "\n/-- The table of the level. -/\n" + wrap("noncomputable def X%s : List (List (List ZPoly)) := [%s]" % (tag, ", ".join("X%s_%d" % (tag, i) for i in range(len(lv["X"]))))) + "\n"
            o.put(mod("X%dC%d" % (h, c)), [CORE + ".Defs"], "The table with %d marked letters and %d pairs, side %s" % (h, c, side), ns, s, opens=(CORE,))
            imp.append(mod("X%dC%d" % (h, c)))
            dat += "\n/-- The level with %d marked letters and %d pairs. -/\n" % (h, c) + wrap("noncomputable def lev%s : Lev := ⟨%d, slots%s, perms%d, %s, X%s⟩" % (tag, c, tag, c, ints(lv["F"]), tag)) + "\n"
        dat += "\n/-- All levels with %d marked letters. -/\n" % h + "noncomputable def levs%d : List Lev := [%s]\n" % (h, ", ".join("lev%d_%d" % (h, c) for c in range(5)))
    o.put(mod("Levels"), imp, "The levels, side %s" % side, ns, dat)
    checks, sddmods, asm, impB, blk = [], [], "", [P0 + ".Weights"], ""
    for h in (0, 1):
        for c, lv in enumerate(data["h"][h]["levels"]):
            for S in lv["shapes"]:
                tag, M = "%d_%s" % (h, S["mu"]), S["M"]
                mm = mod("M%dS%s" % (h, S["mu"]))
                s = ""
                for i, r in enumerate(M):
                    s += "\n/-- Row %d. -/\n" % i + wrap("noncomputable def M%s_%d : List ZPoly := %s" % (tag, i, nest(r, ints))) + "\n"
                s += "\n/-- The matrix of the shape `%s`. -/\n" % S["mu"] + wrap("noncomputable def M%s : PMat := [%s]" % (tag, ", ".join("M%s_%d" % (tag, i) for i in range(len(M))))) + "\n"
                o.put(mm, [CORE + ".Defs"], "The matrix of the shape `%s` with %d marked letters, side %s" % (S["mu"], h, side), ns, s, opens=(CORE,))
                impB.append(mm)
                blk += "\n/-- The shape `%s` with %d marked letters. -/\n" % (S["mu"], h) + wrap("noncomputable def blk%s : Blk := ⟨shape%s, %s, M%s⟩" % (tag, S["mu"], ints(S["E"]), tag)) + "\n"
                a, names = sdd_modules(o, mod, ns, n0, tag, c, S, mm)
                asm += a
                sddmods += names
            blk += "\n/-- The shapes with %d marked letters and %d pairs. -/\n" % (h, c) + "noncomputable def blks%d_%d : List Blk := [%s]\n" % (h, c, ", ".join("blk%d_%s" % (h, S["mu"]) for S in lv["shapes"]))
    o.put(mod("Blocks"), impB, "The shapes with their matrices, side %s" % side, ns, blk)
    # ---- the tables agree with the matrices
    for h in (0, 1):
        s = ""
        for c, lv in enumerate(data["h"][h]["levels"]):
            s += "\ntheorem conv%d_%d : ∀ i < %d, convRow lev%d_%d blks%d_%d i = true := by\n  decide +kernel\n" % (h, c, len(lv["slots"]), h, c, h, c)
            s += "\ntheorem size%d_%d : lev%d_%d.size = true := by\n  decide +kernel\n" % (h, c, h, c)
        o.put(mod("Conv%d" % h), [mod("Levels"), mod("Blocks")], "The tables with %d marked letters agree with the matrices, side %s" % (h, side), ns, s, serial=True)
        checks.append(mod("Conv%d" % h))
    # ---- the frame identity
    for h in (0, 1):
        thms, cases, starmods, tops = [], {}, [], ""
        kb = {"K": [mod("Kernel%d" % h), mod("Levels")]}
        for i in range(5):
            us = rgs_from(i, h)
            for j in range(5):
                cases[i, j] = []
                heavy = [u for u in us if inj(u)] if i >= 2 and j >= 3 else []
                light, cur, cost = [], [], 0
                for u in us:
                    if u in heavy:
                        continue
                    z = len(rgs_from(j, used(h, u))) * (4 if inj(u) else 1)
                    if cur and cost + z > 700:
                        light.append((cur, cost)); cur, cost = [], 0
                    cur.append(u); cost += z
                if cur:
                    light.append((cur, cost))
                order = []
                for q, (g, cost) in enumerate(light):
                    nm = "star%d_%d%d_%d" % (h, i, j, q)
                    thms.append((cost, nm, "\ntheorem %s :\n" % nm + "  " + wrap("  starPre t%d D%d levs%d %d %d %d %s = true := by" % (h, h, h, n0, h, j, nest(g, ints))) + "\n  decide +kernel\n"))
                    cases[i, j].append(nm)
                    order += g
                for z, u in enumerate(heavy):                                # second words cut after j - 2 letters
                    ps, k = rgs_from(j - 2, used(h, u)), 2
                    gr, cur, cost = [], [], 0
                    for p in ps:
                        y = len(rgs_from(k, used(used(h, u), p))) * (12 if inj(p) else 1)
                        if cur and cost + y > 500:
                            gr.append((cur, cost)); cur, cost = [], 0
                        cur.append(p); cost += y
                    gr.append((cur, cost))
                    names = []
                    for q, (g, cost) in enumerate(gr):
                        nm = "star%d_%d%d_h%d_%d" % (h, i, j, z, q)
                        thms.append((cost, nm, "\ntheorem %s :\n" % nm + "  " + wrap("  starSuf t%d D%d levs%d %d %d %s %d %s = true := by" % (h, h, h, n0, h, ints(u), k, nest(g, ints))) + "\n  decide +kernel\n"))
                        names.append(nm)
                    top = "star%d_%d%d_h%d" % (h, i, j, z)
                    tops += "\ntheorem %s :\n" % top + wrap("    starPre t%d D%d levs%d %d %d %d [%s] = true :=" % (h, h, h, n0, h, j, ints(u))) + "\n"
                    tops += wrap("  starPre_of_prefix %d %d (%s) (by decide +kernel)" % (j - 2, k, combine(names, "starSuf_append"))) + "\n"
                    cases[i, j].append(top)
                    order.append(u)
                assert sorted(order) == sorted(us)
        for q, grp in enumerate(bundle(thms, 1500)):
            o.put(mod("Star%dP%d" % (h, q)), kb["K"], "The frame identity with %d marked letters, part %d, side %s" % (h, q, side), ns, "".join(t[2] for t in grp), serial=True)
            starmods.append(mod("Star%dP%d" % (h, q)))
        tops += "\ntheorem star%d : StarP t%d D%d levs%d %d %d 4 := by\n  intro i hi j hj\n  interval_cases i <;> interval_cases j\n" % (h, h, h, h, n0, h)
        for nm in cases.values():
            tops += wrap("  · exact starPre_perm (%s) (by decide +kernel)" % combine(nm, "starPre_append")) + "\n"
        o.put(mod("Frame%d" % h), [P0 + ".Patterns"] + starmods, "The frame identity with %d marked letters, side %s" % (h, side), ns, tops, heavy=True)
        checks.append(mod("Frame%d" % h))
    # ---- the word identity
    thms, cases, wordmods = [], {}, []
    for l in range(10):
        pl = 0 if l < 6 else l - 4
        ps = rgs_from(pl, 0)
        gr, cur, cost = [], [], 0
        for p in ps:
            z = len(rgs_from(l - pl, used(0, p)))
            if cur and cost + z > 300:
                gr.append((cur, cost)); cur, cost = [], 0
            cur.append(p); cost += z
        gr.append((cur, cost))
        cases[l] = (pl, [])
        for q, (g, cost) in enumerate(gr):
            nm = "words%d_%d" % (l, q)
            thms.append((cost, nm, "\ntheorem %s :\n" % nm + "  " + wrap("  wordsPre t0 t1 4 %d Q R %d %s = true := by" % (m, l - pl, nest(g, ints))) + "\n  decide +kernel\n"))
            cases[l][1].append(nm)
    for q, grp in enumerate(bundle(thms, 1500)):
        o.put(mod("WordsP%d" % q), [mod("Kernel0"), mod("Kernel1"), mod("Levels")], "The word identity, part %d, side %s" % (q, side), ns, "".join(t[2] for t in grp), serial=True)
        wordmods.append(mod("WordsP%d" % q))
    w = "\ntheorem words : WordsOk t0 t1 4 %d Q R := by\n  intro l hl\n  interval_cases l\n" % m
    for l, (pl, nm) in cases.items():
        w += wrap("  · exact words_of_prefix %d %d (%s) (by decide +kernel)" % (pl, l - pl, combine(nm, "wordsPre_append"))) + "\n"
    o.put(mod("Words"), [P0 + ".Patterns"] + wordmods, "The word identity, side %s" % side, ns, w, heavy=True)
    o.put(mod("Pos"), [CORE + ".Family"] + sddmods, "Positivity of the matrices, side %s" % side, ns, asm, opens=(CORE,), heavy=True)
    checks += [mod("Words"), mod("Pos")]
    cert_module(o, mod, ns, data, checks)
    return checks

def combine(names, lemma):
    return " <| ".join(["%s %s" % (lemma, x) for x in names[:-1]] + [names[-1]])
def bundle(thms, cap):
    out, cur, cost = [], [], 0
    for t in thms:
        if cur and cost + t[0] > cap:
            out.append(cur); cur, cost = [], 0
        cur.append(t); cost += t[0]
    return out + ([cur] if cur else [])

def sdd_modules(o, mod, ns, n0, tag, c, S, mm):
    """one theorem for every coefficient matrix and the positivity of the family"""
    k, thms, asm, y = len(S["M"]), [], "", S["y"]
    sub, kk = ("(minorMat M%s)" % tag, k - 1) if y else ("M%s" % tag, k)
    tail, pts = S["pieces"][-1], S["pieces"][:-1]
    assert tail["kind"] == "tail" and [p["shift"] for p in pts] == list(range(tail["shift"])) and kk == S["size"]
    sh = tail["shift"]
    tm = "(shiftMat %d %s)" % (sh, sub) if sh else sub
    Ts = list(tail["T"])
    width = max((z_shift_len(p) if sh else len(p)) for r in ([r[1:] for r in S["M"][1:]] if y else S["M"]) for p in r)
    while len(Ts) < width:                                                  # zero matrices, accepted with T = 1
        Ts.append([[int(i == j) for j in range(kk)] for i in range(kk)])
    exists = lambda nm, C, T: wrap("theorem %s : ∃ T, checkSDD %d %s T = true := ⟨%s, by decide +kernel⟩" % (nm, kk, C, nest(T, ints)))
    for r, T in enumerate(Ts):
        thms.append(exists("sdd%s_%d" % (tag, r), "(coefMat %d %s)" % (r, tm), T))
    for p in pts:
        i = p["shift"]
        thms.append(exists("sdd%s_pt%d" % (tag, i), "(coefMat 0 %s)" % ("(shiftMat %d %s)" % (i, sub) if i else sub), p["T"][0]))
    thms.append("theorem deg%s : degLE %d %s = true := by decide +kernel" % (tag, len(Ts), tm))
    if y:
        thms.append("/-- A vector in the kernel of the matrix. -/\n" + wrap("noncomputable def y%s : List ZPoly := %s" % (tag, nest(y, ints))) + "\n\ntheorem ker%s : kerCheck %d M%s y%s = true := by decide +kernel" % (tag, k, tag, tag))
    per, names = (3 if kk > 20 else 6 if kk > 12 else len(thms)), []
    for q in range(0, len(thms), per):
        nm = mod("Sdd%s%s" % (tag.replace("_", "S"), "" if per >= len(thms) else "P%d" % (q // per)))
        o.put(nm, [mm], "Diagonal dominance for the shape `%s` with %s marked letters" % (S["mu"], tag[0]), ns, "\n" + "\n\n".join(thms[q:q + per]) + "\n", opens=(CORE,), serial=True)
        names.append(nm)
    asm += "\ntheorem all%s : ∀ r < %d, ∃ T, checkSDD %d (coefMat r %s) T = true := by\n  intro r hr\n  interval_cases r\n" % (tag, len(Ts), kk, tm)
    asm += "".join("  · exact sdd%s_%d\n" % (tag, r) for r in range(len(Ts)))
    asm += "\ntheorem form%s (n : ℕ) (hn : %d ≤ n) :\n    PosForm %d (pval %s ((n : ℝ) - %d)) := by\n" % (tag, n0, kk, sub, n0)
    if sh:
        asm += "  obtain %s | hn : %s ∨ %d ≤ n := by omega\n" % (" | ".join(["rfl"] * sh), " ∨ ".join("n = %d" % (n0 + i) for i in range(sh)), n0 + sh)
        for i in range(sh):
            if i:
                asm += "  · refine PosForm.of_shift %d ?_\n    rw [show ((%d : ℕ) : ℝ) - %d - (%d : ℤ) = 0 by norm_num]\n    exact PosForm.of_point sdd%s_pt%d\n" % (i, n0 + i, n0, i, tag, i)
            else:
                asm += "  · rw [show ((%d : ℕ) : ℝ) - %d = 0 by norm_num]\n    exact PosForm.of_point sdd%s_pt0\n" % (n0, n0, tag)
        asm += "  · have h : (%d : ℝ) ≤ n := by exact_mod_cast hn\n    refine PosForm.of_shift %d (PosForm.of_sdd deg%s all%s ?_)\n    push_cast\n    linarith\n" % (n0 + sh, sh, tag, tag)
    else:
        asm += "  have h : (%d : ℝ) ≤ n := by exact_mod_cast hn\n  exact PosForm.of_sdd deg%s all%s (by linarith)\n" % (n0, tag, tag)
    asm += "\ntheorem pos%s (n : ℕ) (hn : %d ≤ n) :\n    PosForm %d (pval M%s ((n : ℝ) - (%d : ℕ))) := by\n" % (tag, n0, k, tag, n0)
    if y:
        asm += "  have h : (%d : ℝ) ≤ n := by exact_mod_cast hn\n  exact PosForm.of_kernel ker%s (by push_cast; linarith) (form%s n hn)\n" % (n0, tag, tag)
    else:
        asm += "  exact form%s n hn\n" % tag
    return asm, names

def cert_module(o, mod, ns, data, checks):
    n0, s = data["n0"], ""
    for h in (0, 1):
        for c, lv in enumerate(data["h"][h]["levels"]):
            s += "\ntheorem good%d_%d : LevOk %d %d lev%d_%d blks%d_%d where\n" % (h, c, h, n0, h, c, h, c)
            s += "  slots := slots%d_%d_ok\n  size := size%d_%d\n  conv := conv%d_%d\n" % ((h, c) * 3)
            s += "  shapes := by\n    simp only [blks%d_%d, List.forall_mem_cons]\n%s\n" % (h, c, wrap("    exact ⟨%s, by simp⟩" % ", ".join("⟨rfl, shape%s_ok⟩" % S["mu"] for S in lv["shapes"])))
            s += "  fams := by decide +kernel\n"
            s += "  pos := by\n    simp only [blks%d_%d, List.forall_mem_cons]\n%s\n" % (h, c, wrap("    exact ⟨%s, by simp⟩" % ", ".join("pos%d_%s" % (h, S["mu"]) for S in lv["shapes"])))
    s += "\n/-- The certificate of side %s. -/\ntheorem cert : P0Cert %d %d 4 %s t0 t1 Q R D0 D1 levs0 levs1 where\n  words := words\n  star₀ := star0\n  star₁ := star1\n" % (data["side"], data["m"], n0, "1" if data["sigma"] > 0 else "(-1)")
    for f in ("posQ", "posD₀", "posD₁", "ratio"):
        s += "  %s := by decide +kernel\n" % f
    for h, x in ((0, "₀"), (1, "₁")):
        s += "  levs%s := by\n    simp only [levs%d, List.forall_mem_cons]\n    exact ⟨%s, by simp⟩\n" % (x, h, ", ".join("⟨_, good%d_%d⟩" % (h, c) for c in range(5)))
    o.put(mod("Cert"), [P0 + ".Certificate"] + checks, "The certificate, side %s" % data["side"], ns, s, heavy=True)

def main():
    o = Out(ROOT)
    data = {s: json.load(open(os.path.join(WS, "s28_m8_int_%s.json" % s), encoding="utf8")) for s in "LU"}
    weights_module(o, data["L"])
    for s in "LU":
        side_modules(o, data[s])
    d = os.path.join(ROOT, "AutoMath", "RechtRe8")                          # generated modules of an earlier run
    for f in os.listdir(d):
        if re.match(r"[LU](Blocks|Cert|Conv|Frame|Kernel|Levels|M\d|Pos|Sdd|Star|Words|X\d)", f) and "%s.%s" % (RE8, f[:-5]) not in o.names:
            os.remove(os.path.join(d, f))
    print("wrote", len(o.names), "modules", flush=True)
if __name__ == "__main__":
    main()
