s=open('src/s28_m8_gen_lean.py',encoding='utf8').read()
def r(a,b):
    global s
    assert s.count(a)>=1,a
    s=s.replace(a,b)
i=s.index('ROOT = ')
s='''"""Step 30: write the generated Lean modules AutoMath/RechtReP0Core/Weights.lean and AutoMath/RechtRe8/{L,U}*.lean.

Reads workspace/s28_m8_int_{L,U}.json. Hand-written modules (all other names) are never touched.
usage: python s30_m8_gen_lean.py"""
import json, os, re

'''+s[i:]
r('SRC = os.path.join(ROOT, "src", "s28_lean_src")\n','')
r('HAND_P0 = ["Defs", "Patterns", "Perm", "Level", "Certificate"]\nHAND_RE8 = ["Statement", "Bounds", "CounterexampleLower", "CounterexampleUpper", "Positive", "Solution"]\n','')
a=s.index('def wrap('); b=s.index('ints = lambda')
s=s[:a]+'''def wrap(s, width=98):
    """break at spaces; continuation lines are indented by two more columns than the first line"""
    lead = s[:len(s) - len(s.lstrip(" "))]
    out, line = [], ""
    for tok in s.strip(" ").replace("decide +kernel", "decide\\0+kernel").split(" "):
        if line and len(line) + 1 + len(tok) > width:
            out.append(line)
            line = lead + "  " + tok
        else:
            line = line + " " + tok if line else lead + tok
    return "\\n".join(out + [line]).replace("\\0", " ")
'''+s[b:]
r('HEAVY = "','SERIAL = "\\n-- The checks run one after the other, which bounds the memory.\\nset_option Elab.async false\\n"\nHEAVY = "')
r('opens=(CORE, P0), heavy=False):','opens=(CORE, P0), heavy=False, serial=False):')
r('(HEAVY if heavy else "")','(HEAVY if heavy else SERIAL if serial else "")')
r(', ns, s)\n        checks.append(mod("Conv%d" % h))',', ns, s, serial=True)\n        checks.append(mod("Conv%d" % h))')
r('"".join(t[2] for t in grp))\n            checks.append(mod("Star','"".join(t[2] for t in grp), serial=True)\n            starmods.append(mod("Star')
r('"".join(t[2] for t in grp))\n        checks.append(mod("Words','"".join(t[2] for t in grp), serial=True)\n        wordmods.append(mod("Words')
r('"\\n" + "\\n\\n".join(thms[q:q + per]) + "\\n", opens=(CORE,))','"\\n" + "\\n\\n".join(thms[q:q + per]) + "\\n", opens=(CORE,), serial=True)')
a=s.index('def combine('); b=s.index('def bundle(')
s=s[:a]+'''def combine(names, lemma):
    return " <| ".join(["%s %s" % (lemma, x) for x in names[:-1]] + [names[-1]])
'''+s[b:]
r('        thms, cases = [], {}\n        kb =','        thms, cases, starmods, tops = [], {}, [], ""\n        kb =')
r('''                    cases[i, j].append("(starPre_of_prefix %d %d (%s))" % (j - 2, k, combine(names, "starSuf_append", "").strip()))
''','''                    top = "star%d_%d%d_h%d" % (h, i, j, z)
                    tops += "\\ntheorem %s :\\n" % top + wrap("    starPre t%d D%d levs%d %d %d %d [%s] = true :=" % (h, h, h, n0, h, j, ints(u))) + "\\n"
                    tops += wrap("  starPre_of_prefix %d %d <| %s" % (j - 2, k, combine(names, "starSuf_append"))) + "\\n"
                    cases[i, j].append(top)
''')
a=s.index('        asm += "\\ntheorem star%d : StarP'); b=s.index('    # ---- the word identity\n')
s=s[:a]+'''        tops += "\\ntheorem star%d : StarP t%d D%d levs%d %d %d 4 := by\\n  intro i hi j hj\\n  interval_cases i <;> interval_cases j\\n" % (h, h, h, h, n0, h)
        for (i, j), (nm, perm) in cases.items():
            tops += ("  · exact starPre_perm (by decide +kernel) <|\\n" + wrap("      " + combine(nm, "starPre_append")) if perm else wrap("  · exact " + combine(nm, "starPre_append"))) + "\\n"
        o.put(mod("Frame%d" % h), [P0 + ".Patterns"] + starmods, "The frame identity with %d marked letters, side %s" % (h, side), ns, tops, heavy=True)
        checks.append(mod("Frame%d" % h))
'''+s[b:]
r('    thms, cases = [], {}\n    for l in range(10)','    thms, cases, wordmods = [], {}, []\n    for l in range(10)')
a=s.index('    asm += "\\ntheorem words : WordsOk'); b=s.index('    cert_module(o, mod')
s=s[:a]+'''    w = "\\ntheorem words : WordsOk t0 t1 4 %d Q R := by\\n  intro l hl\\n  interval_cases l\\n" % m
    for l, (pl, nm) in cases.items():
        w += wrap("  · exact words_of_prefix %d %d <| %s" % (pl, l - pl, combine(nm, "wordsPre_append"))) + "\\n"
    o.put(mod("Words"), [P0 + ".Patterns"] + wordmods, "The word identity, side %s" % side, ns, w, heavy=True)
    o.put(mod("Pos"), [CORE + ".Family"] + sddmods, "Positivity of the matrices, side %s" % side, ns, asm, opens=(CORE,), heavy=True)
    checks += [mod("Words"), mod("Pos")]
'''+s[b:]
r('checks, asm, impB, blk = [], "", [P0 + ".Weights"], ""','checks, sddmods, asm, impB, blk = [], [], "", [P0 + ".Weights"], ""')
r('                checks += names\n','                sddmods += names\n')
r('cert_module(o, mod, ns, data, checks, asm)','cert_module(o, mod, ns, data, checks)')
r('checks):\n    n0, s = data["n0"], asm','checks):\n    n0, s = data["n0"], ""')
r('''\\n    exact ⟨%s, by simp⟩\\n" % (h, c, ", ".join("⟨rfl, shape%s_ok⟩" % S["mu"] for S in lv["shapes"]))''','''\\n%s\\n" % (h, c, wrap("    exact ⟨%s, by simp⟩" % ", ".join("⟨rfl, shape%s_ok⟩" % S["mu"] for S in lv["shapes"])))''')
r('''\\n    exact ⟨%s, by simp⟩\\n" % (h, c, ", ".join("pos%d_%s" % (h, S["mu"]) for S in lv["shapes"]))''','''\\n%s\\n" % (h, c, wrap("    exact ⟨%s, by simp⟩" % ", ".join("pos%d_%s" % (h, S["mu"]) for S in lv["shapes"])))''')
a=s.index('def main():')
s=s[:a]+'''def main():
    o = Out(ROOT)
    data = {s: json.load(open(os.path.join(WS, "s28_m8_int_%s.json" % s), encoding="utf8")) for s in "LU"}
    weights_module(o, data["L"])
    for s in "LU":
        side_modules(o, data[s])
    d = os.path.join(ROOT, "AutoMath", "RechtRe8")                          # generated modules of an earlier run
    for f in os.listdir(d):
        if re.match(r"[LU](Blocks|Cert|Conv|Frame|Kernel|Levels|M\\d|Pos|Sdd|Star|Words|X\\d)", f) and "%s.%s" % (RE8, f[:-5]) not in o.names:
            os.remove(os.path.join(d, f))
    print("wrote", len(o.names), "modules", flush=True)
if __name__ == "__main__":
    main()
'''
open('src/s30_m8_gen_lean.py','w',encoding='utf8',newline='\n').write(s)
