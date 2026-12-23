"""Checks on every module of AutoMath/WeakVarSmallBand that audit_lean.py does not make.  All jobs run in one pool of three processes.
 import  : each import is replaced by the imports of the imported module (dropped if it is a Mathlib module); the file must then fail to compile.
 replay  : Replay.lean re-checks all constants of a compiled module in a fresh kernel environment; an altered target_proof must be rejected.
 literal : the three bands in the form with truncated subtraction and division follow from target_proof; axioms are printed.
 usage: python s38_check.py <build log>"""
import hashlib, json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT/"scripts"))
import audit_lean as al
al._ensure_tool_paths()
P = "AutoMath.WeakVarSmallBand."; DIR = ROOT/"AutoMath"/"WeakVarSmallBand"; TMP = ROOT/"workspace"/"s38_scratch"; TMP.mkdir(exist_ok=True)
env = dict(os.environ)
out = subprocess.run(["lake", "env"], cwd=ROOT, capture_output=True, text=True).stdout
env.update(l.split("=", 1) for l in out.splitlines() if l.startswith("LEAN_PATH="))
LEAN = subprocess.run(["lake", "env", "where", "lean"], cwd=ROOT, capture_output=True, text=True).stdout.splitlines()[0]
IMP = re.compile(r"\s*(?:public\s+)?import\s+(\S+)")
LITERAL = """import AutoMath.WeakVarSmallBand.Solution
open AutoMath.WeakVarK2 (WeakVarHolds)
theorem a : ∀ k n d : ℕ, 7 ≤ k → k ≤ n → n ≤ 2 * k - 7 → n ≤ d → ¬ WeakVarHolds n k d :=
  fun k n d h1 h2 h3 h4 => AutoMath.WeakVarSmallBand.target_proof.1 k n d h1 h2 (by omega) h4
theorem b : ∀ k n d : ℕ, 33 ≤ n → k ≤ n → 5 * n ≤ 12 * k - 110 → n ≤ d → ¬ WeakVarHolds n k d :=
  fun k n d h1 h2 h3 h4 => AutoMath.WeakVarSmallBand.target_proof.2.1 k n d h1 h2 (by omega) h4
theorem c : ∀ k n d : ℕ, 61 ≤ k → k ≤ 94 → k ≤ n → n ≤ (22 * k - 84) / 9 → n ≤ d →
    ¬ WeakVarHolds n k d :=
  fun _ _ _ h1 h2 h3 h4 h5 => AutoMath.WeakVarSmallBand.not_holds_middle h1 h2 h3 (by omega) h5
#print axioms a
#print axioms b
#print axioms c
"""
def lean(args):
    try:
        r = subprocess.run([LEAN, "-M", "4096", "-j", "2", *args], cwd=ROOT, env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=300)
        return r.returncode, r.stdout+r.stderr
    except subprocess.TimeoutExpired:
        return 124, "timeout"
def first_error(o): return next((x.split("error", 1)[-1].strip() for x in o.splitlines() if "error" in x), o[-200:])[:200]
def import_trial(name, imp, path):
    rc, o = lean(["-DmaxSynthPendingDepth=3", "-DrelaxedAutoImplicit=false", str(path)]); e = first_error(o)
    # a missing name or option is evidence; memory, timeout or file errors are not
    ok = rc == 1 and not re.search(r"memory|failed to read|timeout|nknown option|nknown tactic|nknown module|object file", e)
    return dict(kind="import", file=name, item=imp, ok=ok, detail="needed: "+e if ok else "rc %d %s" % (rc, e))
def replay(m):
    rc, o = lean(["--run", "workspace/scratch/s14/Replay.lean", m])
    l = next((x for x in o.splitlines() if x.startswith(("accepted", "REJECTED"))), o[-300:])
    ok = l.startswith("REJECTED") and "mismatch" in l if "!" in m else rc == 0 and l.startswith("accepted")
    return dict(kind="replay", file=m, item="", ok=ok, detail=l)
def literal():
    t = TMP/"Literal.lean"; t.write_text(LITERAL, encoding="utf-8"); rc, o = lean([str(t)])
    ax = re.findall(r"depends on axioms: \[([^\]]*)\]", o)
    ok = rc == 0 and "warning" not in o and len(ax) == 3 and all({x.strip() for x in s.split(",")} <= al.ALLOWED_AXIOMS for s in ax)
    return dict(kind="literal", file=t.name, item="", ok=ok, detail=" ".join(o.split())[:600])
def main():
    t0 = time.time(); files = sorted(DIR.glob("*.lean")); jobs = [(literal,)]; tok = []
    for f in files:
        tok += al.scan_forbidden(f.name, f); L = f.read_text(encoding="utf-8").splitlines(keepends=True)
        jobs.append((replay, P+f.stem))
        for i, l in enumerate(L):
            m = IMP.match(l)
            if not m: continue
            sub = []
            if m[1].startswith("AutoMath."):
                src = (ROOT/Path(*m[1].split("."))).with_suffix(".lean").read_text(encoding="utf-8")
                sub = ["public import %s\n" % x for x in IMP.findall(src) if x != "all"]
            t = TMP/("imp_%s_%d.lean" % (f.stem, i)); t.write_text("".join(L[:i]+sub+L[i+1:]), encoding="utf-8")
            jobs.append((import_trial, f.name, m[1], t))
    jobs.append((replay, P+"Solution!"+P+"target_proof"))
    res = []
    with ThreadPoolExecutor(3) as ex:
        for r in ex.map(lambda j: j[0](*j[1:]), jobs):
            res.append(r); print("ok  " if r["ok"] else "FAIL", r["kind"], r["file"], r["item"], "|", r["detail"], flush=True)
    log = Path(sys.argv[1]).read_text(encoding="utf-8", errors="replace")
    warn = [l for l in log.splitlines() if re.search(r"^(warning|error)|⚠|✖", l)]
    rep = dict(modules=len(files), tokens=tok, build_warnings=warn, build_completed="Build completed successfully" in log, results=res,
               sha256={f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in files})
    rep["passed"] = not (tok or warn) and rep["build_completed"] and all(r["ok"] for r in res)
    (ROOT/"workspace"/"s38_check.json").write_text(json.dumps(rep, indent=1, ensure_ascii=False), encoding="utf-8")
    print("tokens", tok, "warnings", warn, "| jobs", len(res), "| PASS" if rep["passed"] else "| FAIL", "%.0fs" % (time.time()-t0)); return not rep["passed"]
if __name__ == "__main__": sys.exit(main())
