"""Checks on every module of AutoMath/WeakVarK2Pos that audit_lean.py does not make: forbidden tokens, and import lines that can be dropped.
Compiler warnings are read from the log of `lake build` (first argument), which repeats the warnings of every module.
If the only import of a file is dropped, a small part of Mathlib is imported instead when the file uses Mathlib.
 Entries of the last report are reused for files that did not change: other files can only have lost imports since then.
 usage: python s36_k2pos_check_modules.py <build log>"""
import hashlib, json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT/"scripts"))
import audit_lean as al
al._ensure_tool_paths()
DIR = ROOT/"AutoMath"/"WeakVarK2Pos"; TMP = ROOT/"workspace"/"s36_scratch"; TMP.mkdir(exist_ok=True)
env = dict(os.environ); out = subprocess.run(["lake", "env"], cwd=ROOT, capture_output=True, text=True).stdout
env.update(l.split("=", 1) for l in out.splitlines() if l.startswith("LEAN_PATH="))
LEAN = subprocess.run(["lake", "env", "where", "lean"], cwd=ROOT, capture_output=True, text=True).stdout.splitlines()[0]
def lean(p):
    r = subprocess.run([LEAN, "-M", "4096", "-DmaxSynthPendingDepth=3", "-DrelaxedAutoImplicit=false", str(p)], cwd=ROOT, env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=300); return r.returncode, r.stdout+r.stderr
t0 = time.time(); log = Path(sys.argv[1]).read_text(encoding="utf-8", errors="replace"); jobs = []; tok = []; files = sorted(DIR.glob("*.lean")); OUT = ROOT/"workspace"/"s36_check_modules.json"
old = json.loads(OUT.read_text(encoding="utf-8")) if OUT.exists() else dict(sha256={}, imports=[]); BAD = "nknown option|nknown tactic|emory|failed to read"
flagged = {(x["file"], x["import_"]) for x in old["imports"] if not x["needed"] or re.search(BAD, x["first_error"])}; same = {f.name for f in files if old["sha256"].get(f.name) == hashlib.sha256(f.read_bytes()).hexdigest()}
for f in files:
    tok += al.scan_forbidden(f.name, f)
    L = f.read_text(encoding="utf-8").splitlines(keepends=True); I = [i for i, l in enumerate(L) if re.match(r"\s*(public\s+)?import\s", l)]
    for i in I:
        if f.name in same and (f.name, L[i].strip()) not in flagged: continue
        t = TMP/("imp_%s_%d.lean" % (f.stem, i)); rep = ["public import Mathlib.Tactic.Ring\n"] if len(I) == 1 and any("linter.style" in l for l in L) else ["public import AutoMath.WeakVarK2Pos.Check\n"] if "Cert" in f.stem and "Pos.VPos" in L[i] else []
        t.write_text("".join(L[:i]+rep+L[i+1:]), encoding="utf-8"); jobs.append((f.name, L[i].strip(), t))
with ThreadPoolExecutor(3) as ex: res = list(ex.map(lambda j: lean(j[2]), jobs))
imps = [x for x in old["imports"] if x["file"] in same and (x["file"], x["import_"]) not in flagged]
for (n, imp, t), (rc, o) in zip(jobs, res):
    first = next((x.split("error", 1)[-1].strip() for x in o.splitlines() if "error" in x), ""); imps.append(dict(file=n, import_=imp, needed=rc != 0, first_error=first[:160])); t.unlink()
warn = [l for l in log.splitlines() if re.match(r"(warning|error)", l)]; sha = {f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in files}
bad = [x for x in imps if not x["needed"]]; unclear = [x for x in imps if re.search(BAD, x["first_error"])]
rep = dict(modules=len(files), checked=sorted({x["file"] for x in imps}), tokens=tok, build_warnings=warn, build_completed="Build completed successfully" in log, import_trials=len(imps), trials_now=len(jobs), unused_imports=bad, unclear=unclear, imports=imps, sha256=sha)
rep["passed"] = len(rep["checked"]) == len(files) and not (tok or warn or bad or unclear) and rep["build_completed"]
OUT.write_text(json.dumps(rep, indent=1, ensure_ascii=False), encoding="utf-8")
print(json.dumps({k: v for k, v in rep.items() if k not in ("imports", "sha256", "checked")}, indent=1, ensure_ascii=False), "%.0fs" % (time.time()-t0)); sys.exit(not rep["passed"])
