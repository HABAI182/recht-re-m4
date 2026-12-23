"""Checks on every module of AutoMath/UpperBoundFactor3 that audit_lean.py does not make:
forbidden tokens, compiler warnings, and `public import` lines that can be dropped.
At most three Lean processes run at once. The only import of a file is replaced by another one in
its trial (for Phase.lean by the lighter Trigonometric.Basic: Mathlib.Tactic contains the import).
Optional arguments: the names of the files to check; the other entries of the report are kept."""
import hashlib, json, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import audit_lean as al
al._ensure_tool_paths()
DIR = ROOT / "AutoMath" / "UpperBoundFactor3"
TMP = ROOT / "workspace" / "s33_scratch"
TMP.mkdir(exist_ok=True)
FLAGS = ["-M", "4096", "-D", "weak.linter.mathlibStandardSet=true", "-D", "pp.unicode.fun=true",
         "-D", "relaxedAutoImplicit=false", "-D", "maxSynthPendingDepth=3"]

def lean(path):
    rc, out, err = al.run_cmd(["lake", "env", "lean", *FLAGS, str(path)], cwd=ROOT, timeout=200)
    return rc, (out + err)

OUT = ROOT / "workspace" / "s33_check_modules.json"
only = set(sys.argv[1:])
jobs = []
rep = {"tokens": [], "warnings": [], "imports": []}
if only:
    old = json.loads(OUT.read_text(encoding="utf-8"))
    for k in ("warnings", "imports"):
        rep[k] = [x for x in old[k] if x["file"] not in only]
sha = {f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(DIR.glob("*.lean"))}
for f in sorted(DIR.glob("*.lean")):
    if only and f.name not in only:
        continue
    rep["tokens"] += al.scan_forbidden(f.name, f)
    jobs.append((f.name, None, f))
    lines = f.read_text(encoding="utf-8").splitlines(keepends=True)
    n_imp = sum(1 for l in lines if re.match(r"\s*(public\s+)?import\s", l))
    for i, l in enumerate(lines):
        if re.match(r"\s*(public\s+)?import\s", l):
            t = TMP / f"imp_{f.stem}_{i}.lean"
            t.write_text("".join(lines[:i] + ["public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic\n"] * (n_imp == 1) + lines[i+1:]), encoding="utf-8")
            jobs.append((f.name, l.strip(), t))
with ThreadPoolExecutor(3) as ex:
    res = list(ex.map(lambda j: lean(j[2]), jobs))
for (name, imp, t), (rc, out) in zip(jobs, res):
    if imp is None:
        w = [x for x in out.splitlines() if "warning" in x or "error" in x]
        rep["warnings"].append({"file": name, "rc": rc, "messages": w})
    else:
        first = next((x.split("error:", 1)[-1].strip() for x in out.splitlines() if "error" in x), "")
        rep["imports"].append({"file": name, "import": imp, "needed": rc != 0, "first_error": first})
        t.unlink()
rep["sha256"] = sha
rep["passed"] = (not rep["tokens"] and {x["file"] for x in rep["warnings"]} == set(sha)
    and all(x["rc"] == 0 and not x["messages"] for x in rep["warnings"])
    and all(x["needed"] and "nknown option" not in x["first_error"]
            and "nknown tactic" not in x["first_error"] for x in rep["imports"]))
OUT.write_text(json.dumps(rep, indent=1, ensure_ascii=False), encoding="utf-8")
print(json.dumps(rep, indent=1, ensure_ascii=False))
