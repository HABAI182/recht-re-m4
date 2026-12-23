"""Compile staged Lean modules with the plain `lean` binary (never `lake`), into workspace/s31_scratch/lean_build/build.
The compiled files of AutoMath/RechtReL7Core are copied there once, so nothing below .lake/build/lib/lean/AutoMath is opened for longer
than the copy and nothing outside workspace/s31_* is written.
usage: python s31_lean_run.py [--jobs 2] [--mem 6000] [--all | module ...] [--timeout s]   (modules relative to AutoMath, e.g. RechtReP0Core.Defs)"""
import argparse, glob, os, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ST = os.path.join(ROOT, "workspace", "s31_k2_pos_lean_staging")
BD = os.path.join(ROOT, "workspace", "s31_scratch", "lean_build")
LEAN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe")
OPTS = ["-Dpp.unicode.fun=true", "-DrelaxedAutoImplicit=false", "-Dweak.linter.mathlibStandardSet=true", "-DmaxSynthPendingDepth=3"]
def path_of(m, base, ext):
    return os.path.join(base, *m.split(".")) + ext
def imports(m):
    s = open(path_of(m, ST, ".lean"), encoding="utf8").read()
    return [x for x in re.findall(r"^(?:public )?import (AutoMath\.\S+)", s, re.M) if os.path.exists(path_of(x, ST, ".lean"))]
def compile_one(m, mem, tmo):
    src, out = path_of(m, ST, ".lean"), path_of(m, BD, ".olean")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([BD] + [p for p in glob.glob(os.path.join(ROOT, ".lake", "packages", "*", ".lake", "build", "lib", "lean"))]))
    t = time.time()
    try:
        r = subprocess.run([LEAN, "-R", ST, "-M", str(mem), "-j", "2"] + OPTS + ["-o", out, "-i", out[:-5] + "ilean", src], cwd=ST, env=env, capture_output=True, text=True, encoding="utf8", timeout=tmo)
        rc, txt = r.returncode, r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        rc, txt = 124, "timeout"
    if rc:
        for f in glob.glob(out + "*"):
            os.remove(f)
    return m, rc, time.time() - t, txt
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mods", nargs="*")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--mem", type=int, default=6000)
    ap.add_argument("--timeout", type=int, default=1500)
    a = ap.parse_args()
    for lib in ("RechtReL7Core", "WeakVarK2", "WeakVarK2Sharp"):
        core = os.path.join(BD, "AutoMath", lib)
        if not os.path.isdir(core):
            shutil.copytree(os.path.join(ROOT, ".lake", "build", "lib", "lean", "AutoMath", lib), core)
    want = ["AutoMath." + m for m in a.mods]
    if a.all:
        want = [os.path.relpath(f, ST)[:-5].replace(os.sep, ".") for f in glob.glob(os.path.join(ST, "AutoMath", "**", "*.lean"), recursive=True)]
    todo, stack = {}, list(want)
    while stack:
        m = stack.pop()
        if m not in todo:
            todo[m] = imports(m)
            stack += todo[m]
    done, stale = {}, {}
    def is_stale(m):
        if m not in stale:
            o, deps = path_of(m, BD, ".olean"), [is_stale(d) for d in todo[m]]
            stale[m] = a.force and m in want or any(deps) or not os.path.exists(o) or os.path.getmtime(o) < os.path.getmtime(path_of(m, ST, ".lean")) or \
                any(os.path.getmtime(path_of(d, BD, ".olean")) > os.path.getmtime(o) for d in todo[m] if os.path.exists(path_of(d, BD, ".olean")))
        return stale[m]
    sys.setrecursionlimit(10000)
    for m in todo:
        if not is_stale(m):
            done[m] = 0
    left, run, bad = [m for m in todo if m not in done], {}, 0
    print(len(todo), "modules,", len(left), "to compile", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(a.jobs) as ex:
        while left or run:
            for m in list(left):
                if any(done.get(d, 0) for d in todo[m]):
                    left.remove(m); done[m] = 1; bad += 1
                    print("SKIP", m, flush=True)
                elif len(run) < a.jobs and all(d in done for d in todo[m]):
                    left.remove(m); run[ex.submit(compile_one, m, a.mem, a.timeout)] = m
            if not run:
                continue
            fin, _ = wait(run, return_when=FIRST_COMPLETED)
            for f in fin:
                m, rc, dt, txt = f.result()
                del run[f]
                done[m] = rc
                bad += rc != 0
                if rc or txt.strip() or dt > 5 or len(todo) < 12:
                    print("%s rc=%d %.1fs %s" % (m, rc, dt, txt.strip()[:6000]), flush=True)
    print("RESULT", "PASS" if not bad else "FAIL %d" % bad, "%.0fs" % (time.time() - t0), flush=True)
    return 1 if bad else 0
if __name__ == "__main__":
    sys.exit(main())
