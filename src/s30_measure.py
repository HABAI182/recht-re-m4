"""Compile Lean files with plain `lean` (no output files) and report time and peak memory.
usage: python s30_measure.py [--jobs N] [--mem MB] [--timeout s] file.lean ..."""
import argparse, glob, os, subprocess, tempfile, time
from concurrent.futures import ThreadPoolExecutor
import psutil
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe")
OPTS = ["-Dpp.unicode.fun=true", "-DrelaxedAutoImplicit=false", "-Dweak.linter.mathlibStandardSet=true", "-DmaxSynthPendingDepth=3"]
ap = argparse.ArgumentParser(); ap.add_argument("files", nargs="+")
ap.add_argument("--jobs", type=int, default=3); ap.add_argument("--mem", type=int, default=4096); ap.add_argument("--timeout", type=int, default=55)
ap.add_argument("--emit", action="store_true", help="also write the compiled files; lake rebuilds them later")
a = ap.parse_args()
env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([os.path.join(ROOT, ".lake", "build", "lib", "lean")] + glob.glob(os.path.join(ROOT, ".lake", "packages", "*", ".lake", "build", "lib", "lean"))))
def run(f):
    out = []
    if a.emit:
        o = os.path.join(ROOT, ".lake", "build", "lib", "lean", os.path.splitext(f)[0])
        os.makedirs(os.path.dirname(o), exist_ok=True)
        out = ["-o", o + ".olean", "-i", o + ".ilean"]
    t, peak, tmp = time.time(), 0, tempfile.TemporaryFile()
    p = psutil.Popen([LEAN, "-R", ROOT, "-M", str(a.mem), "-j", "1"] + OPTS + out + [f], cwd=ROOT, env=env, stdout=tmp, stderr=subprocess.STDOUT)
    late, out = False, ""
    while p.poll() is None:
        try: peak = max(peak, p.memory_info().private)
        except psutil.Error: pass
        if time.time() - t > a.timeout: p.kill(); late = True; break
        time.sleep(0.05)
    p.wait()
    tmp.seek(0)
    out = tmp.read().decode("utf8", "replace")
    return "%s rc=%s %.1fs %.0fMB%s\n%s" % (os.path.basename(f), p.returncode, time.time() - t, peak / 2**20, " TIMEOUT" if late else "", out.strip()[:5000])
with ThreadPoolExecutor(a.jobs) as ex:
    for r in ex.map(run, a.files): print(r, flush=True)
