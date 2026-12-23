"""Independent kernel replay (workspace/scratch/s14/Replay.lean) of the hand-written and assembly modules of m = 8, one module per process.
The generated modules with single `decide +kernel` checks are not replayed here.   usage: s30_replay.py [workers]"""
import glob, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([os.path.join(R, ".lake", "build", "lib", "lean")] + glob.glob(os.path.join(R, ".lake", "packages", "*", ".lake", "build", "lib", "lean"))))
LEAN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe")
P, E = "AutoMath.RechtReP0Core.", "AutoMath.RechtRe8."
mods = [P + x for x in "Patterns Perm Level Certificate Weights".split()] + [E + x for x in "Statement Bounds WitnessFamily Witnesses Positive Solution".split()] + [E + s + x for s in "LU" for x in "Frame0 Frame1 Words Pos Cert Conv0".split()]
mods.append(E + "Solution!AutoMath.RechtRe8.target_proof")                # altered statement, must be rejected
def one(m):
    p = subprocess.run([LEAN, "-M", "4096", "--run", os.path.join(R, "workspace", "scratch", "s14", "Replay.lean"), m], env=env, cwd=R, capture_output=True, text=True, encoding="utf8", errors="replace")
    ok = ("REJECTED" in p.stdout) if "!" in m else p.returncode == 0 and "accepted" in p.stdout
    return ok, (p.stdout + p.stderr).strip()[:300] or "no output, rc=%d" % p.returncode
bad = 0
with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 3) as ex:
    for ok, t in ex.map(one, mods):
        bad += not ok
        print(" " if ok else "!", t, flush=True)
print(len(mods), "runs, RESULT", "PASS" if not bad else "FAIL %d" % bad)
