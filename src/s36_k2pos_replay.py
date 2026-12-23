"""Replays all constants of the compiled modules of AutoMath/WeakVarK2Pos in a fresh kernel environment, one module per process, three processes at a time.
Uses workspace/scratch/s14/Replay.lean.  Negative control: the type of target_proof replaced by False must be rejected.
 usage: python s36_k2pos_replay.py [part/parts]"""
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent; P = 'AutoMath.WeakVarK2Pos.'; i, k = map(int, (sys.argv[1] if len(sys.argv) > 1 else '0/1').split('/'))
mods = [P+f.stem for f in sorted((ROOT/'AutoMath'/'WeakVarK2Pos').glob('*.lean'))]+[P+'Solution!'+P+'target_proof']; mods = mods[i::k]; t0 = time.time()
def run(m):
    r = subprocess.run(['lake', 'env', 'lean', '--run', 'workspace/scratch/s14/Replay.lean', m], cwd=ROOT, capture_output=True, text=True, encoding='utf-8', errors='replace', timeout=400)
    return m, r.returncode, next((l for l in (r.stdout+r.stderr).splitlines() if l.startswith(('accepted', 'REJECTED'))), (r.stdout+r.stderr)[-300:])
bad = 0
with ThreadPoolExecutor(3) as ex:
    for m, rc, l in ex.map(run, mods): ok = l.startswith('REJECTED') and 'mismatch' in l if '!' in m else rc == 0 and l.startswith('accepted'); bad += not ok; print(l, '' if ok else '<-- FAIL', flush=True)
print('part %d/%d: %d modules, failures %d, %.0fs' % (i, k, len(mods), bad, time.time()-t0)); sys.exit(bad > 0)
