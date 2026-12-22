"""Token scan, line/warning check and unused-import test for every Lean module of the proof."""
import re, subprocess, sys, concurrent.futures as cf
from pathlib import Path
sys.path.insert(0, 'scripts')
from audit_lean import scan_forbidden
files = sorted(Path('AutoMath/RechtRe4').glob('*.lean')); jobs = []
tmp = Path('workspace/scratch/imports'); tmp.mkdir(exist_ok=True)
def lean(f):
    p = subprocess.run(['lake', 'env', 'lean', '-M', '4000', str(f)], capture_output=True, text=True, encoding='utf-8', errors='replace', timeout=280)
    return p.returncode, p.stdout + p.stderr
def trial(f, i, line):
    L = f.read_text(encoding='utf-8').splitlines(keepends=True); g = tmp / f'{f.stem}_{i}.lean'
    g.write_text(''.join(L[:i] + L[i+1:]), encoding='utf-8'); rc, o = lean(g); g.unlink()
    if re.search('failed to read|memory|std::bad_alloc', o): return f'{f.stem}: `{line}` RESOURCE FAILURE'
    return f'{f.stem}: `{line}` ' + ('UNUSED' if rc == 0 else 'needed (' + next((l.split('error', 1)[1][:70] for l in o.splitlines() if 'error' in l), '?') + ')')
for f in files:
    print(f.name, 'forbidden tokens:', scan_forbidden(f.name, f) or 'none')
    t = f.read_text(encoding='utf-8')
    if re.search(r'^\s*(public )?import Mathlib(\.Tactic)?\s*$', t, re.M): print('  BLANKET IMPORT')
    if f.stem == 'Statement': continue
    jobs += [(f, i, l.strip()) for i, l in enumerate(t.splitlines()) if re.match(r'(public )?import ', l)]
with cf.ThreadPoolExecutor(2) as ex:
    for r in ex.map(lambda j: trial(*j), jobs): print(r, flush=True)
