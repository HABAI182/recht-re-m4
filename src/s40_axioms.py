"""Axioms of every main theorem, as reported by Lean, with a digest of the Lean sources they were computed from.
usage: python src/s40_axioms.py      writes workspace/s40_axioms.json; needs a finished `lake build`"""
import hashlib, json, re, subprocess, sys
from pathlib import Path
import s40_module_tables as T
OUT = T.R/'workspace/s40_axioms.json'
NAMES = ['%s.%s' % (n, x) for n, *_ in T.MODULES for x in ('target_proof', 'hypotheses_nonvacuous')]+['WeakVarK2Sharp.lemmaK']
def tree():
    """digest of all files under AutoMath/, with line endings normalized"""
    h = hashlib.sha256()
    for p in sorted(T.A.rglob('*.lean'), key=lambda p: p.relative_to(T.A).as_posix()): h.update(p.relative_to(T.A).as_posix().encode()+b'\0'+p.read_bytes().replace(b'\r\n', b'\n')+b'\0')
    return h.hexdigest()
if __name__ == '__main__':
    before = tree(); b = subprocess.run(['lake', 'build', '--no-build'], cwd=T.R, capture_output=True, text=True, encoding='utf-8', timeout=300); assert b.returncode == 0, b.stdout[-800:]
    f = T.R/'workspace/s40_scratch/Axioms.lean'; f.parent.mkdir(exist_ok=True)
    f.write_text('\n'.join(['import AutoMath.%s.Solution' % n for n, *_ in T.MODULES]+['import AutoMath.WeakVarK2Sharp.LemmaK']+['#print axioms AutoMath.%s' % x for x in NAMES])+'\n', encoding='utf-8', newline='\n')
    o = subprocess.run(['lake', 'env', 'lean', str(f)], cwd=T.R, capture_output=True, text=True, encoding='utf-8', timeout=300); assert o.returncode == 0, o.stdout[-800:]+o.stderr[-800:]
    ax = {n: sorted(re.split(r',\s*', l)) for n, l in re.findall(r"'AutoMath\.([\w.]+)' depends on axioms: \[([^\]]*)\]", o.stdout)}
    assert before == tree(); OUT.write_text(json.dumps(dict(build=b.stdout.strip().splitlines()[-1], lean_sources_sha256=before, axioms=ax), indent=1), encoding='utf-8', newline='\n')
    good = sorted(ax) == sorted(NAMES) and all(v == sorted(T.AXIOMS) for v in ax.values()); print('%d theorems, all with axioms %s: %s' % (len(ax), sorted(T.AXIOMS), good), flush=True); sys.exit(0 if good else 1)
