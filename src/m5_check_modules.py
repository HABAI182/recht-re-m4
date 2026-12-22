"""All modules of AutoMath/RechtRe5: forbidden tokens, compiler warnings, and unused imports.
An import is unused when the module still compiles without it. A trial stops at its first error."""
import concurrent.futures as cf, json, os, re, subprocess, sys, time
from pathlib import Path
sys.path.insert(0, 'scripts')
from audit_lean import _ensure_tool_paths, scan_forbidden
_ensure_tool_paths()
env = dict(l.split('=', 1) for l in subprocess.run(['lake', 'env'], capture_output=True, text=True, encoding='utf-8').stdout.splitlines() if '=' in l)
env = {**os.environ, **env}
LEAN = subprocess.run(['lake', 'env', 'lean', '--print-prefix'], capture_output=True, text=True).stdout.strip() + '/bin/lean.exe'
OPT = ['-M', '4000', '-DrelaxedAutoImplicit=false', '-DmaxSynthPendingDepth=3', '-Dweak.linter.mathlibStandardSet=true', '-Dlinter.unusedVariables=true']
tmp = Path('workspace/scratch/imports5'); tmp.mkdir(parents=True, exist_ok=True)
def lean(f, stop):
    p = subprocess.Popen([LEAN, *OPT, str(f)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env, text=True, encoding='utf-8', errors='replace')
    out = []
    for l in p.stdout:
        out.append(l)
        if stop and re.search(r'\berror\b', l): p.kill(); p.wait(); return 1, ''.join(out)
    return p.wait(), ''.join(out)
def job(j):
    f, i, line = j; t0 = time.time()
    if i is None:
        rc, o = lean(f, False); w = [l for l in o.splitlines() if re.search(r'\b(warning|error)\b', l)]
        ok = rc == 0 and not o.strip(); res = 'clean' if ok else f'rc={rc} {w or o[:300]}'
        return ok, f'{f.stem}: compile {res} ({time.time() - t0:.0f}s)'
    g = tmp / f'{f.stem}_{i}.lean'; L = f.read_text(encoding='utf-8').splitlines(keepends=True)
    g.write_text(''.join(L[:i] + L[i + 1:]), encoding='utf-8'); rc, o = lean(g, True); g.unlink()
    if re.search('failed to read|memory|bad_alloc', o): return False, f'{f.stem}: `{line}` RESOURCE FAILURE {o[:200]}'
    err = next((l.split('error', 1)[1][:90] for l in o.splitlines() if 'error' in l), None)
    if rc != 0 and err is None: return False, f'{f.stem}: `{line}` INCONCLUSIVE rc={rc} {o[:200]}'
    return rc != 0, f'{f.stem}: `{line}` ' + ('UNUSED' if rc == 0 else f'needed ({err})') + f' ({time.time() - t0:.0f}s)'
bad = 0; jobs = []
# usage: m5_check_modules.py [workers [module ...]]; default is 4 workers and all modules
WORKERS = int(sys.argv[1]) if len(sys.argv) > 1 else 4
for f in sorted(p for p in Path('AutoMath/RechtRe5').glob('*.lean') if not sys.argv[2:] or p.stem in sys.argv[2:]):
    e = scan_forbidden(f.name, f); t = f.read_text(encoding='utf-8')
    if re.search(r'^\s*(public )?import Mathlib(\.Tactic)?\s*$', t, re.M): e.append('blanket import')
    print(f.name, 'tokens:', e or 'none'); bad += bool(e); jobs.append((f, None, None))
    if f.stem != 'Statement': jobs += [(f, i, l.strip()) for i, l in enumerate(t.splitlines()) if re.match(r'(public )?import ', l)]
with cf.ThreadPoolExecutor(WORKERS) as ex:
    for ok, r in ex.map(job, jobs): bad += not ok; print('  ' if ok else '! ', r, flush=True)
print('RESULT', 'PASS' if bad == 0 else f'FAIL ({bad})'); sys.exit(bad != 0)
