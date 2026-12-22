"""All modules of AutoMath/RechtRe5Upper: forbidden tokens, blanket imports, compiler messages, and unused `public import` lines.

usage: m6_check_modules.py [workers]
Generated modules (L*.lean, U*.lean): an import is needed when the importing file names a declaration that only the imported file
defines, or when it is the only import.  All other imports are removed one at a time; the import is unused if the module still compiles.
A trial stops at its first error.  Compiler messages come from the lake build traces, which store the messages of every module."""
import concurrent.futures as cf, json, os, re, subprocess, sys, time
from pathlib import Path
sys.path.insert(0, 'scripts')
from audit_lean import _ensure_tool_paths, scan_forbidden, strip_lean_comments
_ensure_tool_paths()
DIR, TMP = Path('AutoMath/RechtRe5Upper'), Path('workspace/scratch/s23/imports'); TMP.mkdir(parents=True, exist_ok=True)
env = dict(l.split('=', 1) for l in subprocess.run(['lake', 'env'], capture_output=True, text=True, encoding='utf-8').stdout.splitlines() if '=' in l)
env = {**os.environ, **env, 'LEAN_NUM_THREADS': '2'}
LEAN = subprocess.run(['lake', 'env', 'lean', '--print-prefix'], capture_output=True, text=True).stdout.strip() + '/bin/lean.exe'
OPT = ['-M', '4096', '-DrelaxedAutoImplicit=false', '-DmaxSynthPendingDepth=3', '-Dweak.linter.mathlibStandardSet=true']
files = {f.stem: f.read_text(encoding='utf-8') for f in sorted(DIR.glob('*.lean'))}
imports = {k: re.findall(r'^\s*(?:public )?import (\S+)', t, re.M) for k, t in files.items()}
code = {k: strip_lean_comments(t) for k, t in files.items()}
decls = {k: set(re.findall(r'^(?:noncomputable )?(?:theorem|def) (\S+)', t, re.M)) for k, t in code.items()}
bad, trials = 0, []
for k, t in files.items():
    e = scan_forbidden(k, DIR / f'{k}.lean')
    if re.search(r'^\s*(public )?import Mathlib(\.Tactic)?\s*$', t, re.M): e.append('blanket import')
    tr = Path(f'.lake/build/lib/lean/AutoMath/RechtRe5Upper/{k}.trace')
    log = json.loads(tr.read_text(encoding='utf-8')).get('log') if tr.exists() else None
    if log is None: e.append('no build trace')
    elif any(m.get('level') in ('warning', 'error') for m in log): e.append(f'messages {log}')
    if e: bad += 1; print('!', k, e)
    if k == "Statement" or len(imports[k]) == 1: continue
    words = set(re.findall(r"[\w₀-₉']+", re.sub(r'^\s*public import.*$', '', code[k], flags=re.M)))
    for i in imports[k]:
        m = i.rsplit('.', 1)[-1]
        others = set().union(*[decls[n] for n in files if n[0] == k[0] and n not in (m, k)]) if m in files else set()
        if not (re.match(r'[LU](Kernel|Data|Cert|Words|M\d|Sdd|Star)', k) and m in files and (decls[m] - others) & words): trials.append((k, i))
print(len(files), 'modules,', sum(map(len, imports.values())), 'imports,', len(trials), 'removal trials', flush=True)
def trial(a):
    k, i = a; t0 = time.time(); g = TMP / f'{k}_{i}.lean'
    g.write_text(re.sub(rf'^public import {re.escape(i)}\n', '', files[k], flags=re.M), encoding='utf-8')
    p = subprocess.Popen([LEAN, *OPT, str(g)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env, text=True, encoding='utf-8', errors='replace')
    out = ''
    for l in p.stdout:
        out += l
        if re.search(r'\berror\b', l): p.kill(); break
    rc = p.wait(); g.unlink(); err = re.search(r'error.*', out)
    if re.search('failed to read|memory|bad_alloc', out): v = 'RESOURCE FAILURE'
    else: v = 'needed' if err else 'UNUSED' if rc == 0 else 'INCONCLUSIVE'
    return v == 'needed', f'{k}: {i} {v} ({err.group(0)[:80] if err else out[:80]}) {time.time() - t0:.0f}s'
with cf.ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 3) as ex:
    for ok, r in ex.map(trial, trials): bad += not ok; print(' ' if ok else '!', r, flush=True)
print('RESULT', 'PASS' if bad == 0 else f'FAIL ({bad})'); sys.exit(bad != 0)
