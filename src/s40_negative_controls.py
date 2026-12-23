"""Negative controls for src/check_unified_paper.py: with one planted error at a time the program must fail. No file is changed;
the error is inserted when the program reads the file.   usage: python src/s40_negative_controls.py"""
import json, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
R = Path(__file__).resolve().parents[1]; P, B, Z, S = 'recht_re_unified.tex', 'README.md', 'RechtRe_unified_zh.md', 'SPLIT_PLAN.md'
M = [(P, 'e58becff99', 'e58becff98'), (P, '& $429$', '& $428$'), (P, '$n\\ge13289$ by one', '$n\\ge13290$ by one'), (P, '$5.9\\cdot10^{-26}$', '$5.8\\cdot10^{-26}$'), (P, '\\cite{DeSa2020}', '\\cite{DeSa2021}'), (P, '\\frac{657}{4177}', '\\frac{656}{4177}'),
     (B, 'df117fea62', 'df117fea63'), (B, 'SPLIT_PLAN.md)', 'SPLIT_PLANS.md)'), (B, '| 8 | `n ≥ 14`', '| 8 | `n ≥ 15`'), (Z, '8176', '8175'), (Z, '| 14 | 11 | 14 |', '| 14 | 10 | 14 |'), (S, '`thm:rate`', '`thm:rates`')]
RUN = r'''
import sys, pathlib, runpy, concurrent.futures as cf
f, a, b = sys.argv[1:4]; old = pathlib.Path.read_text; seen = []
def new(self, *x, **y):
    t = old(self, *x, **y)
    if self.name == f and a in t: seen.append(1); t = t.replace(a, b, 1)
    return t
pathlib.Path.read_text = new; cf.ProcessPoolExecutor = cf.ThreadPoolExecutor; sys.path.insert(0, 'src'); sys.argv = ['x']
try: runpy.run_path('src/check_unified_paper.py', run_name='__main__')
finally: print('PLANTED' if seen or a == '' else 'NOT PLANTED')
'''
def one(m):
    o = subprocess.run([sys.executable, '-X', 'utf8', '-c', RUN, *m], cwd=R, capture_output=True, text=True, encoding='utf-8', timeout=200); g = re.search(r'\{.*\n\}', o.stdout, re.S); bad = json.loads(g[0])['failed'] if g else ['no output: '+o.stderr[-300:]]
    return m, o.returncode, bad, 'NOT PLANTED' not in o.stdout and g is not None
if __name__ == '__main__':
    good = True
    with ThreadPoolExecutor(5) as ex:
        for m, rc, bad, ran in ex.map(one, [(P, '', '')]+M):
            want = 0 if m[1] == '' else 1; ok = ran and rc == want; good &= ok; print('ok  ' if ok else 'FAIL', m[0], repr(m[1]), '->', repr(m[2]), '|', '; '.join(x[:90] for x in bad) or 'no failure', flush=True)
    print('ALL PASS' if good else 'FAILED', flush=True); sys.exit(0 if good else 1)
