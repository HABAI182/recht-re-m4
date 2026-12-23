"""Compiles modules one by one without writing olean files; prints time and peak memory.
 usage: python s36_k2pos_run_modules.py <parallel processes> <time limit in s> module ..."""
import subprocess, sys, time, threading, queue, psutil, os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); J, TL = int(sys.argv[1]), int(sys.argv[2]); Q = queue.Queue(); bad = []
env = dict(os.environ, **dict(l.split('=', 1) for l in subprocess.run(['lake', 'env'], cwd=ROOT, capture_output=True, text=True).stdout.splitlines() if l.startswith('LEAN_PATH=')))
lean = subprocess.run(['lake', 'env', 'where', 'lean'], cwd=ROOT, capture_output=True, text=True).stdout.splitlines()[0]
for m in sys.argv[3:]: Q.put(m)
def work():
    while True:
        try: m = Q.get_nowait()
        except queue.Empty: return
        t = time.time(); p = subprocess.Popen([lean, '-M', '4096', 'AutoMath/WeakVarK2Pos/%s.lean' % m], cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding='utf-8'); peak = 0; q = psutil.Process(p.pid); to = False
        while p.poll() is None:
            try: peak = max(peak, q.memory_info().private)
            except psutil.Error: pass
            if time.time()-t > TL: p.kill(); to = True
            time.sleep(.1)
        o = p.stdout.read()[:1500]
        if p.returncode or o: bad.append(m)
        print('%-12s rc %s %5.1fs peak %5d MB %s' % (m, 'TIMEOUT' if to else p.returncode, time.time()-t, peak >> 20, o), flush=True)
T = [threading.Thread(target=work) for _ in range(J)]
for t in T: t.start()
for t in T: t.join()
print('failed or not silent:', bad); sys.exit(bool(bad))
