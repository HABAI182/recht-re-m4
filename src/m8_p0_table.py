"""m = 8, pruned L9 basis P0: numerical optimum of both sides on a list of n.  Numerical only.
Per (n, side) several moment scalings and tolerances; kept is the run with the smallest gap + residuals, and the spread is reported.
usage: m8_p0_table.py [workers]"""
import json, os, pickle, sys, time
from concurrent.futures import ProcessPoolExecutor
import ncsos_lib as L
import m8_pruned_l9_probe as P
W = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "workspace")
NS = list(range(8, 21)) + [25, 31, 32, 100]
SC = {"n^-len": lambda p, f: f ** -len(p), "n^-len*2^(len-k)": lambda p, f: f ** -len(p) * 2.0 ** (len(p) - len(set(p))),
      "geo": lambda p, f: f ** (-(len(p) + len(set(p))) / 2)}
def one(a):
    n, sign, sn, tol = a
    raw = pickle.load(open(os.path.join(P.OUT, "m8_P1.pkl"), "rb")); blk = []
    for (X, mk, mu), rows in raw.items():
        B = P.basis(mk, mu, "P1"); I = [i for i, b in enumerate(B) if P.keep("P0", b[0])]
        if I: blk.append((X + str(mu), X, mk, mu, [B[i] for i in I], [[rows[min(i, j)][max(i, j)] for j in I] for i in I]))
    blk = L.at_n(blk, n)
    r = L.solve_moment(blk, n, {tuple(range(8)): sign * n**8}, tol, scale=SC[sn], time_limit=60)
    return a, {k: r[k] for k in ("primal", "dual", "status", "iters", "rp", "rd")}
if __name__ == "__main__":
    t0 = time.time(); jobs = [(n, s, sn, tol) for n in NS for s in (-1, 1) for sn in SC for tol in (1e-8, 1e-6)]; res = {}
    with ProcessPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 10) as ex:
        for (n, s, sn, tol), r in ex.map(one, jobs):
            if "olved" in r["status"] and r["primal"] == r["primal"]: res.setdefault((n, s), []).append((abs(r["primal"] - r["dual"]) + r["rp"] + r["rd"], dict(r, scaling=sn, tol=tol)))
    out = []
    for n in NS:
        d = dict(n=n)
        for s, nm in ((-1, "lower"), (1, "upper")):
            v = res.get((n, s), [])
            d[nm] = dict(min(v, key=lambda x: x[0])[1], runs=len(v), spread=max(x[1]["primal"] for x in v) - min(x[1]["primal"] for x in v)) if v else None
        out.append(d); print(n, *["%s %.7f (dual %.7f, %s, spread %.0e, runs %d)" % (k, d[k]["primal"], d[k]["dual"], d[k]["status"], d[k]["spread"], d[k]["runs"]) if d[k] else k + " FAILED" for k in ("lower", "upper")], flush=True)
    json.dump(dict(basis="P0", note="floating point; sup of -W_8 (lower) and W_8 (upper), normalised so that the inequality is value <= 1", rows=out), open(os.path.join(W, "m8_p0_table.json"), "w"), indent=1); print("%.1fs" % (time.time() - t0))
