"""Timeboxed m = 8 probe: pruned L9 bases P0 (injective words <= 4) and P1 (all words <= 3 plus abcd).
Numerical only; not part of the referee verifier.  usage: m8_pruned_l9_probe.py [workers]
Tables are built in parallel by rows; the solves run in parallel, one thread each."""
import json, os, pickle, sys, time
from concurrent.futures import ProcessPoolExecutor, as_completed, TimeoutError as TO
import ncsos_lib as L

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "workspace", "scratch", "s17")
BUDGET_BUILD, BUDGET_ALL = 120, 285


def keep(which, w):
    inj = len(set(w)) == len(w)
    return inj if which == "P0" else (len(w) <= 3 or inj)


def basis(marked, mu, which):
    return [b for b in L.basis(4, marked, mu) if keep(which, b[0])]


def row(task):
    X, marked, mu, i = task
    B = basis(marked, mu, "P1")
    T = L.tableau(mu)
    rows, cols = T
    G = list(L.colgroup(cols))
    p, out = B[i], {}
    for j in range(i, len(B)):
        q, d = B[j], {}
        for lm in L.placements(p, rows[1:]):
            for s, g in G:
                for rm in L.placements(q, [[g[x] for x in r] for r in rows[1:]]):
                    L.accumulate(d, p[0], lm, q[0], rm, X, marked, s)
        out[j] = {k: v for k, v in d.items() if v}
    return task, out


def selftest(tables):
    """compare with the library's own block() on small blocks"""
    for X, marked, mu in (("A0", False, (1,)), ("Ak", True, (2, 1)), ("Ak", True, (2, 2))):
        B = basis(marked, mu, "P0")
        _, M = L.block(X, 4, marked, mu, B)
        full = basis(marked, mu, "P1")
        ix = [full.index(b) for b in B]
        for a, i in enumerate(ix):
            for b, j in enumerate(ix):
                if a <= b and M[a][b] != tables[X, marked, mu][i][j]:
                    return False
    return True


def solve(which, n, sign, scaling):
    t = time.time()
    raw = pickle.load(open(os.path.join(OUT, "m8_P1.pkl"), "rb"))
    blk = []
    for (X, marked, mu), rows in raw.items():
        B = basis(marked, mu, "P1")
        I = [i for i, b in enumerate(B) if keep(which, b[0])]
        if I:
            M = [[rows[min(i, j)][max(i, j)] for j in I] for i in I]
            blk.append((X + str(mu), X, marked, mu, [B[i] for i in I], M))
    blk = L.at_n(blk, n)
    sizes = [len(b[2]) for b in blk]
    pats = {p for _, _, _, E in blk for R in E for d in R for p in d}
    sc = {"orbit": None, "n^-k": lambda p, f: f ** -len(set(p)), "geo": lambda p, f: f ** (-(len(p) + len(set(p))) / 2),
          "n^-len": lambda p, f: f ** -len(p), "n^-len*2^(len-k)": lambda p, f: f ** -len(p) * 2.0 ** (len(p) - len(set(p)))}[scaling]
    r = L.solve_moment(blk, n, {tuple(range(8)): sign * n**8}, 1e-8, scale=sc, time_limit=100)
    return dict(basis=which, n=n, side="upper" if sign > 0 else "lower", scaling=scaling, max_block=max(sizes),
                gram_entries=sum(k * (k + 1) // 2 for k in sizes), equalities=len(pats), primal=r["primal"],
                dual=r["dual"], status=r["status"], iters=r["iters"], rp=r["rp"], rd=r["rd"], seconds=round(time.time() - t, 1))


def main():
    t0, wk = time.time(), int(sys.argv[1]) if len(sys.argv) > 1 else 12
    os.makedirs(OUT, exist_ok=True)
    f = os.path.join(OUT, "m8_P1.pkl")
    if not os.path.exists(f):
        keys = [(X, mk, mu) for X, mk in (("A0", False), ("Ak", True)) for mu in L.SHAPES if basis(mk, mu, "P1")]
        tasks = [k + (i,) for k in keys for i in range(len(basis(k[1], k[2], "P1")))]
        tab = {k: {} for k in keys}
        ex = ProcessPoolExecutor(wk)
        try:
            for fu in as_completed([ex.submit(row, t) for t in tasks], timeout=BUDGET_BUILD):
                t, o = fu.result()
                tab[t[:3]][t[3]] = o
        except TO:
            print("STOP: table build exceeded", BUDGET_BUILD, "s", flush=True)
            for p in list(ex._processes.values()):
                p.kill()
            return 1
        ex.shutdown()
        good = selftest(tab)
        print("selftest against library blocks:", good, flush=True)
        if not good:
            return 1
        pickle.dump(tab, open(f, "wb"))
    print(f"tables ready {time.time() - t0:.1f} s", flush=True)
    jobs = [(b, n, s, sc) for b in ("P0", "P1") for n, s in ((14, -1), (15, -1), (11, 1), (12, 1)) for sc in ("n^-k", "geo", "n^-len", "n^-len*2^(len-k)")]
    res = []
    ex = ProcessPoolExecutor(min(wk, 8))
    fs = {ex.submit(solve, *j): j for j in jobs}
    try:
        for fu in as_completed(fs, timeout=max(10, BUDGET_ALL - (time.time() - t0))):
            r = fu.result()
            res.append(r)
            print(json.dumps(r), flush=True)
    except TO:
        print("STOP: time budget reached;", len(res), "of", len(jobs), "solves finished", flush=True)
        for p in list(ex._processes.values()):
            p.kill()
    json.dump(dict(total_seconds=round(time.time() - t0, 1), finished=len(res), planned=len(jobs), runs=res),
              open(os.path.join(HERE, "..", "workspace", "s16_m8_pruned_l9_probe.json"), "w"), indent=1)
    print(f"total {time.time() - t0:.1f} s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
