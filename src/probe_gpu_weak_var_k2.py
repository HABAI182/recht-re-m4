#!/usr/bin/env python3
"""RTX 5060 GPU microscope for Recht-Re weak-variance-conj (k=2,3,4) & Duet's Conjecture R2-op / R2-scalar."""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import time
import torch

device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
print(f"Using device: {device}", flush=True)


def make_psd_batch(B, n, d, rank, complex_mode=True, seed=0):
    g = torch.Generator(device=device).manual_seed(seed)
    if complex_mode:
        re = torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64)
        im = torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64)
        L = torch.complex(re, im)
    else:
        L = torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64)
    return L


def build_A(L, complex_mode=True):
    # A = L @ L^H, scaled by random per-matrix positive weights (exp of norm)
    if complex_mode:
        A = L @ L.conj().transpose(-1, -2)
    else:
        A = L @ L.transpose(-1, -2)
    return A


def eval_k2_metrics(A):
    # A: (B, n, d, d) Hermitian PSD
    B, n, d, _ = A.shape
    A2 = A @ A
    P = A2.sum(dim=1)  # (B, d, d)
    Q = (A2 @ A2).sum(dim=1)
    # T = sum_b A_b P A_b
    T = (A @ P.unsqueeze(1) @ A).sum(dim=1)
    W = T - Q
    # Phi(T) = sum_b A_b T A_b
    PhiT = (A @ T.unsqueeze(1) @ A).sum(dim=1)

    eigW = torch.linalg.eigvalsh(W)
    eigT = torch.linalg.eigvalsh(T)
    ratio = eigW[:, -1] / (eigT[:, -1].clamp(min=1e-15))

    # P^{1/2}
    evalsP, evecsP = torch.linalg.eigh(P)
    sqrtP = (evecsP * evalsP.clamp(min=0.0).sqrt().unsqueeze(-2)) @ evecsP.conj().transpose(-1, -2)
    M_r2op = (1.0 - 1.0 / n) * PhiT - sqrtP @ W @ sqrtP
    # Normalize by ||PhiT|| for scale invariance
    eigPhiT = torch.linalg.eigvalsh(PhiT)[:, -1].clamp(min=1e-15)
    min_r2op = torch.linalg.eigvalsh(M_r2op)[:, 0] / eigPhiT
    return ratio, min_r2op


def optimize_k2(n, d, rank, complex_mode=True, B=256, steps=250, mode="ratio", seed=0):
    L = make_psd_batch(B, n, d, rank, complex_mode, seed=seed)
    # Give skewed initial scales to escape all-equal manifold (Duet Lemma 4.1!)
    g = torch.Generator(device=device).manual_seed(seed + 1000)
    scales = torch.exp(1.5 * torch.randn((B, n, 1, 1), generator=g, device=device, dtype=torch.float64))
    L = (L * scales).detach().requires_grad_(True)
    opt = torch.optim.Adam([L], lr=0.08)
    best_val = -1e9 if mode == "ratio" else 1e9
    best_A = None
    for step in range(steps):
        opt.zero_grad()
        A = build_A(L, complex_mode)
        ratio, min_r2op = eval_k2_metrics(A)
        if mode == "ratio":
            loss = -ratio.sum()
            cur = ratio.max().item()
            if cur > best_val:
                best_val = cur
                idx = ratio.argmax().item()
                best_A = A[idx].detach().clone()
        else:
            loss = min_r2op.sum()
            cur = min_r2op.min().item()
            if cur < best_val:
                best_val = cur
                idx = min_r2op.argmin().item()
                best_A = A[idx].detach().clone()
        loss.backward()
        opt.step()
    return best_val, best_A


def eval_k3_k4_ratio(A, k):
    # Exact recursion for E_wo and E_wr for k=3,4 on small n <= 6
    B, n, d, _ = A.shape
    # E_wr = Phi^k(I) / n^k
    X = torch.eye(d, device=A.device, dtype=A.dtype).expand(B, d, d)
    for _ in range(k):
        X = (A @ X.unsqueeze(1) @ A).sum(dim=1) / n
    ewr_max = torch.linalg.eigvalsh(X)[:, -1].clamp(min=1e-15)

    # E_wo by exact tuple enumeration for small n
    import itertools
    Ewo = torch.zeros((B, d, d), device=A.device, dtype=A.dtype)
    cnt = 0
    for tup in itertools.permutations(range(n), k):
        # A_{i_k} ... A_{i_1} A_{i_1} ... A_{i_k}
        M = A[:, tup[0]] @ A[:, tup[0]]
        for idx in tup[1:]:
            M = A[:, idx] @ M @ A[:, idx]
        Ewo = Ewo + M
        cnt += 1
    Ewo = Ewo / cnt
    ewo_max = torch.linalg.eigvalsh(Ewo)[:, -1]
    return ewo_max / ewr_max


def optimize_k34(k, n, d, rank, complex_mode=True, B=64, steps=180, seed=0):
    L = make_psd_batch(B, n, d, rank, complex_mode, seed=seed)
    g = torch.Generator(device=device).manual_seed(seed + 2000)
    scales = torch.exp(1.5 * torch.randn((B, n, 1, 1), generator=g, device=device, dtype=torch.float64))
    L = (L * scales).detach().requires_grad_(True)
    opt = torch.optim.Adam([L], lr=0.07)
    best_val = -1e9
    for _ in range(steps):
        opt.zero_grad()
        A = build_A(L, complex_mode)
        r = eval_k3_k4_ratio(A, k)
        cur = r.max().item()
        if cur > best_val:
            best_val = cur
        (-r.sum()).backward()
        opt.step()
    return best_val


if __name__ == "__main__":
    t0 = time.time()
    print("=== 1. Testing k=2 weak-variance ratio (target <= 1 - 1/n) ===", flush=True)
    for n in (3, 4, 5, 6):
        target = 1.0 - 1.0 / n
        for d, rank in ((2, 1), (2, 2), (3, 1), (3, 3), (4, 2)):
            for cplx in (False, True):
                v, _ = optimize_k2(n, d, rank, complex_mode=cplx, B=256, steps=220, mode="ratio", seed=n*100+d*10+rank+int(cplx))
                flag = "  <-- VIOLATION!!" if v > target + 1e-6 else ""
                print(f"k=2 n={n} d={d} r={rank} {'C' if cplx else 'R'}: max_ratio={v:.8f} (target={target:.8f}){flag}", flush=True)

    print("\n=== 2. Testing Duet's Conjecture R2-op: min eig((1-1/n)Phi(T) - P^{1/2} W P^{1/2}) / ||Phi(T)|| ===", flush=True)
    for n in (2, 3, 4, 5):
        for d, rank in ((2, 1), (2, 2), (3, 1), (3, 3), (4, 2)):
            for cplx in (False, True):
                v, _ = optimize_k2(n, d, rank, complex_mode=cplx, B=256, steps=220, mode="r2op", seed=5000+n*100+d*10+rank+int(cplx))
                flag = "  <-- R2-OP REFUTED!!" if v < -1e-6 else ""
                print(f"R2-op n={n} d={d} r={rank} {'C' if cplx else 'R'}: min_eig={v:+.8e}{flag}", flush=True)

    print("\n=== 3. Testing k=3, 4 weak-variance ratio (target <= 1.0) ===", flush=True)
    for k, n in ((3, 3), (3, 4), (4, 4)):
        for d, rank in ((2, 1), (3, 1), (3, 3), (4, 2)):
            v = optimize_k34(k, n, d, rank, complex_mode=True, B=64, steps=160, seed=9000+k*100+n*10+d)
            flag = "  <-- VIOLATION!!" if v > 1.0 + 1e-6 else ""
            print(f"k={k} n={n} d={d} r={rank} C: max_ratio={v:.8f}{flag}", flush=True)

    print(f"\nDone in {time.time() - t0:.1f}s", flush=True)
