#!/usr/bin/env python3
"""RTX 5060 GPU test of Duet Channel 3 Report 2 candidates:
1. R2-op on scaled rank-2 projections (height vs rank diagnostic)
2. Route A: iterated R(k): Phi^k(I)^{1/2} W Phi^k(I)^{1/2} <= c Phi^k(T) for k=2,3,4
3. Route B: Perron limit R_inf: lambda_max(W) <= c * rho(Phi) * Tr(Z P) / Tr(Z)
4. R2-scalar: c <v, Phi(T) v> - <v, W v><v, P v> at general rank
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import time
import torch

device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
print(f"Using device: {device}", flush=True)


def make_psd_batch(B, n, d, rank, seed=0, near_equal=False):
    g = torch.Generator(device=device).manual_seed(seed)
    re = torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64)
    im = torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64)
    L = torch.complex(re, im)
    if near_equal:
        base = L[:, :1].expand(B, n, d, rank)
        L = base + 0.15 * L
    else:
        scales = torch.exp(1.5 * torch.randn((B, n, 1, 1), generator=g, device=device, dtype=torch.float64))
        L = L * scales
    return L


def make_scaled_proj_batch(B, n, d, rank, seed=0):
    g = torch.Generator(device=device).manual_seed(seed)
    re = torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64)
    im = torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64)
    M = torch.complex(re, im)
    Q, _ = torch.linalg.qr(M)  # (B, n, d, rank) orthonormal columns
    scales = torch.exp(1.2 * torch.randn((B, n, 1, 1), generator=g, device=device, dtype=torch.float64))
    return scales * (Q @ Q.conj().transpose(-1, -2))


def phi_apply(A, X):
    # A: (B, n, d, d), X: (B, d, d) -> sum_b A_b X A_b
    return (A @ X.unsqueeze(1) @ A).sum(dim=1)


def sqrt_psd(M):
    evals, evecs = torch.linalg.eigh(M)
    return (evecs * evals.clamp(min=0.0).sqrt().unsqueeze(-2)) @ evecs.conj().transpose(-1, -2)


def test_scaled_proj_r2op():
    print("=== Test 1: R2-op on scaled rank-2 projections A_a = r_a Pi_a ===", flush=True)
    for n, d, r in ((2, 4, 2), (3, 4, 2), (4, 4, 2), (4, 5, 2)):
        c = 1.0 - 1.0 / n
        A = make_scaled_proj_batch(512, n, d, r, seed=100*n+d)
        A2 = A @ A
        P = A2.sum(dim=1)
        Q = (A2 @ A2).sum(dim=1)
        T = phi_apply(A, P)
        W = T - Q
        PhiT = phi_apply(A, T)
        sP = sqrt_psd(P)
        M = c * PhiT - sP @ W @ sP
        normPhiT = torch.linalg.eigvalsh(PhiT)[:, -1].clamp(min=1e-15)
        mn = (torch.linalg.eigvalsh(M)[:, 0] / normPhiT).min().item()
        flag = "  <-- FAILED!" if mn < -1e-6 else "  (PASSED random batch)"
        print(f"Scaled proj n={n} d={d} r={r}: min_eig={mn:+.3e}{flag}", flush=True)


def test_iterated_Rk(k_iter, n, d, rank, B=256, steps=180, seed=0):
    c = 1.0 - 1.0 / n
    L = make_psd_batch(B, n, d, rank, seed=seed).detach().requires_grad_(True)
    opt = torch.optim.Adam([L], lr=0.06)
    best = 1e9
    for _ in range(steps):
        opt.zero_grad()
        A = L @ L.conj().transpose(-1, -2)
        A2 = A @ A
        P = A2.sum(dim=1)
        Q = (A2 @ A2).sum(dim=1)
        T = phi_apply(A, P)
        W = T - Q
        # Phi^k(I) and Phi^k(T)
        Yk = P
        Tk = phi_apply(A, T)
        for _ in range(k_iter - 1):
            Yk = phi_apply(A, Yk)
            Tk = phi_apply(A, Tk)
        sY = sqrt_psd(Yk)
        M = c * Tk - sY @ W @ sY
        normTk = torch.linalg.eigvalsh(Tk)[:, -1].clamp(min=1e-15)
        mn = torch.linalg.eigvalsh(M)[:, 0] / normTk
        cur = mn.min().item()
        if cur < best:
            best = cur
        mn.sum().backward()
        opt.step()
    return best


def test_R_inf(n, d, rank, B=256, steps=140, near_equal=False, seed=0):
    c = 1.0 - 1.0 / n
    L = make_psd_batch(B, n, d, rank, seed=seed, near_equal=near_equal).detach().requires_grad_(True)
    opt = torch.optim.Adam([L], lr=0.04)
    best = 1e9
    for _ in range(steps):
        opt.zero_grad()
        A = L @ L.conj().transpose(-1, -2)
        A2 = A @ A
        P = A2.sum(dim=1)
        Q = (A2 @ A2).sum(dim=1)
        T = phi_apply(A, P)
        W = T - Q
        # Power iteration for Perron eigenmatrix Z of Phi
        Z = torch.eye(d, device=device, dtype=torch.complex128).expand(B, d, d).clone()
        for _ in range(25):
            Z_next = phi_apply(A, Z)
            tr = Z_next.diagonal(dim1=-2, dim2=-1).real.sum(dim=-1, keepdim=True).unsqueeze(-1).clamp(min=1e-15)
            Z = Z_next / tr
        PhiZ = phi_apply(A, Z)
        # rho = Tr(PhiZ) / Tr(Z) since Tr(Z)=1
        rho = PhiZ.diagonal(dim1=-2, dim2=-1).real.sum(dim=-1)
        trZP = (Z @ P).diagonal(dim1=-2, dim2=-1).real.sum(dim=-1)
        rhs = c * rho * trZP
        lhs = torch.linalg.eigvalsh(W)[:, -1]
        margin = (rhs - lhs) / rhs.clamp(min=1e-15)
        cur = margin.min().item()
        if cur < best:
            best = cur
        margin.sum().backward()
        opt.step()
    return best


def test_R2_scalar(n, d, rank, B=256, steps=200, seed=0):
    c = 1.0 - 1.0 / n
    L = make_psd_batch(B, n, d, rank, seed=seed).detach().requires_grad_(True)
    g = torch.Generator(device=device).manual_seed(seed + 77)
    v = torch.complex(torch.randn((B, d, 1), generator=g, device=device, dtype=torch.float64),
                      torch.randn((B, d, 1), generator=g, device=device, dtype=torch.float64)).detach().requires_grad_(True)
    opt = torch.optim.Adam([L, v], lr=0.06)
    best = 1e9
    for _ in range(steps):
        opt.zero_grad()
        A = L @ L.conj().transpose(-1, -2)
        A2 = A @ A
        P = A2.sum(dim=1)
        Q = (A2 @ A2).sum(dim=1)
        T = phi_apply(A, P)
        W = T - Q
        PhiT = phi_apply(A, T)
        vn = v / v.norm(dim=-2, keepdim=True).clamp(min=1e-12)
        vPhiTv = (vn.conj().transpose(-1, -2) @ PhiT @ vn).squeeze(-1).squeeze(-1).real
        vWv = (vn.conj().transpose(-1, -2) @ W @ vn).squeeze(-1).squeeze(-1).real
        vPv = (vn.conj().transpose(-1, -2) @ P @ vn).squeeze(-1).squeeze(-1).real
        margin = (c * vPhiTv - vWv * vPv) / (vPhiTv.clamp(min=1e-15))
        cur = margin.min().item()
        if cur < best:
            best = cur
        margin.sum().backward()
        opt.step()
    return best


if __name__ == "__main__":
    t0 = time.time()
    test_scaled_proj_r2op()
    print("\n=== Test 2: Route A Iterated R(k) for k=2, 3, 4 ===", flush=True)
    for k_iter in (2, 3, 4):
        for n, d, r in ((2, 3, 3), (3, 3, 3), (4, 3, 3), (4, 4, 2)):
            mn = test_iterated_Rk(k_iter, n, d, r, B=192, steps=160, seed=1000*k_iter+10*n+d)
            flag = "  <-- REFUTED!" if mn < -1e-5 else "  (SURVIVED!)"
            print(f"R({k_iter}) n={n} d={d} r={r}: min_eig={mn:+.3e}{flag}", flush=True)
    print("\n=== Test 3: Route B Perron Limit R_inf ===", flush=True)
    for near in (False, True):
        for n, d, r in ((2, 3, 3), (3, 3, 3), (4, 3, 3), (4, 4, 2)):
            mn = test_R_inf(n, d, r, B=192, steps=130, near_equal=near, seed=7000+100*int(near)+10*n+d)
            flag = "  <-- REFUTED!" if mn < -1e-5 else "  (SURVIVED!)"
            print(f"R_inf near={near} n={n} d={d} r={r}: min_margin={mn:+.3e}{flag}", flush=True)
    print("\n=== Test 4: R2-scalar (c <v,Phi(T)v> - <v,Wv><v,Pv>) ===", flush=True)
    for n, d, r in ((2, 3, 3), (3, 3, 3), (4, 3, 3), (4, 4, 2)):
        mn = test_R2_scalar(n, d, r, B=256, steps=200, seed=9000+10*n+d)
        flag = "  <-- REFUTED!" if mn < -1e-5 else "  (SURVIVED!)"
        print(f"R2-scalar n={n} d={d} r={r}: min_margin={mn:+.3e}{flag}", flush=True)
    print(f"\nDone in {time.time() - t0:.1f}s", flush=True)
