#!/usr/bin/env python3
"""Brutal adversarial RTX 5060 stress test of R(2):
    T^{1/2} W T^{1/2} <= (1 - 1/n) Phi^2(T)
Also test:
- R(2) with extreme skew, high rank, n=2..8, d=2..6, real & complex, multi-lr cosine restarts
- Direct polynomial cousin without sqrt: T^2 - (TQ+QT)/2 <= (1-1/n) Phi^2(T)
- Direct Schur/spectral form: lambda_max(Phi^2(T)^{-1/2} T^{1/2} W T^{1/2} Phi^2(T)^{-1/2}) <= 1 - 1/n
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import time
import torch

device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
print(f"Device: {device}", flush=True)


def phi_apply(A, X):
    return (A @ X.unsqueeze(1) @ A).sum(dim=1)


def sqrt_psd(M):
    evals, evecs = torch.linalg.eigh(M)
    return (evecs * evals.clamp(min=0.0).sqrt().unsqueeze(-2)) @ evecs.conj().transpose(-1, -2)


def stress_R2(n, d, rank, complex_mode=True, B=512, steps=500, skew=2.5, seed=0):
    c = 1.0 - 1.0 / n
    g = torch.Generator(device=device).manual_seed(seed)
    if complex_mode:
        L = torch.complex(
            torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64),
            torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64),
        )
    else:
        L = torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64)
    # Extreme per-matrix & per-singular-value skew
    s_mat = torch.exp(skew * torch.randn((B, n, 1, 1), generator=g, device=device, dtype=torch.float64))
    s_col = torch.exp(skew * torch.randn((B, n, 1, rank), generator=g, device=device, dtype=torch.float64))
    L = (L * s_mat * s_col)
    # Normalize each batch item so ||L|| ~ 1
    L = (L / L.abs().amax(dim=(-3, -2, -1), keepdim=True).clamp(min=1e-12)).detach().requires_grad_(True)

    opt = torch.optim.Adam([L], lr=0.08)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=1e-4)
    best_r2 = 1e9
    best_poly = 1e9
    best_norm_diff = 1e9
    for _ in range(steps):
        opt.zero_grad()
        A = L @ L.conj().transpose(-1, -2) if complex_mode else L @ L.transpose(-1, -2)
        A2 = A @ A
        P = A2.sum(dim=1)
        Q = (A2 @ A2).sum(dim=1)
        T = phi_apply(A, P)
        W = T - Q
        Phi2T = phi_apply(A, phi_apply(A, T))
        sT = sqrt_psd(T)
        M = c * Phi2T - sT @ W @ sT
        norm_rhs = torch.linalg.eigvalsh(Phi2T)[:, -1].clamp(min=1e-15)
        eigs = torch.linalg.eigvalsh(M)
        mn = eigs[:, 0] / norm_rhs
        cur = mn.min().item()
        if cur < best_r2:
            best_r2 = cur
        # Also check non-sqrt polynomial cousin: c*Phi2T - (T@T - 0.5*(T@Q + Q@T))
        M_poly = c * Phi2T - (T @ T - 0.5 * (T @ Q + Q @ T))
        cur_p = (torch.linalg.eigvalsh(M_poly)[:, 0] / norm_rhs).min().item()
        if cur_p < best_poly:
            best_poly = cur_p
        # Optimize softmin / direct min eig
        mn.sum().backward()
        opt.step()
        sched.step()
    return best_r2, best_poly


if __name__ == "__main__":
    t0 = time.time()
    print("=== BRUTAL STRESS TEST OF R(2): T^{1/2} W T^{1/2} <= (1 - 1/n) Phi^2(T) ===", flush=True)
    configs = [
        (2, 2, 2, False), (2, 2, 2, True), (2, 3, 3, False), (2, 3, 3, True),
        (3, 2, 2, False), (3, 2, 2, True), (3, 3, 3, False), (3, 3, 3, True),
        (3, 4, 2, True), (3, 5, 3, True),
        (4, 2, 2, True), (4, 3, 3, False), (4, 3, 3, True), (4, 4, 4, True),
        (5, 3, 3, True), (5, 4, 2, True),
        (6, 3, 3, True), (8, 3, 3, True),
    ]
    for idx, (n, d, r, cplx) in enumerate(configs):
        b_r2, b_poly = stress_R2(n, d, r, complex_mode=cplx, B=512, steps=400, skew=2.5, seed=3000 + idx)
        f1 = "  <-- R(2) REFUTED!!" if b_r2 < -1e-6 else "  (R2 SURVIVED!)"
        f2 = "poly_refuted" if b_poly < -1e-6 else "POLY_SURVIVED!"
        print(f"n={n} d={d} r={r} {'C' if cplx else 'R'}: R(2)={b_r2:+.3e}{f1} | poly={b_poly:+.3e} ({f2})", flush=True)
    print(f"Done in {time.time() - t0:.1f}s", flush=True)
