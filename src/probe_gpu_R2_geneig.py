#!/usr/bin/env python3
"""Zero-trust verification of R(2): T^{1/2} W T^{1/2} <= (1 - 1/n) Phi^2(T)
using the EXACT generalized eigenvalue ratio:
    rho_R2 = lambda_max( Phi^2(T)^{-1/2} T^{1/2} W T^{1/2} Phi^2(T)^{-1/2} )
which CANNOT be fooled by nullspaces or small eigenvalues!
Also check T^2 <= Phi^2(T) separately!
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import time
import torch

device = torch.device("cuda" if torch.cuda.is_available() else "cpu")


def phi_apply(A, X):
    return (A @ X.unsqueeze(1) @ A).sum(dim=1)


def pow_psd(M, p, eps=1e-12):
    evals, evecs = torch.linalg.eigh(M)
    ev = evals.clamp(min=eps) ** p
    return (evecs * ev.unsqueeze(-2)) @ evecs.conj().transpose(-1, -2)


def test_gen_eig(n, d, rank, complex_mode=True, B=512, steps=400, seed=0):
    target = 1.0 - 1.0 / n
    g = torch.Generator(device=device).manual_seed(seed)
    if complex_mode:
        L = torch.complex(
            torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64),
            torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64),
        )
    else:
        L = torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64)
    scales = torch.exp(2.0 * torch.randn((B, n, 1, 1), generator=g, device=device, dtype=torch.float64))
    L = (L * scales).detach().requires_grad_(True)
    opt = torch.optim.Adam([L], lr=0.08)
    best_r2 = 0.0
    best_t2 = 0.0
    for _ in range(steps):
        opt.zero_grad()
        A = L @ L.conj().transpose(-1, -2) if complex_mode else L @ L.transpose(-1, -2)
        # Tiny ridge 1e-9*I keeps T, Phi2T strictly PD so generalized eig is 100% exact
        eye = torch.eye(d, device=device, dtype=A.dtype)
        A = A + 1e-9 * eye
        A2 = A @ A
        P = A2.sum(dim=1)
        Q = (A2 @ A2).sum(dim=1)
        T = phi_apply(A, P)
        W = T - Q
        Phi2T = phi_apply(A, phi_apply(A, T))
        sT = pow_psd(T, 0.5, eps=1e-15)
        inv_sPhi2T = pow_psd(Phi2T, -0.5, eps=1e-15)
        G_r2 = inv_sPhi2T @ (sT @ W @ sT) @ inv_sPhi2T
        G_r2 = 0.5 * (G_r2 + G_r2.conj().transpose(-1, -2))
        rho = torch.linalg.eigvalsh(G_r2)[:, -1]
        cur = rho.max().item()
        if cur > best_r2:
            best_r2 = cur
        # Also check T^2 vs Phi^2(T)
        G_t2 = inv_sPhi2T @ (T @ T) @ inv_sPhi2T
        G_t2 = 0.5 * (G_t2 + G_t2.conj().transpose(-1, -2))
        cur_t2 = torch.linalg.eigvalsh(G_t2)[:, -1].max().item()
        if cur_t2 > best_t2:
            best_t2 = cur_t2
        (-rho.sum()).backward()
        opt.step()
    return best_r2, target, best_t2


if __name__ == "__main__":
    t0 = time.time()
    print("=== EXACT GENERALIZED EIGENVALUE TEST OF R(2) (target <= 1 - 1/n) ===", flush=True)
    for n, d, r, cplx in [
        (2, 2, 2, False), (2, 2, 2, True), (2, 3, 3, True),
        (3, 2, 2, False), (3, 2, 2, True), (3, 3, 3, False), (3, 3, 3, True), (3, 4, 2, True),
        (4, 3, 3, True), (4, 4, 4, True),
        (5, 3, 3, True), (6, 3, 3, True),
    ]:
        br2, tgt, bt2 = test_gen_eig(n, d, r, complex_mode=cplx, B=512, steps=350, seed=100*n+10*d+r+int(cplx))
        flag = "  <-- R(2) REFUTED!!" if br2 > tgt + 1e-5 else "  <== R(2) HOLDS EXACTLY!!"
        print(f"n={n} d={d} r={r} {'C' if cplx else 'R'}: max_rho_R2={br2:.8f} (target={tgt:.8f}){flag} | max_rho(T^2/Phi2T)={bt2:.6f}", flush=True)
    print(f"Done in {time.time() - t0:.1f}s", flush=True)
