#!/usr/bin/env python3
"""RTX 5060 GPU search for Recht-Re first inequality at m = 6, n = 6, 7, 8, 9, 10!
Uses exact dynamic programming over bitmasks to compute S_6 = sum_{distinct i1..i6} A_{i1}...A_{i6}
in O(n * 2^n) matrix multiplies (for n <= 10, 2^10 = 1024 -> milliseconds on RTX 5060!).
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import math
import time
import torch

device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
print(f"Using device: {device}", flush=True)


def compute_Sm_bitmask(A, m):
    # A: (B, n, d, d) complex/real PSD
    # Exact DP over subsets of size 1..m: dp[mask] = sum of products of all perms of mask
    B, n, d, _ = A.shape
    # Group masks by popcount
    dp = {0: torch.eye(d, device=A.device, dtype=A.dtype).expand(B, d, d)}
    for sz in range(1, m + 1):
        new_dp = {}
        # Generate all subsets of size sz
        # For each mask of size sz-1, extend by any i not in mask
        for prev_mask, val in dp.items():
            for i in range(n):
                if not (prev_mask & (1 << i)):
                    nxt = prev_mask | (1 << i)
                    prod = val @ A[:, i]
                    if nxt in new_dp:
                        new_dp[nxt] = new_dp[nxt] + prod
                    else:
                        new_dp[nxt] = prod
        dp = new_dp
    S_m = sum(dp.values())
    return S_m


def optimize_m6(n, d, rank, complex_mode=True, B=64, steps=220, seed=0):
    c_n = math.perm(n, 6) / (n ** 6)
    g = torch.Generator(device=device).manual_seed(seed)
    if complex_mode:
        L = torch.complex(
            torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64),
            torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64),
        )
    else:
        L = torch.randn((B, n, d, rank), generator=g, device=device, dtype=torch.float64)
    L = L.detach().requires_grad_(True)
    opt = torch.optim.Adam([L], lr=0.08)
    best_minus = 0.0
    best_plus = 0.0
    for _ in range(steps):
        opt.zero_grad()
        A = L @ L.conj().transpose(-1, -2) if complex_mode else L @ L.transpose(-1, -2)
        P1 = A.sum(dim=1)
        normP = torch.linalg.eigvalsh(P1)[:, -1].clamp(min=1e-12)
        An = A / normP.view(B, 1, 1, 1)
        S6 = compute_Sm_bitmask(An, 6)
        S6 = 0.5 * (S6 + S6.conj().transpose(-1, -2))
        eigs = torch.linalg.eigvalsh(S6)
        r_minus = (-eigs[:, 0]) / c_n
        r_plus = eigs[:, -1] / c_n
        cur_m = r_minus.max().item()
        cur_p = r_plus.max().item()
        if cur_m > best_minus:
            best_minus = cur_m
        if cur_p > best_plus:
            best_plus = cur_p
        (-r_minus.sum()).backward()
        opt.step()
    return best_minus, best_plus, c_n


if __name__ == "__main__":
    t0 = time.time()
    print("=== RTX 5060 EXACT BITMASK-DP SEARCH FOR RECHT-RE m=6 ===", flush=True)
    for n in (6, 7, 8, 9):
        for d, rank, cplx in [(3, 2, True), (4, 2, True), (5, 3, True), (6, 3, False)]:
            B = 64 if n <= 7 else (32 if n == 8 else 16)
            steps = 200 if n <= 8 else 140
            bm, bp, cn = optimize_m6(n, d, rank, complex_mode=cplx, B=B, steps=steps, seed=100*n+10*d+rank+int(cplx))
            flag = "  <-- VIOLATION!!" if bm > 1.0 + 1e-5 else ""
            print(f"m=6 n={n} d={d} r={rank} {'C' if cplx else 'R'}: max_R-={bm:.6f}, max_R+={bp:.6f} (c_n={cn:.5f}){flag}", flush=True)
    print(f"Done in {time.time() - t0:.1f}s", flush=True)
