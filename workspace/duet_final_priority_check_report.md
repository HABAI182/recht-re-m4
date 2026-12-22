# Duet Channel 18 (`final-priority-check-m8-and-k2`) — Final Web-Verified Priority Audit
URL: `https://claude.ai/duet/chan_01X2PADLugqEjtS94ZcawY5S`
Completed: `2026-12-22T12:04Z` (Date of search: December 22, 2026)

## Summary Table
| Item | Verdict | Closest prior work | Not found elsewhere (new to our knowledge) |
|---|---|---|---|
| 1. $m = 8$ | Partial overlap | `[S1]` refutes lower bound for $n \le 13$ (`(8,13)` witness, $n_0^-(8) \ge 14$) and asks "is $n^*(8) = 14$?" as an open problem. `[S2]` gives $n_0(8) \le 27$. `[S3]` has `(8,8)` upper failure (`131/105`). | **$n_0(8) = 14$, $n_0^-(8) = 14$, $n_0^+(8) = 11$; validity for $n \ge 14$ (lower) and $n \ge 11$ (upper); upper failures at `(8, 9)` and `(8, 10)`** |
| 2. Upper-side bound | No overlap found | `[S1]`: upper failure for $m \ge 20$ and $m \le n < \frac12\csc^2(\pi/m)$. `[S3]`: diagonal upper failures for $m = 6..20$ and $n_0^+(20) \ge 22$. | **Any bound above $\frac12\csc^2(\pi/m)$; our $\frac32\csc^2(\pi/m) = 3/(1-\cos(2\pi/m))$ triples it and answers Open Problem 4 of `[S1]` in the negative** |
| 3. Second inequality, $k = 2$ | No overlap found | `[S8]` De Sa (NeurIPS 2020): failure at $(10,10)$. `[S9]` Recht–Ré: $n = k = 2$. `[S10]` Albar–Junge–Zhao (`1803.02435`): related degree-3 inequality comparing with power of mean. `[S11]` Lean4Human: posted as open Lean statement. | **$k = 2$ disproof ($n \ge 50$, Lean for $n \ge 52$); rate $\Theta(n^{-3/2})$; sharp $\kappa_n = (\sqrt{n}+1)/2$; $n = 3..37$ certificates; failures at $(7,7), (8,8), (8,9)$** |
| 4. $m = 6$ and $m = 7$ | Direct overlap on lower/two-sided thresholds | `[S1]` (Dec 8/9, 2026 working paper): claims two-sided iff $n \ge 8$ ($m=6$) and iff $n \ge 11$ ($m=7$) via 65 per-$n$ Python certs + Zhong, upper holds at `(6,7)` and `(7, n >= 9)`, lower bound $1/(1-\cos(\pi/m))$. `[S3]`: $n_0^+(6)=7$, `(7,7)` `437/360`. | **Upper failure at `(7, 8)` and exact $n_0^+(7) = 9$ (listed as open in `[S1]`); uniform-in-$n$ certificates without Zhong; Mathlib `L2Operator` Lean 4 formalizations** |

## Exact Sources
- `[S1]` Eriksson, `ARR-2026-361KBXV4HJ99VSD5`, dated Dec 8, deposited Dec 9, 2026, 04:07 UTC: `https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/` (repo `https://github.com/lluiseriksson/recht-re-degree-6-7-upper-refutation`)
- `[S2]` Eriksson, `ARR-2026-00KMYD0W1K9MWAVD`, Dec 8, 2026 (claims both bounds for $n \ge \csc^2(\pi/(2m))$, giving $n_0(8) \le 27$): `https://airr.science/papers/ARR-2026-00KMYD0W1K9MWAVD/`
- `[S3]` Eriksson, `m = 6` upper threshold, v1.0.3, Dec 9, 2026: `https://github.com/lluiseriksson/recht-re-upper-threshold-m6-bargmann-galois-fourier`
- `[S4]` Eriksson, `ARR-2026-19FR723G7D8K9VWA`, Dec 13, 2026 ($m = 4, 5$): `https://airr.science/papers/ARR-2026-19FR723G7D8K9VWA/`
- `[S5]` Eriksson, phase diagram $m \le 5$, Dec 13, 2026: `https://github.com/lluiseriksson/recht-re-amgm-phase-diagram`
- `[S6]` Zhong, `arXiv:2610.04874`, v1 Oct 4, v2 Nov 17, 2026; *Frontiers in Applied Mathematics* 2 (2026), 25–48, `doi:10.3934/fam.2026008`
- `[S7]` Lean formalization of Zhong's paper, Nov 17, 2026: `https://github.com/lowrank/noncommutative-amgm-lean`
- `[S8]` De Sa, NeurIPS 2020
- `[S9]` Recht and Ré, `arXiv:1202.4184`, Feb 2012
- `[S10]` Albar, Junge and Zhao, `arXiv:1803.02435`, Mar 6, 2018
- `[S11]` Lean4Human, Dec 11, 2026: `https://github.com/lean4human/L4H-20261211-202305-0BBF-RechtReQuadraticMatrixProductMean`
