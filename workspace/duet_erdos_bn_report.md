### 3. Channel 8 — `erdos-and-bn-deep-scout` (`https://claude.ai/duet/chan_01HVqYZgZBAHmBgRFqFBZBqN`)
- **Status:** `COMPLETED` (no Artifact link created; printed inline).
- **Complete, Verbatim Claude Messages (after initial greeting `Today 8:32 PM · 您好，在频道中，我们可以专注于特定的主题或工作流。需要我推荐一些可以在这里完成的任务吗？`):**

#### Interim Message 1 (Article 2):
I'm partway through the literature checks (Bollobás–Nikiforov and the 2026 Erdős status lists), then I'll write the math sections and post the full report here.

#### Interim Message 2 (Article 3):
One big finding so far: the full Bollobás–Nikiforov conjecture already has a 2026 Lean-backed proof claim, so I'm now checking the Erdős candidates before writing it all up.

#### Final Report (Article 4, 13,505 chars, verbatim):
New
The Bollobás–Nikiforov target is already taken, so I suggest the Erdős n²/25 bipartite-deletion problem as the main attack. The full report is below.
Phase-0 report: unclaimed Erdős targets and Bollobás–Nikiforov (as of Dec 22, 2026)
0. Headline findings
The full Bollobás–Nikiforov conjecture has a 2026 proof claim with Lean code. It covers every ω, including ω = 3. Authors: Coutinho, Liu, Spier, Tang and S. Zhang. The repo is "shengtongz/BN" (also mirrored at ShengtongZhang-alt/BN at commit edb5259). VibeMathed lists it as "Candidate (review pending), Lean-verified", solved 2026-09-05. Giacomelli's paper cites it as a 2026 research note. Your anti-collision rule therefore excludes BN ω = 3. Section 2.1 covers what's left of it.
Many of the famous "finite-flavoured" Erdős problems were claimed in 2026: sparse halves (#128), distinct subset sums (#1, disproof claimed by GPT-6 Astra), unit distances (#90), and Hadwiger–Nelson (#508, site now shows 6 ≤ χ ≤ 7). Tihany (#628) is crowded with December 2026 activity.
The strongest target that is still unclaimed and fits your SDP/GPU setup is Erdős's n²/25 conjecture: every triangle-free graph on N vertices can be made bipartite by deleting at most N²/25 edges. In June 2026 a computer-assisted claim (arXiv:2606.28041) covered N = 5n for n ≤ 40. It was withdrawn: v1's flag-algebra certificate was invalid. The general conjecture is open, and the best general bound is still Balogh–Clemen–Lidický's N²/23.5.
PART 1: Five open Erdős problems, status-checked
I couldn't read erdosproblems.com's status pages, because the site has shown no statuses since Oct 6, 2026. I also couldn't fetch the teorth database: GitHub was rate-limited for the fetch service, not refused by GitHub. So each status below comes from the 2026 literature I could open, as listed.
1. Erdős n²/25 bipartite-deletion conjecture (triangle-free)
Statement: a(G) := m − maxcut(G) ≤ N²/25 for every triangle-free G. Equality holds for the balanced blow-up C₅[N/5].
Status: open. Balogh–Clemen–Lidický proved a(G) ≤ N²/23.5 for all N, and N²/25 for large N in the low- and high-density tails. The medium band is open. arXiv:2606.28041 (June 29, 2026) withdrew its n ≤ 40 claim. That shows others are working on this exact statement.
Fit: SDP (flag algebras via Clarabel), GPU search, and SDP-certified counterexamples.
Complete resolution: proof about 2%, counterexample about 1%.
2. Erdős–Gyárfás (minimum degree 3 implies a cycle of length 2^k)
Status: open. There's heavy 2026 activity:
SAT lower bound of 24 vertices with DRAT proofs (Garcia, 2609.04686, Sep 2026)
"Minimal counterexample is predominantly cubic" (2605.22844)
60-vertex bound for cubic bipartite graphs (2608.02675)
projective cubic graphs (2610.26403)
Cayley-graph repo (AndyRCC)
Why it's hard: f(5) ≤ 450 (Exoo, corrected by Garcia). The smallest known cubic graph avoiding cycles of lengths 4, 8, 16 and 32 has 450 vertices, and it must also avoid 64, 128 and 256. A GPU search would have to beat that structure.
Complete resolution: about 0.5%.
3. Erdős–Szekeres ES(7) = 33 (#107)
Status: open. Bogdan (arXiv:2512.24061, Dec 2025) has SAT work in progress, stalled on heavy-tailed runtimes. Hu–Shao–Shen (2611.29344) is asymptotic only. A teorth issue #703 titled "f(7)=33 — Proof Submission" exists. I couldn't read it, so treat it as a possible claim until you check.
Fit: pure SAT on 33-point order types. A 30-core CPU is likely months of work, with no GPU advantage.
Complete resolution: 3–5%, conditional on compute. Collision risk is high.
4. Erdős–Selfridge odd covering (no distinct covering system with all moduli odd)
Status: open. Dai–Li–Li–Yi (2611.15110, 2026) show any odd distinct covering has 45 | lcm and minimum modulus ≤ 9. A Zenodo note (Jan 2026) adds a divisor-sum obstruction. None of these claim a resolution.
Fit: a counterexample would be a finite object that's trivial to check in Lean. But the search space is astronomically large, and the problem is believed true.
Complete resolution: under 1%.
5. Erdős–Lovász Tihany (#628)
Status: open in general. It's very crowded:
even-hole-free graphs (2607.20376, Jul 2026)
a Lean4Human repo on the edge case (Dec 16, 2026)
lluiseriksson's (4,4), α ≤ 3 Lean repo
Longbrake–Tariq
Complete resolution: about 1%. Collision risk is very high.
Excluded as claimed in 2025–2026: sparse halves #128 (2612.17292, Lean4Human Dec 12, Jotanune repo), distinct subset sums #1, #90, #508, #728, #1196, #146/#180/#183, and the AlphaProof Nexus set (#12, #26, #125, #138, #152, #741, #846).
PART 2.1: Bollobás–Nikiforov, ω = 3 (excluded, with notes)
Giacomelli, arXiv:2603.26379 (v4, Nov 20, 2026):
It proves BN for complete multipartite graphs (λ₂ ≤ 0 via a quadratic-form identity) and characterises the equality cases. Examples: K₂,₂,₂ ∪ K₃,₃,₃ and K₃,₃,₃ ∪ 3K₁.
For K₄-free graphs it records three known facts:
Ando–Lin: χ ≥ 1 + s⁺/s⁻. This gives BN for all weakly perfect graphs, and hence for K₄-free graphs with χ ≤ 3. The reason: s⁻ ≥ s⁺/2 gives s⁺ ≤ 4m/3, and λ₁² + λ₂² ≤ s⁺ when λ₂ ≥ 0.
Lin–Ning–Wu: the triangle-free case.
Zhang: regular K₄-free graphs.
It also refutes three attack routes:
a Hoffman-type ratio step (fails on W₅ = C₅ + hub, with char poly (x²−2x−5)(x²+x−1)²)
spectral stability (two copies of K_{k,k,k} joined by one edge, ratio tending to 4/3)
Zykov symmetrisation, which isn't monotone for λ₁² + λ₂²
Lu, EJC Nov 2026 P4.27: I couldn't find this paper by that reference. Searches return Giacomelli and unrelated spectral Turán papers.
Your proposed moment route: Tr A² = 2m alone gives only λ₁² + λ₂² ≤ 2m. The Ando–Lin step is exactly the moment bound that wins at χ = 3. For χ ≥ 4 you'd need to cap s⁺ by the top two eigenvalues, and Tr A³ and Tr A⁴ don't control λ₂ separately. I don't recommend continuing, since the full claim exists.
Small sanity graph (W₅): n = 6, m = 10, λ₁² + λ₂² = (1+√6)² + ((√5−1)/2)² ≈ 11.90 + 0.38 = 12.28 ≤ 13.33. Any GPU run here would only re-check a claimed theorem.
PART 2.2: Phase-0 attack on the n²/25 conjecture
Notation: G is triangle-free with N vertices, m edges and degrees d(u). a(G) = m − maxcut(G), and t = m/N².
Lemma A (weighted-blowup equivalence)
For a triangle-free H with adjacency A and a probability vector x, define
  τ_x(H) = min over s ∈ {±1}^V of Σ_{uv∈E, s_u = s_v} x_u x_v = ¼ min_s [ xᵀAx + (s∘x)ᵀA(s∘x) ],
  τ(H) = max_x τ_x(H).
Then the conjecture is equivalent to τ(H) ≤ 1/25 for every triangle-free H.
Proof: (⇐) take H = G with x uniform. (⇒) blow-ups of triangle-free graphs are triangle-free. In a blow-up, twins are non-adjacent, so moving a twin to its class's better side never increases the deleted count. So a(H[Nx]) = N²·τ_x(H) exactly, for rational x, and continuity covers the rest. For C₅ with uniform x, τ = 1/25.
So the right finite object to search is τ(H) over small H, not a(G) over big G.
Lemma B (independent-set cuts)
For any independent set I, a(G) ≤ e(G − I) = m − Σ_{u∈I} d(u).
Taking I = N(v) and averaging over v gives a ≤ m − Σd²/N ≤ m − 4m²/N².
Combined with the random-cut bound a ≤ m/2:
a ≤ m/2 ≤ N²/25 when t ≤ 2/25.
m − 4m²/N² ≤ N²/25 ⇔ 4t² − t + 1/25 ≥ 0 ⇔ t ≤ 1/20 or t ≥ 1/5. The roots are (1 ± 3/5)/8.
The elementary open band is t ∈ (2/25, 1/5). C₅[k] sits exactly at t = 1/5. In the regular case, the worst point of min(t/2, t − 4t²) is t = 1/8, with value 1/16 > 1/25.
Lemma C (independent-set cuts cannot suffice)
Take the Wagner graph W₈ (Möbius ladder: 8 vertices, 12 edges, α = 3) and blow it up by t.
The best independent-set cut leaves 12t² − 9t² = 3t² edges, which is more than N²/25 = 64t²/25 = 2.56t².
The true value is a(W₈[t]) = 2t², since maxcut(W₈) = 10. For example, A = {0,2,5,7} leaves only edges 3–4 and 7–0 uncut. (Using Lemma A, I'm assuming the uniform weight is right for this vertex-transitive graph, and that 10 is optimal. Please verify by brute force over 2⁷ cuts.)
So any proof must use cuts that aren't stars or independent sets near t ≈ 0.19. This is a real obstruction to "local" certificates.
Lemma D (C₅-skeleton plus AM–GM)
Take any 5-cycle v₁…v₅ in G. It's induced, since a chord would make a triangle. Every other vertex x has N(x) ∩ C equal to ∅, {i}, or {i−1, i+1}. Let T_i = {v_i} ∪ {x : N(x)∩C = {i−1,i+1}}.
Each T_i is independent, because two adjacent vertices of T_i share the neighbour v_{i+1}.
There are no edges between T_i and T_{i+2}, again because of the common neighbour v_{i+1}.
So edges inside ∪T_i only join cyclically consecutive classes.
The cut T_i ∪ T_{i+2} versus the rest leaves only e(T_{i+3}, T_{i+4}) uncut.
Hence, if U := V ∖ ∪T_i is empty:
  a ≤ min_i e(T_i,T_{i+1}) ≤ min_i |T_i||T_{i+1}| ≤ (Π_i |T_i|)^{2/5} ≤ (N/5)² = N²/25.
The middle step is AM–GM over the five consecutive products. Equality forces the balanced C₅ blow-up.
Lemma D′: if N(x)∩C = {i}, then x has no neighbours in T_{i−1} ∪ T_{i+1}, because those vertices are adjacent to v_i. So a counterexample must carry substantial mass in U against every 5-cycle. That's a concrete structural constraint to feed into the SDP.
Lemma E (C₅-free case): if G has no 5-cycle, then N₂(v) is independent. Two adjacent vertices of N₂(v) give a triangle or a 5-cycle through v. So the cut ({v} ∪ N₂(v), N(v)) cuts every edge within distance 2 of v. I haven't finished the density computation, so I'm not claiming a bound from it.
Hardest concrete candidates: triangle-free strongly regular graphs
For a d-regular G, maxcut ≤ m/2 − Nλ_min/4, so a ≥ N(d − |λ_min|)/4. A counterexample is certified when d − |λ_min| > 4N/25.
Table
Graph	N, d, λ_min	a lower bound	N²/25	ratio
Higman–Sims	100, 22, −8	350	400	0.875
Clebsch	16, 5, −3	8	10.24	0.78
M22	77, 16, −6	192.5	237.2	0.81
Gewirtz	56, 10, −4	84	125.4	0.67
Hoffman–Singleton	50, 7, −3	50	100	0.50
Higman–Sims is the hardest candidate I found, at t = 0.11, in the open band. I worked out the symmetry-reduced SDP by hand. With X = I + αA + β(J−I−A), the constraints are 1+22α+77β ≥ 0, 1+2α−3β ≥ 0 and 1−8α+7β ≥ 0. The optimum is α = −4/11, β = 1/11, giving SDP = m(1−α)/2 = 750. Adding all triangle inequalities, the pentagonal (5-gonal) hypermetric inequality and C₅ odd-cycle inequalities cuts nothing at this point. I checked each triple and orbit type.
HS is a counterexample if and only if maxcut(HS) ≤ 699. I couldn't find maxcut(HS) in the literature. My guess is that it's around 720–740, so HS probably survives. It's still the decisive cheap probe.
Probes ready to run locally
P1. HS max cut (GPU, a few hours)
Run tabu search or a GPU-parallel 1-flip / Kernighan–Lin search over 10⁶ starts.
Any cut ≥ 700 kills HS. Also seed from the S(3,6,22) structure: ∞, 22 points, 77 blocks. For reference, the cut N(p) vs rest is bad, at 616 uncut.
If the best cut is ≤ 699, certify with symmetry-reduced Lasserre level 2 using HS's rank-3 group. You'd need a bound below 700; level 1 gives 750.
P2. τ(H) over all small triangle-free H (Lemma A, GPU)
Enumerate with geng -c -t h for h ≤ 12, plus all triangle-free strongly regular and Andrásfai graphs.
For each H, precompute the 2^{h−1} sign vectors. Maximise F(x) = ¼ min_s [xᵀAx + (s∘x)ᵀA(s∘x)] over the simplex, using multistart projected subgradient with an active-cut smoothing such as log-sum-exp (soft-min with temperature → 0).
Flag any H with F > 1/25 + 10⁻⁹, then re-check it in exact rationals.
Expect C₅ to be the unique maximiser. Report the runner-up ratios: they show where the conjecture is tightest.
P3. Flag-algebra SDP with cut certificates (Clarabel)
Write a(G) ≤ Σ_j λ_j c_j for any convex combination of "local random cut" certificates:
c₁: N(v)-cut for a random v
c₂: random-rotation C₅-skeleton cut, with U-vertices placed by a fixed rule in terms of their type (Lemma D′)
c₃: random cut, m/2
Each certificate is a linear combination of densities of triangle-free graphs on ≤ 7 vertices with roots. A convex combination is valid because it's at least the minimum.
Split t ∈ [2/25, 1/5] into about 10 sub-bands, add the edge-density constraint in each, and let λ depend on the band.
Run the Razborov SDP on triangle-free 8-vertex flags (410 graphs).
Target: 1/25 in every band. BCL reached 1/23.5 this way, so the new ingredient has to be c₂ with a better U-rule. Check BCL's certificate family before running so you don't repeat it.
P4. Optional extremal-structure probe
Anneal over triangle-free graphs with N = 25..60, t ∈ [0.1, 0.19].
Score a lower bound on a = m − SDP_GW (valid: a certified counterexample if > N²/25), using Clarabel per proposal and GPU batching.
Ranked recommendation
Table
Rank	Target	WIN_PROB (complete)	COLLISION_RISK	LEAN4_EFFORT
1	Erdős n²/25 (P1–P3)	~2% proof, ~1% counterexample	Medium (withdrawn June 2026 claim; BCL group)	Counterexample: medium (rational SDP dual certificate). Proof: very high (flag certificate in Mathlib)
2	ES(7) = 33	3–5%, compute-bound	High (Bogdan; unverified teorth #703)	Very high (order types plus SAT proof)
3	Erdős–Gyárfás	~0.5%	High (four or more 2026 papers)	Counterexample: low–medium
4	Odd covering	<1%	Low–medium	Counterexample: low
5	Tihany #628	~1%	Very high (Dec 2026 Lean4Human; lluiseriksson)	High
—	BN ω = 3	—	Certain (full claim with Lean, Sep 2026)	—
Things I couldn't check:
the teorth erdosproblems database and the shengtongz/BN README (GitHub fetch limit)
teorth issue #703
BCL's exact tail thresholds and certificate family
maxcut(HS)
I didn't re-check Boolean Bohnenblust–Hille d = 2 or Marcus (7,2)/(6,3) today, so compare against your open-conjecture-scout notes before switching to them.

---

Returned cleanly to `https://claude.ai/duet`.
