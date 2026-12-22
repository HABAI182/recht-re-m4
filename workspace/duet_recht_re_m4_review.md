# Claude Duet Independent Referee Review of `recht_re_m4.tex` (`duet-smoke-01`)

- **Dispatched**: `2026-12-22T03:01:56Z`
- **Collected**: `2026-12-22T03:13:06Z`
- **Duet Cost Delta**: `+$0.86 USD` (`$0.42 -> $1.28 / $75 daily`, `$1.28 / $500 weekly`)
- **Pro Weekly Delta**: `0%` (`31% -> 31%`; independent promo quota verified)
- **Full Artifact URL (open in standard browser / desktop app)**: `https://claude.ai/artifact/MZUrwPrpvyGSpqkHfScY91?opener=chan_01VDEEzKEqaZpkiJVcsfzFBv`

## Verbatim Inline Review Response

> My verdict is READY_WITH_MINOR_POLISH, as long as you attach the verification files. I didn't find a mathematical error.
>
> The full report is in [Referee report: Recht–Ré NC-AM-GM for products of four matrices](https://claude.ai/artifact/MZUrwPrpvyGSpqkHfScY91?opener=chan_01VDEEzKEqaZpkiJVcsfzFBv). Everything was done here in Claude Duet, with no Claude Code session or terminal.
>
> - **What I checked by hand:** the reduction to the slice, the P = 0 case and the n = 4 empty sums are all correct. The abcd condition comes out as −1 for (U) and +1 for (L) at n = 4, as it should. The exceptional pivot identity is exact.
> - **Main gap:** Theorem 4.4 and the pivot lists rest on a computation that nobody can rerun. Attach the script and a public Lean repository with pinned versions.
> - **Literature:** Zhong's abstract states only n ≥ 2⌈m/2⌉². Cite the theorem in that paper that has the sin² condition, because your claim that n = 6 was open depends on it. Your description of Zhao is accurate.
> - **Notation:** s means both a certificate matrix and n − 4, and w means both a word and a letter. Rename one of each.
>
> I didn't rerun all 60 identities, and I read only the abstracts of Zhong and Zhao.

## Actionable Polish Items for `recht_re_m4.tex` (and joint $m=4,5$ revision)
1. Disambiguate notation: rename the certificate matrix `s` (distinct from `s = n - 4`) and word variable `w` (distinct from letter index `w`).
2. Cite the exact theorem number in Zhong (`arXiv:2610.04874`) that gives the $\sin^2(\pi/(2m))$ bound covering $n = 7$ for $m = 4$.
3. Include explicit pointers to the pinned verification script and Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) repository.
