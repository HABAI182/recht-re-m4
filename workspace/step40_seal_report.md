# Step 40: seal of the Recht-Re project

**Result: DONE, except that the paper has never been compiled.** There is no TeX installation on this machine (no `pdflatex`, `latexmk`, `tectonic` or WSL). The source passes structural checks only. Nothing was committed or pushed, and no Lean file was changed.

## To do before publication
1. **Commit the untracked files below.** Without `AutoMath/RechtReP0Core.lean` a clone does not build, because `AutoMath.lean` imports it and git has never tracked it.
   - `AutoMath/RechtReP0Core.lean`
   - `paper/SPLIT_PLAN.md`
   - `src/s40_module_tables.py`, `src/s40_axioms.py`, `src/s40_negative_controls.py`
   - `workspace/s40_axioms.json`, `workspace/s32_k3_all_n.json`
   - `workspace/s32_k3_cert_n3.json` to `workspace/s32_k3_cert_n77.json` (75 files, 17 MB): the only evidence for `k = 3`, `n <= 77`
2. **Compile** `paper/recht_re_unified.tex` with `latexmk -pdf` and read the log.
3. **Fill the six placeholders** in the author block: name, affiliation, email, repository URL, commit hash, archive DOI.
4. **Decide about priority for `k >= 3`.** The literature search of December 22 did not cover general `k` and was not repeated. The paper, README and article therefore make no priority claim for those results.

## What was updated
| File | Change |
|---|---|
| `paper/recht_re_unified.tex` | all formalized results, a section on general `k`, status table, module table, digest table with axioms |
| `paper/recht-re.bib` | unchanged: 28 entries, all cited; no new source was needed |
| `paper/SPLIT_PLAN.md` | new; recommends submitting the unified paper, with a two-paper plan as the alternative |
| `README.md` | results, 13 developments and 2 cores, digests, commands; English only |
| `articles/RechtRe_unified_zh.md` | same results and thresholds |
| `src/check_unified_paper.py` | extended to all four texts and to the Lean sources |

## Differences from the task text
- **Number of Lean developments.** The task says 14 and lists 15 names. The tables show what is on disk: 13 developments with a main theorem and 2 shared cores, 919 files.
- **No digests in the Chinese article.** Rule 8 of `CLAUDE.md` forbids them there. They are in the README and the paper.
- **Status labels.** Not formalized: `k = 3`, the examples for `k = 4, 5, 6`, the examples at `n = 50, 51` in dimension 50, the order `n^(-3/2)`, sharpness of Lemma K, the slope `2.43979`, and the lower-side bound for general `m`.

## Checks, on the final files
| Check | Result |
|---|---|
| `src/check_unified_paper.py` | 242 checks, exit 0, no failure |
| `src/s40_negative_controls.py` | 12 planted errors, all rejected; the unchanged text passes |
| `lake build --no-build` | all targets up to date, 8280 jobs |
| `src/s40_axioms.py` (fresh Lean run) | 13 main theorems, 13 nonvacuity theorems and `lemmaK`: only `Classical.choice`, `Quot.sound`, `propext` |
| 13 `Statement.lean` digests | computed from disk; equal to the records made at freezing |
| forbidden tokens in 919 Lean files | none |
| certificate and counterexample programs in the README | all exit 0; the full run over the 75 `k = 3` certificates is from the previous session (`s40_scratch/k3cert_p*.log`), 4 were repeated |
| clone of the last commit plus the files above | the checker passes; 10 of the README programs exit 0; the Lean build was not repeated in the clone |

The proofs of the section on general `k` were also read line by line against the Lean statements. The new checks recompute their constants; those marked [float] are plausibility checks only.

## Notes
- The strict Lean audits were not rerun, because no Lean file has changed since they passed.
- Kernel replay for `m = 8` covers 23 modules. The other generated modules were checked during the build only. The paper says so.
- `step39_report.md` and `step39_verdict.json` do not exist, because that session timed out. The one FAIL in `s39_check.json` is an uninformative import trial (see `dead_ends.md`).
- The digests are for LF line endings. On Windows, a clone with `core.autocrlf=true` changes them. A `.gitattributes` with `*.lean text eol=lf` would prevent this; it was not added.
