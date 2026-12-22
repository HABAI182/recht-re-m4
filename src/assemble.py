"""Assemble the Lean modules (Blocks, Upper/LowerWords, AlgebraicIdentity, Positivity) from checked pieces."""
import sys; sys.path.insert(0, 'src')
from gen_pos import block, B
S = 'workspace/scratch/'; D = 'AutoMath/RechtRe4/'
rd = lambda f: open(S + f, encoding='utf-8').read()
def wr(f, imports, title, doc, body, opens='open Finset\n'):
    h = 'module\n\n' + '\n'.join('public import ' + i for i in imports) + '\n\n-- Only the check for a copyright header is disabled.\nset_option linter.style.header false\n\n'
    h += f'/-!\n# {title}\n\n{doc}\n-/\n\n@[expose] public section\n\n{opens}\nnamespace AutoMath.RechtRe4\n\n'
    t = h + body.strip() + '\n\nend AutoMath.RechtRe4\n'
    open(D + f, 'w', encoding='utf-8', newline='\n').write(t)
FS = 'match_scalars\n  all_goals field_simp\n  all_goals ring'
F = rd('F.lean'); W = rd('W.lean')
f = F.split('namespace AutoMath.RechtRe4\n', 1)[1].rsplit('end AutoMath', 1)[0]
f = f.replace('match_scalars <;> (field_simp; ring)', FS.replace('\n', '\n  ')).replace('match_scalars <;> field_simp <;> ring', FS.replace('\n', '\n  '))
k = f.rindex('all_goals ring'); f = f[:k] + 'ring' + f[k + 14:]
for a, b in (('/-- words of length 5 and 4 of slack type -/', '/-- The part of `blockM` of highest length, with middle factor `M`. -/'),
             ('/-- words of length 4 -/', '/-- The part of `blockA` of length four. -/'), ('/-- words of length 3 -/', '/-- The part of `blockA` of length three. -/'),
             ('/-- words of length 5 -/', '/-- The part of `blockA` of length five. -/')): assert a in f; f = f.replace(a, b)
wr('Blocks.lean', ['Mathlib.Tactic.Linarith', 'AutoMath.RechtRe4.Certificate', 'AutoMath.RechtRe4.SumIdentities'], 'The blocks of the certificate',
   'Each variable contributes a positive block. The blocks are split here by word length.', f)
# conversion lemmas go to SumIdentities (once)
i = W.index('omit [Algebra ℝ R] in\ntheorem mid_sum '); j = W.index('theorem l4U'); conv = W[i:j].strip()
p = D + 'SumIdentities.lean'; t = open(p, encoding='utf-8').read()
if 'theorem mid_sum ' not in t:
    t = t.replace('\nend AutoMath.RechtRe4', '\n' + conv + '\n\nend AutoMath.RechtRe4'); 
    while '\n\n\n' in t: t = t.replace('\n\n\n', '\n\n')
    open(p, 'w', encoding='utf-8', newline='\n').write(t)
low = W[j:].rsplit('end AutoMath', 1)[0].replace('all_goals simp only [certU]; field_simp; ring', 'all_goals simp only [certU]\n  all_goals field_simp\n  all_goals ring')
l5 = '''set_option maxHeartbeats 4000000 in
-- 52 noncommutative words are compared, each with a rational function of `N` as coefficient.
theorem l5U (A : Fin n → R) (P Q a : R) (N : ℝ) (hN : 4 ≤ N) :
    N⁻¹ • phi5 (certU N) N A a (P - a) ((P - a) * (P - a) - (Q - a * a)) =
      psi (certU N) N A P Q a := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N - 1 ≠ 0 := by linarith
  have h2 : N - 2 ≠ 0 := by linarith
  have h3 : N - 3 ≠ 0 := by linarith
  simp only [phi5, sigma, psi, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub,
    mul_assoc, sum_add_distrib, sum_sub_distrib, ← smul_sum]
  match_scalars
  all_goals simp only [certU]
  all_goals field_simp
  all_goals ring
'''
up = 'variable {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ}\n\n' + low + l5
lo = up.replace('certU', 'certL').replace('-∑ f', '∑ f')
for k in '2345': lo = lo.replace(f'l{k}U', f'l{k}L')
for nm, b, d in (('UpperWords', up, 'upper'), ('LowerWords', lo, 'lower')):
    wr(nm + '.lean', ['AutoMath.RechtRe4.Blocks'], f'Word identities for the {d} bound', 'The coefficients of all words of length two to five agree, for symbolic `N`.', b)
# Positivity
E = rd('E.lean'); e0 = E[E.index('variable {m d r'):E.index('theorem norm_le_of_posSemidef')]
pos = e0 + '''/-- `G` is a nonnegative combination of rank-one real symmetric matrices. -/
def IsGram (G : Fin m → Fin m → ℝ) : Prop :=
  ∃ (r : ℕ) (w : Fin r → ℝ) (N : Fin r → Fin m → ℝ), (∀ k, 0 ≤ w k) ∧
    ∀ i j, G i j = ∑ k, w k * N k i * N k j

/-- The positivity conditions on a certificate. -/
structure Cert.Nonneg (c : Cert) : Prop where
  G : IsGram c.G
  H : IsGram c.H
  T : IsGram c.T
  S : IsGram c.S
  r0 : 0 ≤ c.r0
  r1 : 0 ≤ c.r1

'''
NUM = {2: 'two', 4: 'four', 5: 'five'}
for sg in 'UL':
    from gen_ldl import data
    for b in B: pos += block(sg, *b) + '\n\n'
    pos += f'theorem cert{sg}_nonneg {{s : ℝ}} (hs : 0 ≤ s) : (cert{sg} (s + 4)).Nonneg where\n'
    for key, l, m in B:
        rk = len(data(f'{sg}:{key}')[1]); nm = l + sg
        pos += f'  {dict(g="G", h="H", t="T", s="S")[l]} := by\n    refine ⟨{rk}, w{nm} s, N{nm} s, w{nm}_nonneg hs, fun i j => ?_⟩\n    rw [Fin.sum_univ_{NUM[rk]}]\n    fin_cases i <;> fin_cases j <;> simp only [{"Fin.reduceFinMk, " if m > 2 else ""}Fin.zero_eta, Fin.mk_one]\n'
        for i in range(m):
            for j in range(m): pos += f'    · exact {nm}_{i}{j} hs\n' if i <= j else f'    · exact ({nm}_{j}{i} hs).trans (by ring)\n'
    for r in ('r0', 'r1'):
        if sg == 'U': pos += f'  {r} := by\n    have h : 0 ≤ s + 4 - 3 := by linarith\n    simp only [certU]\n    positivity\n'
        else: pos += f'  {r} := by\n    have h : 0 ≤ s + 4 - 3 := by linarith\n    have h\' : 0 ≤ 2 * (s + 4) ^ 2 - 14 * (s + 4) + 25 := by nlinarith [sq_nonneg (2 * s + 1)]\n    simp only [certL]\n    positivity\n'
    pos += '\n'
wr('Positivity.lean', ['Mathlib.Analysis.Matrix.PosDef', 'AutoMath.RechtRe4.Certificate'], 'Positivity of the Gram matrices',
   'With `n = s + 4`, each Gram matrix is an explicit sum of rank-one matrices whose weights are\nrational functions of `s` that are nonnegative for `0 ≤ s`.', pos,
   'open Finset\nopen scoped ComplexOrder\n')
