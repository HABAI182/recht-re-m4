module

public import AutoMath.RechtRe7.Bounds

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Sums over distinct indices by recursion on subsets

The words of length `k` whose letters are pairwise distinct and lie in a set `S` are summed, after
application to a fixed vector, by splitting off the first letter. A table that stores one vector for
each set and satisfies this recursion therefore determines the sum over all septuples of distinct
indices, without an enumeration of the septuples.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace AutoMath.RechtRe7

open RechtReL7Core (Mat)

section Recursion

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- The sum of all words of length `k` with pairwise distinct letters in `S`, applied to `v`. -/
def wordSum (G : Fin n → Matrix (Fin m) (Fin m) R) (v : Fin m → R) (k : ℕ) (S : Finset (Fin n)) :
    Fin m → R :=
  ∑ t : Fin k → Fin n, if Function.Injective t ∧ ∀ i, t i ∈ S then
    (List.ofFn fun i => G (t i)).prod.mulVec v else 0

variable (G : Fin n → Matrix (Fin m) (Fin m) R) (v : Fin m → R)

theorem wordSum_zero (S : Finset (Fin n)) : wordSum G v 0 S = v := by
  simp [wordSum, Function.injective_of_subsingleton]

theorem wordSum_succ (k : ℕ) (S : Finset (Fin n)) :
    wordSum G v (k + 1) S = ∑ j ∈ S, (G j).mulVec (wordSum G v k (S.erase j)) := by
  rw [wordSum, ← (Fin.consEquiv fun _ : Fin (k + 1) => Fin n).sum_comp, Fintype.sum_prod_type,
    ← sum_filter_add_sum_filter_not univ (· ∈ S), filter_mem_eq_inter, univ_inter]
  have h0 : ∑ j with j ∉ S, ∑ t : Fin k → Fin n,
      (if Function.Injective (Fin.consEquiv (fun _ : Fin (k + 1) => Fin n) (j, t)) ∧
          ∀ i, Fin.consEquiv (fun _ : Fin (k + 1) => Fin n) (j, t) i ∈ S then
        (List.ofFn fun i => G (Fin.consEquiv (fun _ : Fin (k + 1) => Fin n) (j, t) i)).prod.mulVec v
        else 0) = 0 := by
    refine sum_eq_zero fun j hj => sum_eq_zero fun t _ => ite_eq_right fun h => ?_
    exact (mem_filter.mp hj).2 (h.2 0)
  rw [h0, add_zero]
  refine sum_congr rfl fun j hj => ?_
  rw [wordSum, Matrix.mulVec_sum]
  refine sum_congr rfl fun t _ => ?_
  have e : (Function.Injective (Fin.consEquiv (fun _ : Fin (k + 1) => Fin n) (j, t)) ∧
      ∀ i, Fin.consEquiv (fun _ : Fin (k + 1) => Fin n) (j, t) i ∈ S) ↔
        Function.Injective t ∧ ∀ i, t i ∈ S.erase j := by
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_injective_iff, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, hj, true_and, mem_erase, Set.mem_range, not_exists]
    exact ⟨fun h => ⟨h.1.2, fun i => ⟨h.1.1 i, h.2 i⟩⟩, fun h => ⟨⟨fun i => (h.2 i).1, h.1⟩,
      fun i => (h.2 i).2⟩⟩
  simp only [e]
  split_ifs
  · rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec]
    rfl
  · rw [Matrix.mulVec_zero]

/-- A table with one vector for each list of indices, compatible with the recursion, gives the
sums. The lists of length `r` belong to the empty word. -/
theorem wordSum_eq_of_table (val : List (Fin n) → Fin m → R) (r : ℕ)
    (h0 : ∀ l ∈ (List.finRange n).sublists, l.length = r → val l = v)
    (h1 : ∀ l ∈ (List.finRange n).sublists, r < l.length → ∀ a,
      val l a = (l.map fun j => (G j).mulVec (val (l.erase j)) a).sum) :
    ∀ (k : ℕ), ∀ l ∈ (List.finRange n).sublists, l.length = r + k →
      wordSum G v k l.toFinset = val l
  | 0, l, hl, hk => by rw [wordSum_zero, h0 l hl hk]
  | k + 1, l, hl, hk => by
    have hs := List.mem_sublists.mp hl
    have hd : l.Nodup := (List.nodup_finRange n).sublist hs
    funext a
    rw [wordSum_succ, h1 l hl (by omega) a, Finset.sum_apply, List.sum_toFinset _ hd]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have he : l.toFinset.erase j = (l.erase j).toFinset := by
      ext x
      simp [hd.mem_erase_iff]
    rw [he, wordSum_eq_of_table val r h0 h1 k (l.erase j)
      (List.mem_sublists.mpr (List.erase_sublist.trans hs))
      (by rw [List.length_erase_of_mem hj]; omega)]

end Recursion

/-- A diagonal entry of the average over distinct septuples, computed in a subring. -/
theorem avgDistinct7_apply {R : Type*} [CommRing R] (φ : R →+* ℂ) {n m : ℕ} (c : ℝ)
    (G : Fin n → Matrix (Fin m) (Fin m) R) (a : Fin m) :
    avgDistinct7 n m (fun j => c⁻¹ • φ.mapMatrix (G j)) a a =
      (((n.descFactorial 7 : ℝ)⁻¹ * c⁻¹ ^ 7 : ℝ) : ℂ) *
        φ (wordSum G (Pi.single a 1) 7 univ a) := by
  have e : ∀ t : Fin 7 → Fin n, (List.ofFn fun i => c⁻¹ • φ.mapMatrix (G (t i))).prod =
      c⁻¹ ^ 7 • φ.mapMatrix (List.ofFn fun i => G (t i)).prod := by
    intro t
    rw [RechtReL7Core.prod_ofFn_smul, map_list_prod, List.map_ofFn]
    rfl
  simp only [avgDistinct7, e, ← smul_sum, Matrix.smul_apply, Complex.real_smul, ← map_sum]
  rw [Complex.ofReal_mul, mul_assoc]
  congr 2
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, wordSum]
  congr 1
  simp only [mem_univ, implies_true, and_true]
  rw [← sum_filter, Matrix.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun t _ => by simp

/-- The upper bound fails as soon as the average is `1` and a diagonal entry of the average over
distinct septuples exceeds `1`. -/
theorem not_upper_of_entry {n m d : ℕ} (h : m ≤ d) {A : Fin n → Mat m} (hA : ∀ i, (A i).PosSemidef)
    (h1 : avgAll n m A = 1) (a : Fin m) {w : ℝ} (hw : avgDistinct7 n m A a a = w) (hw1 : 1 < w) :
    ¬ RechtRe7UpperHolds n d := by
  intro H
  have : Nonempty (Fin m) := ⟨a⟩
  have h2 := (upper_mono a.pos h H A hA).diag_nonneg (i := a)
  rw [h1, CStarRing.norm_one, one_pow, one_smul, Matrix.sub_apply, Matrix.one_apply_eq, hw,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.zero_le_real] at h2
  linarith

end AutoMath.RechtRe7
