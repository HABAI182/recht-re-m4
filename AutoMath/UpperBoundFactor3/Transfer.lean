module

public import AutoMath.UpperBoundFactor3.Statement
public import Mathlib.Analysis.InnerProductSpace.Positive

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# From an invariant subspace to a counterexample in small dimension

Let real positive semidefinite matrices `A i` with average `1` leave a subspace `K` invariant, and
let `v ∈ K`. If `v` has the same expectation `c > 1` in all products of `m` of the `A i` with
distinct indices, then the upper bound fails in every dimension `d ≥ dim K`.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator
open Matrix

namespace AutoMath.UpperBoundFactor3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A matrix `U` whose rows are an orthonormal basis of `K`, padded by zero rows. -/
theorem exists_compression (K : Submodule ℝ (ι → ℝ)) {d : ℕ} (hd : Module.finrank ℝ K ≤ d) :
    ∃ U : Matrix (Fin d) ι ℝ, (∀ x ∈ K, Uᵀ *ᵥ (U *ᵥ x) = x) ∧
      (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
  let f := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let K' : Submodule ℝ (EuclideanSpace ℝ ι) := K.map f.toLinearMap
  have hK' : Module.finrank ℝ K' ≤ d := (LinearEquiv.finrank_map_eq f K).trans_le hd
  let b := stdOrthonormalBasis ℝ K'
  let B : Matrix (Fin (Module.finrank ℝ K')) ι ℝ := Matrix.of fun k a => (b k).1 a
  let V : Matrix (Fin d) (Fin (Module.finrank ℝ K')) ℝ :=
    (1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (Fin.castLE hK')
  have hV : Vᵀ * V = 1 := by
    have : Vᵀ * V = ((1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * 1).submatrix (Fin.castLE hK')
        (Fin.castLE hK') := rfl
    rw [this, transpose_one, one_mul, submatrix_one _ (Fin.castLE_injective hK')]
  have hin : ∀ (k) (y : K'), inner ℝ (b k) y = ∑ a, B k a * y.1 a := by
    intro k y
    rw [Submodule.coe_inner, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hB : B * Bᵀ = 1 := by
    ext k l
    rw [Matrix.one_apply, ← orthonormal_iff_ite.1 b.orthonormal k l, hin]
    rfl
  have hBK : ∀ x ∈ K, Bᵀ *ᵥ (B *ᵥ x) = x := by
    intro x hx
    ext a
    have h := congrArg (fun y : K' => y.1 a) (b.sum_repr ⟨f x, Submodule.mem_map_of_mem hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, b.repr_apply_apply, hin] at h
    refine Eq.trans ?_ h
    change ∑ k, B k a * ∑ c, B k c * x c = _
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨V * B, fun x hx => ?_, ?_⟩
  · rw [transpose_mul, mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul,
      ← mulVec_mulVec, hBK x hx]
  · have h : V * B * (V * B)ᵀ = V * Vᵀ := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB, Matrix.one_mul]
    rw [h, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]

/-- Products of the compressed matrices on `K`. -/
theorem prod_compression {d : ℕ} {K : Submodule ℝ (ι → ℝ)}
    {U : Matrix (Fin d) ι ℝ} (hU : ∀ x ∈ K, Uᵀ *ᵥ (U *ᵥ x) = x) {x : ι → ℝ} (hx : x ∈ K) :
    ∀ L : List (Matrix ι ι ℝ), (∀ M ∈ L, ∀ y ∈ K, M *ᵥ y ∈ K) →
      L.prod *ᵥ x ∈ K ∧ (L.map fun M => U * M * Uᵀ).prod *ᵥ (U *ᵥ x) = U *ᵥ (L.prod *ᵥ x)
  | [], _ => by simpa using hx
  | M :: L, h => by
    obtain ⟨h1, h2⟩ := prod_compression hU hx L fun M' hM' => h M' (List.mem_cons_of_mem _ hM')
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← mulVec_mulVec, ← mulVec_mulVec, h2]
    exact ⟨h M List.mem_cons_self _ h1, by
      rw [← mulVec_mulVec, hU _ h1, ← mulVec_mulVec]⟩

/-- Real matrices as complex matrices. -/
noncomputable abbrev toC (d : ℕ) : Matrix (Fin d) (Fin d) ℝ →+* Matrix (Fin d) (Fin d) ℂ :=
  Complex.ofRealHom.mapMatrix

theorem toC_smul {d : ℕ} (r : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    toC d (r • M) = r • toC d M := by
  ext a b
  simp

/-- The quadratic form of a real matrix at a real vector. -/
theorem toC_quad {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    star (fun a => (u a : ℂ)) ⬝ᵥ (toC d M *ᵥ fun a => (u a : ℂ)) = ((u ⬝ᵥ (M *ᵥ u) : ℝ) : ℂ) := by
  simp [dotProduct, mulVec]

theorem toC_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    (toC d M).PosSemidef := by
  obtain ⟨k, w, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.1 hM
  rw [map_sum]
  refine posSemidef_sum _ fun i _ => ?_
  have : toC d (vecMulVec (w i) (star (w i))) =
      vecMulVec (fun a => (w i a : ℂ)) (star fun a => (w i a : ℂ)) := by
    ext a b
    simp [vecMulVec_apply]
  rw [this]
  exact posSemidef_vecMulVec_self_star _

/-- The operator norm bounds the quadratic form. -/
theorem norm_quad_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    ‖star x ⬝ᵥ (M *ᵥ x)‖ ≤ ‖M‖ * ‖star x ⬝ᵥ x‖ := by
  have e1 : ∀ y : Fin d → ℂ,
      star x ⬝ᵥ y = inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d)) (WithLp.toLp 2 y) := by
    intro y
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have e2 : ‖star x ⬝ᵥ x‖ = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))‖ ^ 2 := by
    rw [e1, inner_self_eq_norm_sq_to_K]
    simp
  rw [e2, e1]
  refine (norm_inner_le_norm _ _).trans ?_
  have h := l2_opNorm_mulVec M (WithLp.toLp 2 x)
  have h0 := norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))
  calc _ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))‖ *
        (‖M‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))‖) :=
        mul_le_mul_of_nonneg_left h h0
    _ = _ := by ring

/-- The transfer principle described at the top of this file. -/
theorem not_holds_of_expectation {m n d : ℕ} (hn : 0 < n) (hmn : m ≤ n)
    (A : Fin n → Matrix ι ι ℝ) (hA : ∀ i, (A i).PosSemidef) (hsum : ∑ i, A i = (n : ℝ) • 1)
    (K : Submodule ℝ (ι → ℝ)) (hK : ∀ i, ∀ x ∈ K, A i *ᵥ x ∈ K) (hd : Module.finrank ℝ K ≤ d)
    (v : ι → ℝ) (hv : v ∈ K) (hv0 : 0 < v ⬝ᵥ v) (c : ℝ) (hc : 1 < c)
    (hword : ∀ t : Fin m → Fin n, Function.Injective t →
      v ⬝ᵥ (((List.ofFn t).map A).prod *ᵥ v) = c * (v ⬝ᵥ v)) :
    ¬ RechtReUpperHolds m n d ∧ ¬ RechtReHolds m n d := by
  obtain ⟨U, hU, hUU⟩ := exists_compression K hd
  let B : Fin n → Matrix (Fin d) (Fin d) ℂ := fun i => toC d (U * A i * Uᵀ)
  have hB : ∀ i, (B i).PosSemidef := fun i => toC_posSemidef (by
    have := (hA i).mul_mul_conjTranspose_same U
    rwa [conjTranspose_eq_transpose_of_trivial] at this)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- the average has norm at most one
  have havg : avgAll n d B = toC d (U * Uᵀ) := by
    rw [avgAll, ← map_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hsum, ← toC_smul]
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hn', one_smul, Matrix.mul_one]
  have hnorm : ‖avgAll n d B‖ ≤ 1 := by
    have h1 : (avgAll n d B)ᴴ * avgAll n d B = avgAll n d B := by
      have h2 : (toC d (U * Uᵀ))ᴴ = toC d (U * Uᵀ) := by
        ext a b
        simp [Matrix.mul_apply, mul_comm]
      rw [havg, h2, ← map_mul, hUU]
    have h3 := l2_opNorm_conjTranspose_mul_self (avgAll n d B)
    rw [h1] at h3
    nlinarith [norm_nonneg (avgAll n d B)]
  have hr : ‖avgAll n d B‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hnorm
  -- the test vector
  let u : Fin d → ℝ := U *ᵥ v
  let x : Fin d → ℂ := fun a => (u a : ℂ)
  have hdot : ∀ y, u ⬝ᵥ (U *ᵥ y) = v ⬝ᵥ y := fun y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hU v hv]
  have hxx : star x ⬝ᵥ x = ((v ⬝ᵥ v : ℝ) : ℂ) := by
    have := toC_quad 1 u
    rwa [map_one, one_mulVec, one_mulVec, hdot v] at this
  have hW : star x ⬝ᵥ (avgDistinct m n d B *ᵥ x) = ((c * (v ⬝ᵥ v) : ℝ) : ℂ) := by
    have hw : ∀ t : Fin m → Fin n, Function.Injective t →
        star x ⬝ᵥ ((List.ofFn fun i => B (t i)).prod *ᵥ x) = ((c * (v ⬝ᵥ v) : ℝ) : ℂ) := by
      intro t ht
      have e : (List.ofFn fun i => B (t i)).prod =
          toC d ((((List.ofFn t).map A).map fun M => U * M * Uᵀ).prod) := by
        rw [map_list_prod, List.map_map, List.map_map, List.map_ofFn]
        rfl
      obtain ⟨-, h2⟩ := prod_compression hU hv ((List.ofFn t).map A) (by
        intro M hM
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hM
        exact hK i)
      rw [e, toC_quad, h2, hdot, hword t ht]
    have hcard : (n.descFactorial m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.2 hmn).ne'
    rw [avgDistinct, smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum,
      Finset.sum_congr rfl fun t ht => hw t (Finset.mem_filter.1 ht).2, Finset.sum_const,
      card_injective, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have h := (H B hB).dotProduct_mulVec_nonneg x
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, hW, hxx,
      Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real] at h
    nlinarith
  · have h := norm_quad_le (avgDistinct m n d B) x
    rw [hW, hxx, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg hv0.le] at h
    have h' := (H B hB).trans hr
    nlinarith

end AutoMath.UpperBoundFactor3
