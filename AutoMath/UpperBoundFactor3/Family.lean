module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.PosDef

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The equivariant family with a two-row component

The matrices act on pairs `(x, y)` with `x ∈ ℝ ^ n` and `y ∈ ℝ ^ (n × n)`. Let `S` be the space of
symmetric `y` with zero diagonal and zero row sums. The numbers `g i l a b` are the entries of twice
the orthogonal projection of `e i ⊗ e l` to `S`. With `z = e i - 1 / n`,
`A i (x, y) = (X i x + 2 ε y (i, ·), y + ε ∑ l, x l • g i l)` for `y ∈ S`, where
`X i = 1 + κ (𝟙 zᵀ + z 𝟙ᵀ) + β (n z zᵀ - (1 - J / n))`.

The subspace `ℝ ^ n ⊕ S` is invariant and has dimension at most `n (n - 1) / 2`. A product of `A i`
with distinct indices is applied to `(𝟙, 0)` one factor at a time; only the entries at unused
indices matter, and these are constant.
-/

@[expose] public section

open Matrix

namespace AutoMath.UpperBoundFactor3

variable {n : ℕ}

/-- The Kronecker delta. -/
def e (i a : Fin n) : ℝ := if i = a then 1 else 0

theorem e_comm (i a : Fin n) : e i a = e a i := by simp [e, eq_comm]

theorem e_self (i : Fin n) : e i i = 1 := by simp [e]

theorem e_ne {i a : Fin n} (h : i ≠ a) : e i a = 0 := by simp [e, h]

theorem sum_e (i : Fin n) : ∑ a, e i a = 1 := by simp [e]

theorem sum_e_mul (i : Fin n) (f : Fin n → ℝ) : ∑ a, e i a * f a = f i := by simp [e]

/-- The entries of `g` without the condition on the indices. -/
noncomputable def h (i l a b : Fin n) : ℝ :=
  e i a * e l b + e i b * e l a - (e i a + e i b + e l a + e l b) / ((n : ℝ) - 2) +
    2 / (((n : ℝ) - 1) * ((n : ℝ) - 2))

/-- The entry at `(a, b)` of twice the projection of `e i ⊗ e l` to the space `S`. -/
noncomputable def g (i l a b : Fin n) : ℝ := if i = l ∨ a = b then 0 else h i l a b

theorem g_symm (i l a b : Fin n) : g i l b a = g i l a b := by
  simp only [g, h, eq_comm (a := b)]
  split_ifs <;> ring

theorem g_swap (i l a b : Fin n) : g i l a b = g a b l i := by
  have h1 : (i = l ∨ a = b) ↔ (a = b ∨ l = i) := by rw [or_comm, eq_comm (a := i)]
  have h2 : h i l a b = h a b l i := by
    rw [h, h, e_comm a l, e_comm b i, e_comm a i, e_comm b l]
    ring
  simp only [g, h1, h2]

theorem g_diag (i l a : Fin n) : g i l a a = 0 := by simp [g]

theorem g_row (hn : 7 ≤ (n : ℝ)) (i l a : Fin n) : ∑ b, g i l a b = 0 := by
  by_cases hil : i = l
  · simp [g, hil]
  have h1 : ∀ b, g i l a b = h i l a b - e a b * h i l a b := by
    intro b
    by_cases hab : a = b
    · simp [g, hab, e_self]
    · simp [g, hab, hil, e_ne]
  have h2 : e i a * e l a = 0 := by
    by_cases hia : i = a
    · rw [e_ne (i := l) (a := a) (by rintro rfl; exact hil hia), mul_zero]
    · rw [e_ne hia, zero_mul]
  have n1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have n2 : (n : ℝ) - 2 ≠ 0 := by linarith
  rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_sub_distrib, sum_e_mul]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    ← Finset.sum_mul, sum_e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : e i a * e l a + e i a * e l a = 0 := by rw [h2, add_zero]
  rw [h3]
  field_simp
  ring

/-- The space `S`: symmetric, with zero diagonal and zero row sums. -/
structure Good (y : Fin n → Fin n → ℝ) : Prop where
  symm : ∀ a b, y b a = y a b
  diag : ∀ a, y a a = 0
  row : ∀ a, ∑ b, y a b = 0

theorem g_good (hn : 7 ≤ (n : ℝ)) (i l : Fin n) : Good (g i l) :=
  ⟨g_symm i l, g_diag i l, g_row hn i l⟩

theorem Good.add_sum {y : Fin n → Fin n → ℝ} (hy : Good y) (hn : 7 ≤ (n : ℝ)) (ε : ℝ) (i : Fin n)
    (x : Fin n → ℝ) : Good fun a b => ε * ∑ l, g i l a b * x l + y a b where
  symm a b := by simp only [g_symm i _ a b, hy.symm a b]
  diag a := by simp [g_diag, hy.diag]
  row a := by
    rw [Finset.sum_add_distrib, hy.row, ← Finset.mul_sum, Finset.sum_comm]
    simp [← Finset.sum_mul, g_row hn]

/-- On `S` the kernel `g` is twice the identity. -/
theorem sum_g_mul {y : Fin n → Fin n → ℝ} (hy : Good y) (i l : Fin n) :
    ∑ a, ∑ b, g i l a b * y a b = 2 * y i l := by
  by_cases hil : i = l
  · simp [g, hil, hy.diag]
  have h1 : ∀ a b, g i l a b * y a b = h i l a b * y a b := by
    intro a b
    by_cases hab : a = b
    · simp [hab, hy.diag]
    · simp [g, hab, hil]
  have col : ∀ b, ∑ a, y a b = 0 := fun b => by
    rw [← hy.row b]
    exact Finset.sum_congr rfl fun a _ => hy.symm b a
  have h2 : ∀ a, ∑ b, h i l a b * y a b = e i a * y a l + e l a * y a i -
      (y a i + y a l) / ((n : ℝ) - 2) := by
    intro a
    have : ∀ b, h i l a b * y a b = e i a * (e l b * y a b) + e l a * (e i b * y a b) -
        ((e i a + e l a) * y a b + (e i b * y a b + e l b * y a b)) / ((n : ℝ) - 2) +
          2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) * y a b := fun b => by
      rw [h]
      ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.mul_sum, sum_e_mul, hy.row]
    ring
  simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, sum_e_mul,
    col, hy.symm i l]
  ring

/-- The Gram matrix of the columns of the off-diagonal block. -/
theorem g_gram (hn : 7 ≤ (n : ℝ)) (i k l : Fin n) :
    g i k i l = ((n : ℝ) - 3) / ((n : ℝ) - 2) * ((1 - e i k) * (1 - e i l) * e k l -
      (1 - e i k) * (1 - e i l) / ((n : ℝ) - 1)) := by
  have n1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have n2 : (n : ℝ) - 2 ≠ 0 := by linarith
  by_cases hk : i = k
  · subst hk
    simp [g, e_self]
  by_cases hl : i = l
  · subst hl
    simp [g, e_self]
  simp only [g, h, hk, hl, or_self, ite_false, e_self, e_ne hk, e_ne hl, e_ne (Ne.symm hk)]
  field_simp
  ring

/-- The vector `e i - 1 / n`. -/
noncomputable def z (i a : Fin n) : ℝ := e i a - 1 / n

/-- The upper left block. -/
noncomputable def X (κ β : ℝ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => e a b + κ * (z i a + z i b) + β * (n * z i a * z i b - (e a b - 1 / n))

/-- The off-diagonal block. -/
noncomputable def T (ε : ℝ) (i : Fin n) : Matrix (Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun l p => ε * g i l p.1 p.2

/-- The family. -/
noncomputable def A (κ β ε : ℝ) (i : Fin n) :
    Matrix (Fin n ⊕ Fin n × Fin n) (Fin n ⊕ Fin n × Fin n) ℝ :=
  fromBlocks (X κ β i) (T ε i) (T ε i)ᴴ 1

theorem sum_A (hn : 7 ≤ (n : ℝ)) (κ β ε : ℝ) : ∑ i : Fin n, A κ β ε i = (n : ℝ) • 1 := by
  have n0 : (n : ℝ) ≠ 0 := by linarith
  have hz : ∀ a : Fin n, ∑ i, z i a = 0 := by
    intro a
    simp only [z, Finset.sum_sub_distrib, e_comm _ a, sum_e, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hzz : ∀ a b : Fin n, ∑ i, z i a * z i b = e a b - 1 / n := by
    intro a b
    have : ∀ i, z i a * z i b = e a i * e i b - (1 / n) * e a i - (1 / n) * z i b := by
      intro i
      rw [z, z, e_comm i a]
      ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_e_mul, sum_e, hz]
    ring
  have hg : ∀ l a b : Fin n, ∑ i, g i l a b = 0 := by
    intro l a b
    simp only [g_swap _ l a b, g_row hn]
  ext p q
  rw [Matrix.sum_apply]
  rcases p with a | p <;> rcases q with b | q
  · have : ∀ i, A κ β ε i (Sum.inl a) (Sum.inl b) = e a b + κ * (z i a + z i b) +
        β * (n * (z i a * z i b) - (e a b - 1 / n)) := fun i => by
      simp [A, X, mul_assoc]
    have one : ((n : ℝ) • (1 : Matrix (Fin n ⊕ Fin n × Fin n) (Fin n ⊕ Fin n × Fin n) ℝ))
        (Sum.inl a) (Sum.inl b) = n * e a b := by simp [Matrix.one_apply, e]
    simp only [one, this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hz,
      hzz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · simp [A, T, ← Finset.mul_sum, hg]
  · simp [A, T, ← Finset.mul_sum, hg]
  · simp [A, Matrix.one_apply]

theorem A_posSemidef (hn : 7 ≤ (n : ℝ)) {κ β ε : ℝ}
    (h1 : ((n : ℝ) - 1) * κ ^ 2 ≤ 1 + β * ((n : ℝ) - 2))
    (h2 : 2 * ((n : ℝ) - 3) * ε ^ 2 ≤ ((n : ℝ) - 2) * (1 - β)) (i : Fin n) :
    (A κ β ε i).PosSemidef := by
  have n0 : 0 < (n : ℝ) := by linarith
  have n1 : 0 < (n : ℝ) - 1 := by linarith
  have n2 : 0 < (n : ℝ) - 2 := by linarith
  have : Invertible (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) := invertibleOne
  rw [A, PosDef.fromBlocks₂₂ _ _ PosDef.one, inv_one, Matrix.mul_one]
  -- the entries of the Schur complement
  have entry : ∀ a b, (X κ β i - T ε i * (T ε i)ᴴ) a b = e a b + κ * (z i a + z i b) +
      β * (n * z i a * z i b - (e a b - 1 / n)) - 2 * ε ^ 2 * g i a i b := by
    intro a b
    have : (T ε i * (T ε i)ᴴ) a b = ε ^ 2 * ∑ c, ∑ d, g i b c d * g i a c d := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [T, of_apply, conjTranspose_apply, star_trivial]
      ring
    rw [Matrix.sub_apply, this, sum_g_mul (g_good hn i a), X, of_apply]
    ring
  refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext a b
    rw [conjTranspose_apply, star_trivial, entry, entry, g_gram hn, g_gram hn, e_comm b a]
    ring
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ a, x a := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ a, x a ^ 2 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 2 * ε ^ 2 * (((n : ℝ) - 3) / ((n : ℝ) - 2)) := ⟨_, rfl⟩
  have sz : ∑ a, z i a * x a = x i - s / n := by
    simp only [z, sub_mul, Finset.sum_sub_distrib, sum_e_mul, ← Finset.mul_sum, ← hs]
    ring
  have su : ∑ a, (1 - e i a) * x a = s - x i := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, sum_e_mul, ← hs]
  have hform : star x ⬝ᵥ ((X κ β i - T ε i * (T ε i)ᴴ) *ᵥ x) =
      q + 2 * κ * s * (x i - s / n) + β * (n * (x i - s / n) ^ 2 - (q - s ^ 2 / n)) -
        τ * (q - x i ^ 2 - (s - x i) ^ 2 / ((n : ℝ) - 1)) := by
    have row : ∀ a, ((X κ β i - T ε i * (T ε i)ᴴ) *ᵥ x) a =
        (1 - β) * x a + κ * (z i a * s + (x i - s / n)) + β * (n * z i a * (x i - s / n) + s / n) -
          τ * ((1 - e i a) * ((1 - e i a) * x a) - (1 - e i a) * (s - x i) / ((n : ℝ) - 1)) := by
      intro a
      have t : ∀ b, (X κ β i - T ε i * (T ε i)ᴴ) a b * x b =
          (1 - β) * (e a b * x b) + κ * (z i a * x b + z i b * x b) +
            β * (n * z i a * (z i b * x b) + x b / n) -
              τ * ((1 - e i a) * (e a b * ((1 - e i b) * x b)) -
                (1 - e i a) * ((1 - e i b) * x b) / ((n : ℝ) - 1)) := by
        intro b
        rw [entry, g_gram hn, hτ]
        ring
      simp only [mulVec, dotProduct, t, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_div, sum_e_mul, sz, su, ← hs]
    have uu : ∀ a, (1 - e i a) * (1 - e i a) = 1 - e i a := by
      intro a
      by_cases hia : i = a
      · simp [hia, e_self]
      · simp [e_ne hia]
    have t : ∀ a, x a * ((X κ β i - T ε i * (T ε i)ᴴ) *ᵥ x) a =
        (1 - β) * x a ^ 2 + κ * (s * (z i a * x a) + (x i - s / n) * x a) +
          β * (n * (x i - s / n) * (z i a * x a) + s / n * x a) -
            τ * ((x a ^ 2 - e i a * x a ^ 2) -
              (s - x i) * ((1 - e i a) * x a) / ((n : ℝ) - 1)) := by
      intro a
      rw [row, ← mul_assoc (1 - e i a) (1 - e i a), uu]
      ring
    simp only [dotProduct, star_trivial, t, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_div, sz, su, sum_e_mul i fun a => x a ^ 2, ← hs, ← hq]
    ring
  rw [hform]
  -- Cauchy–Schwarz on the coordinates different from `i`
  have hR : 0 ≤ q - x i ^ 2 - (s - x i) ^ 2 / ((n : ℝ) - 1) := by
    have c := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i) (f := x)
    have c1 : ∑ a ∈ Finset.univ.erase i, x a = s - x i := by
      rw [hs, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
    have c2 : ∑ a ∈ Finset.univ.erase i, x a ^ 2 = q - x i ^ 2 := by
      rw [hq, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
    have c3 : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_pred (by exact_mod_cast n0)]
    rw [c1, c2, c3] at c
    rw [sub_nonneg, div_le_iff₀ n1]
    linarith
  have hτ' : τ ≤ 1 - β := by
    rw [hτ, ← mul_div_assoc, div_le_iff₀ n2]
    linarith
  obtain ⟨w, hw⟩ : ∃ w, w = x i - s / n := ⟨_, rfl⟩
  have hx : x i = w + s / n := by rw [hw]; ring
  have split : q + 2 * κ * s * (x i - s / n) + β * (n * (x i - s / n) ^ 2 - (q - s ^ 2 / n)) -
        τ * (q - x i ^ 2 - (s - x i) ^ 2 / ((n : ℝ) - 1)) =
      (1 - β - τ) * (q - x i ^ 2 - (s - x i) ^ 2 / ((n : ℝ) - 1)) + (s + n * κ * w) ^ 2 / n +
        n * w ^ 2 / ((n : ℝ) - 1) * (1 + β * ((n : ℝ) - 2) - ((n : ℝ) - 1) * κ ^ 2) := by
    rw [hx]
    field_simp
    ring
  rw [split]
  have p1 := mul_nonneg (sub_nonneg.2 hτ') hR
  have p2 : 0 ≤ (s + n * κ * w) ^ 2 / n := by positivity
  have p3 : 0 ≤ n * w ^ 2 / ((n : ℝ) - 1) * (1 + β * ((n : ℝ) - 2) - ((n : ℝ) - 1) * κ ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.2 h1)
  linarith

/-- The invariant subspace `ℝ ^ n ⊕ S`. -/
def K (n : ℕ) : Submodule ℝ (Fin n ⊕ Fin n × Fin n → ℝ) where
  carrier := {x | Good fun a b => x (Sum.inr (a, b))}
  add_mem' {x y} hx hy :=
    ⟨fun a b => by simp only [Pi.add_apply, hx.symm a b, hy.symm a b],
      fun a => by simp only [Pi.add_apply, hx.diag, hy.diag, add_zero],
      fun a => by simp only [Pi.add_apply, Finset.sum_add_distrib, hx.row, hy.row, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => by simp⟩
  smul_mem' r x hx :=
    ⟨fun a b => by simp only [Pi.smul_apply, hx.symm a b],
      fun a => by simp only [Pi.smul_apply, hx.diag, smul_zero],
      fun a => by simp only [Pi.smul_apply, ← Finset.smul_sum, hx.row, smul_zero]⟩

/-- The map from the invariant subspace to functions on the two-element subsets. -/
def toPairs (n : ℕ) :
    (Fin n ⊕ Fin n × Fin n → ℝ) →ₗ[ℝ] ({p : Sym2 (Fin n) // ¬ p.IsDiag} → ℝ) where
  toFun x p := Sym2.lift ⟨fun a b => x (Sum.inl a) + x (Sum.inl b) +
    (x (Sum.inr (a, b)) + x (Sum.inr (b, a))), fun a b => by ring⟩ p.1
  map_add' x y := by
    ext ⟨p, hp⟩
    induction p with | _ a b
    simp only [Sym2.lift_mk, Pi.add_apply]
    ring
  map_smul' r x := by
    ext ⟨p, hp⟩
    induction p with | _ a b
    simp only [Sym2.lift_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem finrank_K (hn : 7 ≤ (n : ℝ)) : Module.finrank ℝ (K n) ≤ n * (n - 1) / 2 := by
  have inj : Function.Injective ((toPairs n).domRestrict (K n)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ h0
    have hx : Good fun a b => x (Sum.inr (a, b)) := hx
    have h1 : ∀ a b, x (Sum.inl a) + x (Sum.inl b) + 2 * x (Sum.inr (a, b)) =
        e a b * (2 * x (Sum.inl b)) := by
      intro a b
      by_cases hab : a = b
      · subst hab
        rw [hx.diag a, e_self]
        ring
      · have := congrFun h0 ⟨s(a, b), by simpa using hab⟩
        simp only [LinearMap.domRestrict_apply, toPairs, LinearMap.coe_mk, AddHom.coe_mk,
          Sym2.lift_mk, Pi.zero_apply, hx.symm a b] at this
        rw [e_ne hab]
        linarith
    have h2 : ∀ a, ((n : ℝ) - 2) * x (Sum.inl a) + ∑ b, x (Sum.inl b) = 0 := by
      intro a
      have := Finset.sum_congr rfl fun b (_ : b ∈ Finset.univ) => h1 a b
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hx.row a, sum_e_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have h3 : ∑ b, x (Sum.inl b) = 0 := by
      have := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => h2 a
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_zero] at this
      have h4 : (2 * (n : ℝ) - 2) * ∑ b, x (Sum.inl b) = 0 := by linarith
      exact (mul_eq_zero.1 h4).resolve_left (by linarith)
    have h4 : ∀ a, x (Sum.inl a) = 0 := by
      intro a
      have := h2 a
      rw [h3, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    refine Subtype.ext (funext ?_)
    rintro (a | ⟨a, b⟩)
    · exact h4 a
    · have := h1 a b
      rw [h4, h4] at this
      change x (Sum.inr (a, b)) = 0
      linarith
  refine (LinearMap.finrank_le_finrank_of_injective inj).trans ?_
  rw [Module.finrank_fintype_fun_eq_card, Sym2.card_subtype_not_diag, Fintype.card_fin,
    Nat.choose_two_right]

/-- The first component of `A i x`. -/
theorem A_mulVec_inl {κ β ε : ℝ} (i : Fin n) {x : Fin n ⊕ Fin n × Fin n → ℝ} (hx : x ∈ K n)
    (a : Fin n) {s w : ℝ} (hs : ∑ b, x (Sum.inl b) = s) (hw : x (Sum.inl i) - s / n = w) :
    (A κ β ε i *ᵥ x) (Sum.inl a) = x (Sum.inl a) + κ * (z i a * s + w) +
      β * (n * z i a * w - (x (Sum.inl a) - s / n)) + 2 * ε * x (Sum.inr (i, a)) := by
  have sz : ∑ b, z i b * x (Sum.inl b) = w := by
    simp only [z, sub_mul, Finset.sum_sub_distrib, sum_e_mul, ← Finset.mul_sum, hs, ← hw]
    ring
  have t : ∀ b, X κ β i a b * x (Sum.inl b) = (1 - β) * (e a b * x (Sum.inl b)) +
      κ * (z i a * x (Sum.inl b) + z i b * x (Sum.inl b)) +
        β * (n * z i a * (z i b * x (Sum.inl b)) + x (Sum.inl b) / n) := by
    intro b
    rw [X, of_apply]
    ring
  have hg : ∑ c, ∑ d, ε * g i a c d * x (Sum.inr (c, d)) = ε * (2 * x (Sum.inr (i, a))) := by
    rw [← sum_g_mul hx i a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => mul_assoc _ _ _
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, A, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, t, T, of_apply, hg, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, sum_e_mul, sz, hs]
  ring

/-- The second component of `A i x`. -/
theorem A_mulVec_inr {κ β ε : ℝ} (i : Fin n) (x : Fin n ⊕ Fin n × Fin n → ℝ) (a b : Fin n) :
    (A κ β ε i *ᵥ x) (Sum.inr (a, b)) =
      ε * ∑ l, g i l a b * x (Sum.inl l) + x (Sum.inr (a, b)) := by
  have h1 : ∑ p, (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a, b) p * x (Sum.inr p) =
      x (Sum.inr (a, b)) := by simp [Matrix.one_apply]
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, A, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    h1, T, conjTranspose_apply, of_apply, star_trivial, mul_assoc, ← Finset.mul_sum]

theorem A_mem_K (hn : 7 ≤ (n : ℝ)) (κ β ε : ℝ) (i : Fin n) {x : Fin n ⊕ Fin n × Fin n → ℝ}
    (hx : x ∈ K n) : A κ β ε i *ᵥ x ∈ K n := by
  change Good fun a b => (A κ β ε i *ᵥ x) (Sum.inr (a, b))
  simp only [A_mulVec_inr]
  exact Good.add_sum hx hn ε i _

/-- What is known about the vector after the indices in `L` have been used. -/
structure State (κ ε s t : ℝ) (L : List (Fin n)) (x : Fin n ⊕ Fin n × Fin n → ℝ) : Prop where
  mem : x ∈ K n
  sum : ∑ a, x (Sum.inl a) = n * (1 - κ ^ 2 * t)
  val : ∀ a ∉ L, x (Sum.inl a) = 1 - κ ^ 2 * t - κ * s
  pair : ∀ a ∉ L, ∀ b ∉ L, a ≠ b →
    x (Sum.inr (a, b)) = 2 * n * ε * κ * t / (((n : ℝ) - 1) * ((n : ℝ) - 2))

/-- The vector `(𝟙, 0)`. -/
def v (n : ℕ) : Fin n ⊕ Fin n × Fin n → ℝ := Sum.elim (fun _ => 1) fun _ => 0

theorem state_nil (κ ε : ℝ) : State κ ε 0 0 [] (v n) where
  mem := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => by simp [v]⟩
  sum := by simp [v]
  val _ _ := by simp [v]
  pair _ _ _ _ _ := by simp [v]

theorem State.cons (hn : 7 ≤ (n : ℝ)) {κ β ε s t : ℝ} {L : List (Fin n)}
    {x : Fin n ⊕ Fin n × Fin n → ℝ}
    (hβ : κ ^ 2 + 4 * n * ε ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) = 2 * β)
    (hx : State κ ε s t L x) {i : Fin n} (hi : i ∉ L) :
    State κ ε (1 + (1 - 2 * β) * s - 2 * β * t) (t + s) (i :: L) (A κ β ε i *ᵥ x) := by
  have n0 : (n : ℝ) ≠ 0 := by linarith
  have n1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have n2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hw : x (Sum.inl i) - n * (1 - κ ^ 2 * t) / n = -(κ * s) := by
    rw [hx.val i hi]
    field_simp
    ring
  have inl := fun a => A_mulVec_inl (κ := κ) (β := β) (ε := ε) i hx.mem a hx.sum hw
  refine ⟨A_mem_K hn κ β ε i hx.mem, ?_, fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · have hz : ∑ a, z i a = 0 := by
      simp only [z, Finset.sum_sub_distrib, sum_e, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    have hr := hx.mem.row i
    simp only [inl, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hz, hr, hx.sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  · rw [List.mem_cons, not_or] at ha
    rw [inl, hx.val a ha.2, hx.pair i hi a ha.2 (Ne.symm ha.1), z, e_ne (Ne.symm ha.1)]
    have : κ * t * (κ ^ 2 + 4 * n * ε ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) - 2 * β) = 0 := by
      rw [hβ, sub_self, mul_zero]
    refine eq_of_sub_eq_zero (Eq.trans ?_ this)
    field_simp
    ring
  · rw [List.mem_cons, not_or] at ha hb
    have t1 : ∀ l, g i l a b * x (Sum.inl l) =
        (1 - e i l) * (2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) * x (Sum.inl l) -
          (e a l * x (Sum.inl l) + e b l * x (Sum.inl l)) / ((n : ℝ) - 2)) := by
      intro l
      by_cases hil : i = l
      · simp [g, hil, e_self]
      · simp only [g, h, hil, hab, or_self, ite_false, e_ne (Ne.symm ha.1), e_ne (Ne.symm hb.1),
          e_ne hil, e_comm l]
        ring
    have t2 : ∑ l, g i l a b * x (Sum.inl l) = 2 * n * κ * s / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      simp only [t1, sub_mul (1 : ℝ), one_mul, Finset.sum_sub_distrib, sum_e_mul i,
        Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, sum_e_mul, hx.sum, e_ne ha.1,
        e_ne hb.1, hx.val i hi, hx.val a ha.2, hx.val b hb.2]
      field_simp
      ring
    rw [A_mulVec_inr, t2, hx.pair a ha.2 b hb.2 hab]
    ring

/-- The state after a product of matrices with distinct indices. -/
theorem state_prod (hn : 7 ≤ (n : ℝ)) {κ β ε : ℝ} {s t : ℕ → ℝ}
    (hβ : κ ^ 2 + 4 * n * ε ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) = 2 * β)
    (s0 : s 0 = 0) (t0 : t 0 = 0) (hs : ∀ j, s (j + 1) = 1 + (1 - 2 * β) * s j - 2 * β * t j)
    (ht : ∀ j, t (j + 1) = t j + s j) :
    ∀ L : List (Fin n), L.Nodup →
      State κ ε (s L.length) (t L.length) L ((L.map (A κ β ε)).prod *ᵥ v n)
  | [], _ => by
    rw [List.map_nil, List.prod_nil, one_mulVec, List.length_nil, s0, t0]
    exact state_nil κ ε
  | i :: L, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, List.length_cons, hs, ht]
    exact (state_prod hn hβ s0 t0 hs ht L h.2).cons hn hβ h.1

theorem v_dot (x : Fin n ⊕ Fin n × Fin n → ℝ) : v n ⬝ᵥ x = ∑ a, x (Sum.inl a) := by
  simp [v, dotProduct, Fintype.sum_sum_type]

end AutoMath.UpperBoundFactor3
