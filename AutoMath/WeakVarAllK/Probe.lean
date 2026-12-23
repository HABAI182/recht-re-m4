module

public import AutoMath.WeakVarAllK.PermAvg
public import AutoMath.WeakVarSmallBand.Words

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Two probes and `M` matrices fixing a vector

On `ℝ φ ⊕ V` take the two matrices `(φ ± ε v₀) (φ ± ε v₀)ᵀ` and the matrices `φ φᵀ + B b`, where
the `B b` are positive semidefinite on `V` and `v₀` is a unit vector of `V`. With `t = ε²`:

* the quadratic form of the sum over all words is `a² p_k(t) + q_k(t, x)` at `a φ + x`;
* the image of `φ` under a word is `(1 + t a) φ + ε v` with `a`, `v` polynomial in `t`.

If `q_k(0, ·) < n ^ k` and the first-order term of `φ` for distinct letters exceeds the one for all
words, then the inequality fails for small `t > 0`.
-/

@[expose] public section

open Matrix Finset Filter Topology

namespace AutoMath.WeakVarAllK

open AutoMath.WeakVarK2 (WeakVarHolds)
open AutoMath.WeakVarSmallBand (run iid sum_run not_holds_of_labels)

variable {α β ι : Type*} [Fintype ι]

/-- The image of `v` under the first letters of `w`. -/
def seqRun (B : α → Matrix ι ι ℝ) (w : ℕ → α) (v : ι → ℝ) : ℕ → ι → ℝ
  | 0 => v
  | r + 1 => B (w r) *ᵥ seqRun B w v r

theorem run_eq (B : α → Matrix ι ι ℝ) (w : ℕ → α) (v : ι → ℝ) (k : ℕ) :
    run B k (fun i => w i) v = seqRun B w v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run, seqRun, ← ih]
    rfl

theorem dot_self_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa using dotProduct_star_self_nonneg v

theorem dot_sq_le (u v : ι → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have h := sum_mul_sq_le_sq_mul_sq univ u v
  simp only [sq, dotProduct] at h ⊢
  exact h

theorem mulVec_bound (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (∑ i, A i ⬝ᵥ A i) * (x ⬝ᵥ x) := by
  rw [sum_mul]
  simp only [dotProduct, mulVec]
  refine sum_le_sum fun i _ => ?_
  have h := dot_sq_le (A i) x
  rw [sq] at h
  exact h

/-- The vector `a φ + x`. -/
def vec (a : ℝ) (x : ι → ℝ) : Option ι → ℝ := fun o => o.elim a x

theorem vec_dot (a b : ℝ) (x y : ι → ℝ) : vec a x ⬝ᵥ vec b y = a * b + x ⬝ᵥ y := by
  simp [dotProduct, Fintype.sum_option, vec]

omit [Fintype ι] in
theorem vec_eta (y : Option ι → ℝ) : vec (y none) (fun i => y (some i)) = y := by
  funext o
  cases o <;> rfl

/-- The sign of a probe. -/
def sgn (s : Bool) : ℝ := if s then 1 else -1

theorem sgn_sq (s : Bool) : sgn s * sgn s = 1 := by cases s <;> simp [sgn]

/-- The two probes and the matrices `φ φᵀ + B b`. -/
def probe (B : β → Matrix ι ι ℝ) (v₀ : ι → ℝ) (ε : ℝ) :
    Bool ⊕ β → Matrix (Option ι) (Option ι) ℝ
  | .inl s => vecMulVec (vec 1 ((sgn s * ε) • v₀)) (vec 1 ((sgn s * ε) • v₀))
  | .inr b => Matrix.of fun i j =>
      i.elim (j.elim 1 fun _ => 0) fun i => j.elim 0 fun j => B b i j

variable (B : β → Matrix ι ι ℝ) (v₀ : ι → ℝ)

theorem probe_inr (ε : ℝ) (b : β) (a : ℝ) (x : ι → ℝ) :
    probe B v₀ ε (.inr b) *ᵥ vec a x = vec a (B b *ᵥ x) := by
  funext o
  cases o <;> simp [probe, mulVec, dotProduct, Fintype.sum_option, vec]

theorem probe_inl (ε : ℝ) (s : Bool) (a : ℝ) (x : ι → ℝ) :
    probe B v₀ ε (.inl s) *ᵥ vec a x = vec (a + sgn s * ε * (v₀ ⬝ᵥ x))
      (((a + sgn s * ε * (v₀ ⬝ᵥ x)) * (sgn s * ε)) • v₀) := by
  rw [probe, vecMulVec_mulVec, op_smul_eq_smul, vec_dot, one_mul, smul_dotProduct, smul_eq_mul]
  funext o
  cases o <;> simp [vec, mul_assoc]

omit [Fintype ι] in
theorem probe_posSemidef [Finite ι] (hB : ∀ b, (B b).PosSemidef) (ε : ℝ) (l : Bool ⊕ β) :
    (probe B v₀ ε l).PosSemidef := by
  have := Fintype.ofFinite ι
  rcases l with s | b
  · simpa [probe] using posSemidef_vecMulVec_self_star (vec 1 ((sgn s * ε) • v₀))
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y => ?_
    · ext i j
      have h := fun i j => congrFun (congrFun (hB b).isHermitian i) j
      cases i <;> cases j <;> simp_all [probe, conjTranspose_apply]
    · rw [← vec_eta y, star_trivial, probe_inr, vec_dot]
      have h := (hB b).dotProduct_mulVec_nonneg fun i => y (some i)
      rw [star_trivial] at h
      nlinarith [mul_self_nonneg (y none)]

/-! ### The sum over all words -/

section AllWords

variable [Fintype β]

/-- The pair `(p_k, q_k)`. -/
def pq (t : ℝ) : ℕ → ℝ × ((ι → ℝ) → ℝ)
  | 0 => (1, fun x => x ⬝ᵥ x)
  | k + 1 =>
    ((Fintype.card β + 2) * (pq t k).1 + 2 * t * (pq t k).2 v₀,
      fun x => ∑ b, (pq t k).2 (B b *ᵥ x) +
        2 * t * (v₀ ⬝ᵥ x) ^ 2 * ((pq t k).1 + t * (pq t k).2 v₀))

theorem pq_smul (t : ℝ) (k : ℕ) (c : ℝ) (x : ι → ℝ) :
    (pq B v₀ t k).2 (c • x) = c ^ 2 * (pq B v₀ t k).2 x := by
  induction k generalizing x with
  | zero =>
    simp only [pq, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  | succ k ih =>
    simp only [pq, mulVec_smul, ih, ← mul_sum, dotProduct_smul, smul_eq_mul]
    ring

theorem iid_probe (ε : ℝ) (k : ℕ) (a : ℝ) (x : ι → ℝ) :
    iid (probe B v₀ ε) k (vec a x) =
      a ^ 2 * (pq B v₀ (ε ^ 2) k).1 + (pq B v₀ (ε ^ 2) k).2 x := by
  induction k generalizing a x with
  | zero =>
    simp only [iid, vec_dot, pq]
    ring
  | succ k ih =>
    simp only [iid, Fintype.sum_sum_type, Fintype.sum_bool, probe_inl, probe_inr, ih, pq_smul, pq,
      sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sgn, ite_true, Bool.false_eq_true,
      ite_false]
    ring

theorem pq_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ (pq B v₀ t k).1 ∧ ∀ x, 0 ≤ (pq B v₀ t k).2 x := by
  induction k with
  | zero => exact ⟨zero_le_one, dot_self_nonneg⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := h2 v₀
    refine ⟨?_, fun x => ?_⟩
    · simp only [pq]
      positivity
    · simp only [pq]
      have := sum_nonneg fun b (_ : b ∈ univ) => h2 (B b *ᵥ x)
      positivity

theorem pq_zero (k : ℕ) (x : ι → ℝ) : (pq B v₀ 0 k).2 x = iid B k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [pq, iid, ih]

theorem iid_nonneg (k : ℕ) (x : ι → ℝ) : 0 ≤ iid B k x := by
  rw [← sum_run]
  exact sum_nonneg fun t _ => dot_self_nonneg _

theorem pq_continuous (k : ℕ) :
    (Continuous fun t => (pq B v₀ t k).1) ∧ ∀ x, Continuous fun t => (pq B v₀ t k).2 x := by
  induction k with
  | zero => exact ⟨continuous_const, fun x => continuous_const⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := h2 v₀
    have h4 : Continuous fun t : ℝ => 2 * t := continuous_const.mul continuous_id
    exact ⟨(continuous_const.mul h1).add (h4.mul h3), fun x =>
      (continuous_finsetSum univ fun b _ => h2 (B b *ᵥ x)).add
        ((h4.mul continuous_const).mul (h1.add (continuous_id.mul h3)))⟩

/-- A bound for `q_k(t, x) - q_k(0, x)`. -/
theorem pq_bound (hv : v₀ ⬝ᵥ v₀ = 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → (pq B v₀ t k).1 ≤ C ∧
      ∀ x, (pq B v₀ t k).2 x ≤ iid B k x + t * C * (x ⬝ᵥ x) := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun t ht _ => ⟨le_rfl, fun x => ?_⟩⟩
    have := dot_self_nonneg x
    simp only [pq, iid]
    nlinarith
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨c, hc, hcB⟩ : ∃ c : ℝ, 0 ≤ c ∧
        ∀ x, ∑ b, (B b *ᵥ x) ⬝ᵥ (B b *ᵥ x) ≤ c * (x ⬝ᵥ x) :=
      ⟨∑ b, ∑ i, B b i ⬝ᵥ B b i, sum_nonneg fun b _ => sum_nonneg fun i _ => dot_self_nonneg _,
        fun x => by
          rw [sum_mul]
          exact sum_le_sum fun b _ => mulVec_bound (B b) x⟩
    have hD := iid_nonneg B k v₀
    refine ⟨C * c + 2 * (C + (iid B k v₀ + C)) +
      ((Fintype.card β + 2) * C + 2 * (iid B k v₀ + C)), by positivity, fun t ht ht1 => ?_⟩
    obtain ⟨h1, h2⟩ := h t ht ht1
    obtain ⟨h3, h4⟩ := pq_nonneg B v₀ ht k
    have h5 : (pq B v₀ t k).2 v₀ ≤ iid B k v₀ + C := by
      have := h2 v₀
      rw [hv] at this
      nlinarith
    have h6 : t * (pq B v₀ t k).2 v₀ ≤ 1 * (iid B k v₀ + C) := by
      gcongr
      exact h4 v₀
    have h7 : 0 ≤ C * c := by positivity
    refine ⟨?_, fun x => ?_⟩
    · have h8 : ((Fintype.card β : ℝ) + 2) * (pq B v₀ t k).1 ≤ (Fintype.card β + 2) * C := by gcongr
      simp only [pq]
      nlinarith
    · have hx := dot_self_nonneg x
      have h8 : ∑ b, (pq B v₀ t k).2 (B b *ᵥ x) ≤ iid B (k + 1) x + t * C * (c * (x ⬝ᵥ x)) := by
        refine (sum_le_sum fun b _ => h2 (B b *ᵥ x)).trans ?_
        rw [sum_add_distrib, ← mul_sum, iid]
        gcongr
        exact hcB x
      have h9 : (v₀ ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ x := by simpa [hv] using dot_sq_le v₀ x
      have h10 : t * (v₀ ⬝ᵥ x) ^ 2 * ((pq B v₀ t k).1 + t * (pq B v₀ t k).2 v₀) ≤
          t * (x ⬝ᵥ x) * (C + (iid B k v₀ + C)) := by
        have := mul_nonneg ht (h4 v₀)
        gcongr
        linarith
      have h11 : 0 ≤ t * (x ⬝ᵥ x) *
          ((Fintype.card β + 2) * C + 2 * (iid B k v₀ + C)) := by positivity
      simp only [pq]
      linarith

/-- The first-order part of `p_k`. -/
def pi1 (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (Fintype.card β + 2) * pi1 t k + 2 * (pq B v₀ t k).2 v₀

theorem pq_fst (t : ℝ) (k : ℕ) :
    (pq B v₀ t k).1 = ((Fintype.card β : ℝ) + 2) ^ k + t * pi1 B v₀ t k := by
  induction k with
  | zero => simp [pq, pi1]
  | succ k ih =>
    simp only [pq, pi1, ih]
    ring

theorem pi1_continuous (k : ℕ) : Continuous fun t => pi1 B v₀ t k := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact (continuous_const.mul ih).add (continuous_const.mul ((pq_continuous B v₀ k).2 v₀))

theorem pi1_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ pi1 B v₀ t k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have := (pq_nonneg B v₀ ht k).2 v₀
    simp only [pi1]
    positivity

theorem pi1_zero (k : ℕ) : pi1 B v₀ 0 k = ((Fintype.card β : ℝ) + 2) ^ k *
    (2 * ∑ r ∈ range k, iid B r v₀ / ((Fintype.card β : ℝ) + 2) ^ (r + 1)) := by
  induction k with
  | zero => simp [pi1]
  | succ k ih =>
    rw [pi1, ih, pq_zero, sum_range_succ]
    field_simp
    ring

end AllWords

/-! ### Words without repetition -/

/-- The pair `(a, v)` for the first letters of `w`: the image of `φ` is `(1 + t a) φ + ε v`. -/
def st (t : ℝ) (w : ℕ → Bool ⊕ β) : ℕ → ℝ × (ι → ℝ)
  | 0 => (0, 0)
  | k + 1 =>
    match w k with
    | .inl s => ((st t w k).1 + sgn s * (v₀ ⬝ᵥ (st t w k).2),
        (sgn s * (1 + t * ((st t w k).1 + sgn s * (v₀ ⬝ᵥ (st t w k).2)))) • v₀)
    | .inr b => ((st t w k).1, B b *ᵥ (st t w k).2)

theorem seqRun_probe (ε : ℝ) (w : ℕ → Bool ⊕ β) (k : ℕ) :
    seqRun (probe B v₀ ε) w (vec 1 0) k =
      vec (1 + ε ^ 2 * (st B v₀ (ε ^ 2) w k).1) (ε • (st B v₀ (ε ^ 2) w k).2) := by
  induction k with
  | zero => simp [seqRun, st]
  | succ k ih =>
    rw [seqRun, ih, st]
    rcases w k with s | b
    · rw [probe_inl, dotProduct_smul, smul_eq_mul, smul_smul]
      have h1 : 1 + ε ^ 2 * (st B v₀ (ε ^ 2) w k).1 +
          sgn s * ε * (ε * (v₀ ⬝ᵥ (st B v₀ (ε ^ 2) w k).2)) =
          1 + ε ^ 2 * ((st B v₀ (ε ^ 2) w k).1 + sgn s * (v₀ ⬝ᵥ (st B v₀ (ε ^ 2) w k).2)) := by
        ring
      rw [h1]
      congr 2
      ring
    · rw [probe_inr, mulVec_smul]

/-- The first-order part of the squared norm. -/
def dn (t : ℝ) (w : ℕ → Bool ⊕ β) (k : ℕ) : ℝ :=
  2 * (st B v₀ t w k).1 + t * (st B v₀ t w k).1 ^ 2 + (st B v₀ t w k).2 ⬝ᵥ (st B v₀ t w k).2

theorem norm_probe (ε : ℝ) (w : ℕ → Bool ⊕ β) (k : ℕ) :
    seqRun (probe B v₀ ε) w (vec 1 0) k ⬝ᵥ seqRun (probe B v₀ ε) w (vec 1 0) k =
      1 + ε ^ 2 * dn B v₀ (ε ^ 2) w k := by
  rw [seqRun_probe, vec_dot, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dn]
  ring

theorem st_continuous (w : ℕ → Bool ⊕ β) (k : ℕ) :
    (Continuous fun t => (st B v₀ t w k).1) ∧ Continuous fun t => (st B v₀ t w k).2 := by
  induction k with
  | zero => exact ⟨continuous_const, continuous_const⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : Continuous fun t => v₀ ⬝ᵥ (st B v₀ t w k).2 := continuous_const.dotProduct h2
    simp only [st]
    rcases w k with s | b
    · have h4 := h1.add (continuous_const.mul h3 : Continuous fun t => sgn s * _)
      exact ⟨h4, (continuous_const.mul (continuous_const.add (continuous_id.mul h4))).smul
        continuous_const⟩
    · exact ⟨h1, continuous_const.matrix_mulVec h2⟩

theorem dn_continuous (w : ℕ → Bool ⊕ β) (k : ℕ) : Continuous fun t => dn B v₀ t w k := by
  obtain ⟨h1, h2⟩ := st_continuous B v₀ w k
  exact ((continuous_const.mul h1).add (continuous_id.mul (h1.pow 2))).add (h2.dotProduct h2)

/-- The limit criterion. -/
theorem not_holds_of_limit [Fintype β] [DecidableEq β] {n k d : ℕ} [NeZero n]
    (hn : Fintype.card β + 2 = n) (hk : 0 < k) (hkn : k ≤ n) (hB : ∀ b, (B b).PosSemidef)
    (hv : v₀ ⬝ᵥ v₀ = 1) (J : Option ι ↪ Fin d) {μ : ℝ} (hμ : μ < 1)
    (hN : ∀ x, iid B k x ≤ (n : ℝ) ^ k * (μ * (x ⬝ᵥ x)))
    (hF : 2 * ∑ r ∈ range k, iid B r v₀ / (n : ℝ) ^ (r + 1) <
      avg n (fun w : ℕ → Bool ⊕ β => dn B v₀ 0 w k)) : ¬ WeakVarHolds n k d := by
  have hn' : ((Fintype.card β : ℝ) + 2) = n := by exact_mod_cast hn
  have hcard : Fintype.card (Bool ⊕ β) = n := by simp [← hn, Nat.add_comm]
  have hn0 : (0 : ℝ) < (n : ℝ) ^ k := by
    have := NeZero.pos n
    positivity
  obtain ⟨C, hC, hb⟩ := pq_bound B v₀ hv k
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), pi1 B v₀ t k <
      (n : ℝ) ^ k * avg n (fun w : ℕ → Bool ⊕ β => dn B v₀ t w k) := by
    refine (Tendsto.eventually_lt (f := fun t => pi1 B v₀ t k)
      (g := fun t => (n : ℝ) ^ k * avg n (fun w : ℕ → Bool ⊕ β => dn B v₀ t w k))
      ((pi1_continuous B v₀ k).tendsto 0) (Continuous.tendsto ?_ 0) ?_).filter_mono
      nhdsWithin_le_nhds
    · exact continuous_const.mul (continuous_const.mul
        (continuous_finsetSum univ fun e _ => dn_continuous B v₀ (ord e) k))
    · rw [pi1_zero, hn']
      exact mul_lt_mul_of_pos_left hF hn0
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * C < (n : ℝ) ^ k * (1 - μ) := by
    refine (Tendsto.eventually_lt (f := fun t => t * C) (g := fun _ => (n : ℝ) ^ k * (1 - μ))
      (Continuous.tendsto (by fun_prop) 0) tendsto_const_nhds ?_).filter_mono nhdsWithin_le_nhds
    simpa using mul_pos hn0 (sub_pos.mpr hμ)
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, h1, h2, h3, h0⟩ := (h1.and (h2.and (h3.and self_mem_nhdsWithin))).exists
  have h0 : 0 < t := h0
  have ht : √t ^ 2 = t := Real.sq_sqrt h0.le
  have hp1 : (pq B v₀ t k).1 = (n : ℝ) ^ k + t * pi1 B v₀ t k := by rw [pq_fst, hn']
  have hpi := mul_nonneg h0.le (pi1_nonneg B v₀ h0.le k)
  refine not_holds_of_labels hk hcard hkn (probe B v₀ √t) (probe_posSemidef B v₀ hB √t) J
    (μ := (pq B v₀ t k).1 / (n : ℝ) ^ k) (div_pos (by linarith) hn0) (fun y => ?_) (vec 1 0) ?_
  · rw [← vec_eta y, iid_probe, ht, vec_dot, ← mul_assoc, mul_div_cancel₀ _ hn0.ne']
    set x : ι → ℝ := fun i => y (some i)
    have hx := dot_self_nonneg x
    have h4 : (pq B v₀ t k).2 x ≤ (n : ℝ) ^ k * (x ⬝ᵥ x) := by
      have h5 := (hb t h0.le h3.le).2 x
      have h6 := hN x
      have h7 := mul_le_mul_of_nonneg_right h2.le hx
      linarith
    have h8 : 0 ≤ t * pi1 B v₀ t k * (x ⬝ᵥ x) := by positivity
    rw [hp1] at *
    linarith
  · rw [sum_injective hcard hkn fun l =>
      run (probe B v₀ √t) k l (vec 1 0) ⬝ᵥ run (probe B v₀ √t) k l (vec 1 0)]
    have hf : (0 : ℝ) < n.descFactorial k := by exact_mod_cast Nat.descFactorial_pos.mpr hkn
    refine mul_lt_mul_of_pos_left ?_ hf
    have h4 : avg n (fun w : ℕ → Bool ⊕ β =>
        run (probe B v₀ √t) k (fun i => w i) (vec 1 0) ⬝ᵥ
          run (probe B v₀ √t) k (fun i => w i) (vec 1 0)) =
        1 + t * avg n (fun w : ℕ → Bool ⊕ β => dn B v₀ t w k) := by
      simp only [run_eq, norm_probe, ht]
      rw [avg_add (fun _ => 1) fun w : ℕ → Bool ⊕ β => t * dn B v₀ t w k, avg_const hcard,
        avg_mul_left]
    rw [h4, vec_dot, zero_dotProduct, hp1, div_mul_eq_mul_div, div_lt_iff₀ hn0]
    nlinarith [mul_lt_mul_of_pos_left h1 h0]

end AutoMath.WeakVarAllK
