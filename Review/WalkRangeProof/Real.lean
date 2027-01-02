module

public import FiniteMath.ExactWalk.RealWalk
public import Review.WalkExtraProof.Copies
public import Review.WalkExtraProof.CrossingRoot
public import Review.WalkRangeProof.Main

@[expose] public section

/-!
# Real matrices and the least base

Rational coordinates on the span of the columns carry the comparison to real matrices.
Independent copies of a pair and of long equal lists show that the base is least in
every rank.
-/

noncomputable section
namespace LazyWalk.Range

open Finset Matrix Filter
open scoped Classical Topology

open Exact (realSignMass realLazyMass SignedPairs)

variable {p : ℝ}

/-- The least base. -/
def base (p : ℝ) : ℝ := max (1 / (2 * (1 - 4*p + 6*p^2))) √(8*p)

lemma base_pos (p : ℝ) : 0 < base p :=
  (by have := mergeAlpha_pos p; unfold mergeAlpha at this; positivity :
    (0:ℝ) < 1 / (2 * (1 - 4*p + 6*p^2))).trans_le (le_max_left _ _)

lemma base_factor (hp : 0 < p) : base p * factor p = 1 := by
  have ha := mergeAlpha_pos p
  have hs : 0 < √(8 * p) := Real.sqrt_pos.mpr (by positivity)
  have hb : base p = max (1 / (2 * mergeAlpha p)) √(8*p) := rfl
  rcases le_total (2 * mergeAlpha p) (1 / √(8 * p)) with h | h
  · rw [hb, factor, min_eq_left h, max_eq_left]
    · field_simp
    · rwa [le_div_iff₀ (by positivity), mul_comm, ← le_div_iff₀ hs]
  · rw [hb, factor, min_eq_right h, max_eq_right]
    · field_simp
    · rwa [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hs]

lemma base_le_one (hle : p ≤ 1 / 8) : base p ≤ 1 := by
  refine max_le ?_ ?_
  · rw [div_le_one (by nlinarith [sq_nonneg (3*p-1)])]
    nlinarith
  · rw [Real.sqrt_le_iff]; constructor <;> linarith

lemma base_lt_one (hlt : p < 1 / 8) : base p < 1 := by
  refine max_lt ?_ ?_
  · rw [div_lt_one (by nlinarith [sq_nonneg (3*p-1)])]
    nlinarith
  · rw [Real.sqrt_lt' one_pos]; linarith

section Rational
variable {N : Type} [Fintype N] {I : Type} [Fintype I]

theorem rational_bound (hp : 0 ≤ p) (hle : p ≤ 1 / 8) (A : Matrix N I ℚ) (b : N → ℚ) :
    signMass A b ≤ base p ^ A.rank * lazyMass p A := by
  rcases hp.eq_or_lt with rfl | h
  · have h₁ := Exact.comparison (p := 0) le_rfl (by norm_num) A b
    have h₂ : base 0 = 1 / 2 := by norm_num [base]
    rw [h₂]
    norm_num at h₁
    calc _ = (1/2 : ℝ) ^ A.rank * (2 ^ A.rank * signMass A b) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  · calc _ = base p ^ A.rank * (factor p ^ A.rank * signMass A b) := by
          rw [← mul_assoc, ← mul_pow, base_factor h, one_pow, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (range_compare h hle A b).1
          (pow_nonneg (base_pos p).le _)

theorem rational_equality (hp : 0 < p) (hle : p ≤ 1 / 8) (A : Matrix N I ℚ) (b : N → ℚ) :
    signMass A b = base p ^ A.rank * lazyMass p A ↔
      b = 0 ∧ Exact.Paired A ∧ (0 < A.rank → factor p = 2 * mergeAlpha p) := by
  have hb := base_factor hp
  constructor
  · intro h
    refine (range_compare hp hle A b).2 ?_
    rw [h, ← mul_assoc, ← mul_pow, mul_comm (factor p), hb, one_pow, one_mul]
  · rintro ⟨rfl, hA, hf⟩
    have h := hA.comparison_eq p
    have he : factor p ^ A.rank = (2 * (1 - 4*p + 6*p^2)) ^ A.rank := by
      rcases Nat.eq_zero_or_pos A.rank with h₀ | h₀
      · simp [h₀]
      · rw [hf h₀]; rfl
    rw [← h, ← he, ← mul_assoc, ← mul_pow, hb, one_pow, one_mul]

end Rational

variable {N : Type*} {I : Type} [Fintype I]

/-- The comparison with the dimension of the rational span of the real columns. -/
theorem real_bound_rat (hp : 0 ≤ p) (hle : p ≤ 1 / 8) (A : Matrix N I ℝ) (b : N → ℝ) :
    realSignMass A b ≤
      base p ^ Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) * realLazyMass p A := by
  rw [Exact.realSignMass_eq, Exact.realLazyMass_eq]
  obtain ⟨_, B, z, hr, hs, hl, _⟩ := Exact.exists_walk_coordinates A.col b
  rw [← hs, ← hl, ← hr]
  exact rational_bound hp hle B z

lemma realLazyMass_pos (hp : 0 ≤ p) (hle : p ≤ 1 / 8) (A : Matrix N I ℝ) :
    0 < realLazyMass p A := by
  rw [Exact.realLazyMass_eq]
  obtain ⟨_, B, z, -, -, hl, _⟩ := Exact.exists_walk_coordinates A.col 0
  rw [← hl]
  exact Exact.positive_lazy_return hp (by linarith) B

theorem real_bound (hp : 0 ≤ p) (hle : p ≤ 1 / 8) (A : Matrix N I ℝ) (b : N → ℝ) :
    realSignMass A b ≤ base p ^ A.rank * realLazyMass p A :=
  (real_bound_rat hp hle A b).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (base_pos p).le (base_le_one hle) (Exact.real_rank_le_rat A))
    (realLazyMass_pos hp hle A).le)

theorem real_equality_rat (hp : 0 < p) (hle : p ≤ 1 / 8) (A : Matrix N I ℝ) (b : N → ℝ) :
    realSignMass A b =
        base p ^ Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) * realLazyMass p A ↔
      b = 0 ∧ SignedPairs ℚ A.col ∧
        (0 < Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) →
          factor p = 2 * mergeAlpha p) := by
  rw [Exact.realSignMass_eq, Exact.realLazyMass_eq]
  obtain ⟨_, B, z, hr, hs, hl, hz, hB⟩ := Exact.exists_walk_coordinates A.col b
  rw [← hs, ← hl, ← hr, rational_equality hp hle, hz, hB]

lemma factor_eq_iff (hp : 0 < p) : factor p = 2 * mergeAlpha p ↔ FiniteMath.WalkExtra.balance p ≤ 1 := by
  have ha := mergeAlpha_pos p
  have hs : 0 < √(8 * p) := Real.sqrt_pos.mpr (by positivity)
  rw [← not_lt, ← FiniteMath.WalkExtra.overtakes, not_lt, factor, min_eq_left_iff,
    le_div_iff₀ hs, mul_comm, ← le_div_iff₀ (by positivity)]
  rfl

theorem real_equality (hp : 0 < p) (hle : p ≤ 1 / 8)
    (h : FiniteMath.WalkExtra.balance p ≤ 1) (A : Matrix N I ℝ) (b : N → ℝ) :
    realSignMass A b = base p ^ A.rank * realLazyMass p A ↔ b = 0 ∧ SignedPairs ℝ A.col := by
  have hlt : p < 1 / 8 := lt_of_le_of_ne hle (by
    rintro rfl; norm_num [FiniteMath.WalkExtra.balance] at h)
  have hr := Exact.real_rank_le_rat A
  have hZ := realLazyMass_pos hp.le hle A
  have hf := (factor_eq_iff hp).mpr h
  constructor
  · intro he
    have hd : A.rank = Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) := by
      by_contra hne
      have h₁ := pow_lt_pow_right_of_lt_one₀ (base_pos p) (base_lt_one hlt)
        (lt_of_le_of_ne hr hne)
      have h₂ := real_bound_rat hp.le hle A b
      rw [he] at h₂
      exact absurd (mul_lt_mul_of_pos_right h₁ hZ) (not_lt.mpr h₂)
    rw [hd] at he
    obtain ⟨h₀, h₁, -⟩ := (real_equality_rat hp hle A b).mp he
    exact ⟨h₀, (Exact.signedPairs_iff_rat ℝ A.col).mpr
      ⟨h₁, A.finrank_span_range_col.trans hd⟩⟩
  · rintro ⟨h₀, h₁⟩
    obtain ⟨h₂, h₃⟩ := (Exact.signedPairs_iff_rat ℝ A.col).mp h₁
    have hd := A.finrank_span_range_col.symm.trans h₃
    rw [hd]
    exact (real_equality_rat hp hle A b).mpr ⟨h₀, h₂, fun _ => hf⟩

theorem real_strict (hp : 0 < p) (hle : p ≤ 1 / 8)
    (h : 1 < FiniteMath.WalkExtra.balance p) (A : Matrix N I ℝ) (b : N → ℝ)
    (hr : 0 < A.rank) : realSignMass A b < base p ^ A.rank * realLazyMass p A := by
  refine lt_of_le_of_ne (real_bound hp.le hle A b) fun he => ?_
  have h₁ := real_bound_rat hp.le hle A b
  have h₂ := pow_le_pow_of_le_one (base_pos p).le (base_le_one hle)
    (Exact.real_rank_le_rat A)
  have h₃ := (real_equality_rat hp hle A b).mp (le_antisymm h₁
    ((mul_le_mul_of_nonneg_right h₂ (realLazyMass_pos hp.le hle A).le).trans_eq he.symm))
  exact absurd ((factor_eq_iff hp).mp (h₃.2.2 (hr.trans_le (Exact.real_rank_le_rat A))))
    (not_le.mpr h)

/-! ## Rank zero and the examples -/

lemma real_zero {A : Matrix N I ℝ} (h : A.rank = 0) : A = 0 := by
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range A.col)
  have h₁ : Submodule.span ℝ (Set.range A.col) = ⊥ :=
    Submodule.finrank_eq_zero.mp (A.finrank_span_range_col.trans h)
  ext i j
  have h₂ : A.col j ∈ Submodule.span ℝ (Set.range A.col) := Submodule.subset_span ⟨j, rfl⟩
  rw [h₁, Submodule.mem_bot] at h₂
  exact congrFun h₂ i

lemma real_rank_zero {A : Matrix N I ℝ} (h : A.rank = 0) (b : N → ℝ) :
    realSignMass A b = (if b = 0 then 1 else 0) ∧ realLazyMass p A = 1 := by
  obtain rfl := real_zero h
  constructor
  · unfold realSignMass
    simp only [zero_mulVec, eq_comm (a := (0 : N → ℝ))]
    split <;> simp
  · unfold realLazyMass
    simp only [zero_mulVec, ite_true, mul_one]
    rw [← Fintype.prod_sum (fun _ : I => weight p)]
    refine prod_eq_one fun _ _ => ?_
    simp only [Fintype.sum_option, weight, sum_const, card_univ, ZMod.card]
    simp

/-- Independent copies of one row of equal steps, with real entries. -/
def realCopies (k n : ℕ) : Matrix (Fin k) (Fin k × Fin n) ℝ :=
  Matrix.of fun i j => if i = j.1 then 1 else 0

lemma realCopies_mulVec (k n : ℕ) (x : Fin k × Fin n → ℤ) :
    realCopies k n *ᵥ (fun i => (x i : ℝ)) = 0 ↔
      FiniteMath.WalkExtra.copies k n *ᵥ (fun i => (x i : ℚ)) = 0 := by
  have h : realCopies k n *ᵥ (fun i => (x i : ℝ)) =
      fun i => (((FiniteMath.WalkExtra.copies k n *ᵥ fun i => (x i : ℚ)) i : ℚ) : ℝ) := by
    ext i
    simp only [mulVec, dotProduct, realCopies, FiniteMath.WalkExtra.copies, of_apply]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    split <;> simp
  rw [h]
  simp only [funext_iff, Pi.zero_apply, Rat.cast_eq_zero]

lemma realCopies_rank (k : ℕ) {n : ℕ} (hn : 0 < n) : (realCopies k n).rank = k := by
  have hs : (realCopies k n).submatrix id (fun i => (i, ⟨0, hn⟩)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    rfl
  have h := Matrix.rank_submatrix_le (realCopies k n) id (fun i => (i, (⟨0, hn⟩ : Fin n)))
  rw [hs, Matrix.rank_one, Fintype.card_fin] at h
  exact le_antisymm ((Matrix.rank_le_card_height _).trans (Fintype.card_fin k).le) h

lemma realCopies_ratio (p : ℝ) (k n : ℕ) :
    realSignMass (realCopies k n) 0 / realLazyMass p (realCopies k n) =
      (signMass (FiniteMath.WalkExtra.ones n) 0 /
        lazyMass p (FiniteMath.WalkExtra.ones n)) ^ k := by
  rw [div_pow, ← FiniteMath.WalkExtra.copies_sign, ← FiniteMath.WalkExtra.copies_lazy]
  unfold realSignMass realLazyMass signMass lazyMass
  simp only [realCopies_mulVec]
  congr!

/-- The examples with their columns numbered. -/
lemma realCopies_fin (p : ℝ) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ A : Matrix (Fin k) (Fin (k * n)) ℝ, A.rank = k ∧
      realSignMass A 0 / realLazyMass p A =
        realSignMass (realCopies k n) 0 / realLazyMass p (realCopies k n) := by
  let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
  have hm (x : Fin (k * n) → ℤ) : (realCopies k n).submatrix id e *ᵥ (fun i => (x i : ℝ)) =
      realCopies k n *ᵥ (fun i => ((x ∘ e.symm) i : ℝ)) := by
    ext i
    exact Fintype.sum_equiv e _ _ fun j => by simp
  refine ⟨(realCopies k n).submatrix id e, ?_, ?_⟩
  · exact (rank_submatrix (realCopies k n) (Equiv.refl _) e).trans (realCopies_rank k hn)
  · congr 1
    · unfold realSignMass
      congr 1
      · refine sum_nbij' (· ∘ e.symm) (· ∘ e) (by simp) (by simp)
          (fun x _ => by ext; simp) (fun x _ => by ext; simp) fun x _ => ?_
        rw [hm (fun i => sign (x i))]
        rfl
      · rw [Fintype.card_congr e]
    · refine sum_nbij' (· ∘ e.symm) (· ∘ e) (by simp) (by simp)
        (fun x _ => by ext; simp) (fun x _ => by ext; simp) fun x _ => ?_
      rw [hm (fun i => jump (x i)), Fintype.prod_equiv e (fun i => weight p (x i))
        (fun i => weight p (x (e.symm i))) fun i => by simp]
      rfl

/-- Any upper bound for the ratios of the examples is at least the power of the base. -/
theorem base_least (hp : 0 ≤ p) (hle : p ≤ 1 / 8) (k : ℕ) {u : ℝ}
    (h : ∀ n, 0 < n → realSignMass (realCopies k n) 0 / realLazyMass p (realCopies k n) ≤ u) :
    base p ^ k ≤ u := by
  simp only [realCopies_ratio] at h
  have h₁ : (1 / (2 * (1 - 4*p + 6*p^2))) ^ k ≤ u := by
    have := h 2 two_pos
    rwa [(FiniteMath.WalkExtra.ones_two p).1, (FiniteMath.WalkExtra.ones_two p).2,
      FiniteMath.WalkExtra.pairMass, div_div] at this
  rcases max_choice (1 / (2 * (1 - 4*p + 6*p^2))) √(8*p) with hc | hc
  · rw [base, hc]; exact h₁
  · rw [base, hc]
    rcases hp.eq_or_lt with rfl | hp
    · refine le_trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ k) h₁
      norm_num
    · exact le_of_tendsto ((FiniteMath.WalkExtra.ones_limit hp (by linarith)).pow k)
        (eventually_atTop.mpr ⟨1, fun m hm => h (2 * m) (by omega)⟩)

end LazyWalk.Range
