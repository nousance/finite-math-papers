module

public import FiniteMath.LazyWalkMerge.LazyMergeLaw

@[expose] public section

/-!
# Reduction to a minimal violation with small pair correlations

The row type and target stay fixed while the number of columns decreases.
Minimality therefore applies directly to the merged matrix, even if the
merge lowers the rank. Neither a full row rank condition nor a change of
target is needed.
-/

noncomputable section
namespace LazyWalk

open scoped Classical

variable {I N R : Type} [Fintype I] {p : ℝ} {A : Matrix N I ℚ} {b : N → ℚ}

/-- A strict violation of the repeated-pair comparison. -/
def ExactFailure (p : ℝ) (A : Matrix N I ℚ) (b : N → ℚ) : Prop :=
  lazyMass p A < (2 * mergeAlpha p) ^ A.rank * signMass A b

/-- Minimality in the number of columns alone, for this row type and target. -/
structure MergeMinimal (p : ℝ) (A : Matrix N I ℚ) (b : N → ℚ) : Prop where
  bad : ExactFailure p A b
  smaller : ∀ {J : Type} [Fintype J] (B : Matrix N J ℚ), Fintype.card J < Fintype.card I →
    (2 * mergeAlpha p) ^ B.rank * signMass B b ≤ lazyMass p B

/-- Choose a minimal violation without relabeling either the rows or the target. -/
theorem ExactFailure.minimal (h : ExactFailure p A b) :
    ∃ (J : Type) (_ : Fintype J) (B : Matrix N J ℚ),
      Fintype.card J ≤ Fintype.card I ∧ MergeMinimal p B b := by
  let fails (n : ℕ) := ∃ (J : Type) (_ : Fintype J) (B : Matrix N J ℚ),
    Fintype.card J = n ∧ ExactFailure p B b
  have hA : fails (Fintype.card I) := ⟨I, inferInstance, A, rfl, h⟩
  have ex : ∃ n, fails n := ⟨_, hA⟩
  obtain ⟨J, inst, B, hcard, hB⟩ := Nat.find_spec ex
  refine ⟨J, inst, B, hcard.le.trans (Nat.find_min' ex hA), hB, ?_⟩
  intro K instK C hc
  apply le_of_not_gt
  intro hC
  exact Nat.find_min ex (hc.trans_eq hcard) ⟨K, instK, C, rfl, hC⟩

theorem ExactFailure.mass_pos (h : ExactFailure p A b) (hp : 0 ≤ p) (hle : p ≤ 1 / 4) :
    0 < signMass A b := by
  have ha := mergeAlpha_pos p
  have hm := lt_of_le_of_lt (Merge.mass_nonneg hp hle A) h
  exact pos_of_mul_pos_right hm (by positivity)

variable [Fintype N]

/-- For a fixed relation, the merged fair mass multiplied by the lazy
cost must be strictly smaller than the original fair mass. -/
theorem MergeMinimal.combined_lt [Fintype R] (h : MergeMinimal p A b)
    (hp : 0 ≤ p) (hle : p ≤ 1 / 4) (e : Merge.Order I R) (same : Bool) :
    mergeAlpha p * signMass (Merge.combine A e (Merge.direction same)) b <
      signMass A b := by
  let B := Merge.combine A e (Merge.direction same)
  have ha := mergeAlpha_pos p
  have hm := h.bad.mass_pos hp hle
  have hc : Fintype.card (Option R) < Fintype.card I := by
    rw [Merge.card_formula e]
    exact Nat.lt_succ_self _
  have hlt : mergeAlpha p * ((2 * mergeAlpha p) ^ B.rank * signMass B b) <
      (2 * mergeAlpha p) ^ A.rank * signMass A b :=
    lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (h.smaller B hc) ha.le).trans
      (Merge.lazy_combine hp hle A e same)) h.bad
  rcases Merge.rank_cases A e (Merge.direction same) with he | hd
  · change B.rank = A.rank at he
    rw [he, mul_left_comm] at hlt
    exact (mul_lt_mul_iff_right₀ (by positivity)).mp hlt
  · change A.rank = B.rank + 1 at hd
    by_contra! hge
    have hb : 0 < signMass B b := pos_of_mul_pos_right (hm.trans_le hge) ha.le
    have hdouble : signMass B b = 2 * signMass A b :=
      Merge.double_of_drop A e same b (by change B.rank < _; omega) hb
    rw [hd, pow_succ, hdouble] at hlt
    exact (ne_of_lt hlt) (by ring)

/-- In the sign law conditional on reaching b, every two distinct
coordinates have a small absolute expected product. -/
theorem MergeMinimal.pair_bound (h : MergeMinimal p A b) (hp : 0 ≤ p)
    (hle : p ≤ 1 / 4) (i j : I) (hij : i ≠ j) :
    |condPair A b i j| < 1 / mergeAlpha p - 1 := by
  obtain ⟨R, inst, e, hi, hj⟩ := Merge.order_exists hij
  have hm := h.bad.mass_pos hp hle
  have ha := mergeAlpha_pos p
  have ht (same : Bool) :
      1 + (if same then (1 : ℝ) else -1) * condPair A b i j < 1 / mergeAlpha p := by
    have hc := h.combined_lt hp hle e same
    rw [Merge.signMass_condPair A e same b hm, hi, hj, ← mul_assoc] at hc
    rw [lt_div_iff₀ ha, mul_comm]
    exact (mul_lt_mul_iff_left₀ hm).mp (by simpa only [one_mul] using hc)
  have hpos := ht true
  have hneg := ht false
  simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul] at hpos hneg
  rw [abs_lt]
  constructor <;> linarith

/-- At zero the preceding comparison with base one half already suffices. -/
theorem ExactFailure.param_pos (h : ExactFailure p A b) (hp : 0 ≤ p) : 0 < p := by
  rcases hp.eq_or_lt with rfl | hpos
  · have hu := (upper_admits (p := 0) le_rfl (by norm_num) 0).2 A b (Nat.zero_le _)
    have ha := mergeAlpha_pos 0
    apply False.elim
    apply (not_le.mpr h)
    calc
      _ ≤ (2 * mergeAlpha 0) ^ A.rank * (upper 0 ^ A.rank * lazyMass 0 A) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by
        rw [← mul_assoc, ← mul_pow]
        norm_num [mergeAlpha, upper]
  · exact hpos

theorem ExactFailure.rank_pos (h : ExactFailure p A b) (hp : 0 ≤ p)
    (hle : p ≤ 1 / 32) : 0 < A.rank := by
  by_contra! hz
  have hr := Nat.eq_zero_of_le_zero hz
  have hu := (upper_admits hp hle 0).2 A b (Nat.zero_le _)
  exact (not_le.mpr h) (by simpa only [hr, pow_zero, one_mul] using hu)

/-- A rational numerical bound convenient for use in the final contradiction. -/
theorem mergeAlpha_gap (hle : p ≤ 1 / 128) :
    1 / mergeAlpha p - 1 < 33 / 1000 := by
  have ha : 31 / 32 ≤ mergeAlpha p := by
    unfold mergeAlpha
    nlinarith [sq_nonneg p]
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (mergeAlpha_pos p)]
  linarith

theorem mergeAlpha_lower_32 (hle : p ≤ 1 / 32) : 451 / 512 ≤ mergeAlpha p := by
  have h : 0 ≤ (1 / 32 - p) * (4 - 6 * (1 / 32 + p)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold mergeAlpha
  linarith

/-- The first bound is attained at the endpoint p = 1/32. -/
theorem mergeAlpha_gap_32 (hle : p ≤ 1 / 32) :
    1 / mergeAlpha p - 1 ≤ 61 / 451 ∧ 1 / mergeAlpha p - 1 < 14 / 100 := by
  have hu : 1 / mergeAlpha p - 1 ≤ 61 / 451 := by
    rw [sub_le_iff_le_add, div_le_iff₀ (mergeAlpha_pos p)]
    linarith [mergeAlpha_lower_32 hle]
  exact ⟨hu, hu.trans_lt (by norm_num)⟩

/-- Every failure in the small-step interval yields a minimal failure
with positive rank and a nonempty fiber, satisfying the strict pair bound.
The matrix selected here has at most as many columns as the initial one. -/
theorem ExactFailure.reduce_32 (h : ExactFailure p A b)
    (hp : 0 ≤ p) (hle : p ≤ 1 / 32) :
    0 < p ∧ ∃ (J : Type) (_ : Fintype J) (B : Matrix N J ℚ),
      Fintype.card J ≤ Fintype.card I ∧ MergeMinimal p B b ∧
      0 < B.rank ∧ 0 < signMass B b ∧
      ∀ i j : J, i ≠ j → |condPair B b i j| < 1 / mergeAlpha p - 1 := by
  obtain ⟨J, inst, B, hc, hB⟩ := h.minimal
  exact ⟨h.param_pos hp, J, inst, B, hc, hB,
    hB.bad.rank_pos hp hle, hB.bad.mass_pos hp (by linarith),
    hB.pair_bound hp (by linarith)⟩

/-- The same reduction restricted to the smaller interval. -/
theorem ExactFailure.reduce (h : ExactFailure p A b)
    (hp : 0 ≤ p) (hle : p ≤ 1 / 128) :
    0 < p ∧ ∃ (J : Type) (_ : Fintype J) (B : Matrix N J ℚ),
      Fintype.card J ≤ Fintype.card I ∧ MergeMinimal p B b ∧
      0 < B.rank ∧ 0 < signMass B b ∧
      ∀ i j : J, i ≠ j → |condPair B b i j| < 1 / mergeAlpha p - 1 :=
  h.reduce_32 hp (by linarith)

/-- Reduction with any available upper bound on the correlation threshold. -/
theorem exact_of_pair_threshold {δ : ℝ} (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (hδ : 1 / mergeAlpha p - 1 ≤ δ) (b : N → ℚ)
    (small : 0 < p → ∀ {J : Type} [Fintype J] (B : Matrix N J ℚ),
      0 < B.rank → 0 < signMass B b →
      (∀ i j : J, i ≠ j → |condPair B b i j| < δ) →
      (2 * mergeAlpha p) ^ B.rank * signMass B b ≤ lazyMass p B)
    (A : Matrix N I ℚ) :
    (2 * mergeAlpha p) ^ A.rank * signMass A b ≤ lazyMass p A := by
  apply le_of_not_gt
  intro h
  obtain ⟨hp', J, inst, B, _, hB, hr, hm, hc⟩ := ExactFailure.reduce_32 h hp hle
  exact (not_le.mpr hB.bad) (small hp' B hr hm fun i j hij => (hc i j hij).trans_le hδ)

/-- It suffices to establish the exact inequality on positive-rank
systems whose conditional pair products are all below 0.033 in magnitude. -/
theorem exact_of_small_pairs (hp : 0 ≤ p) (hle : p ≤ 1 / 128)
    (b : N → ℚ)
    (small : 0 < p → ∀ {J : Type} [Fintype J] (B : Matrix N J ℚ),
      0 < B.rank → 0 < signMass B b →
      (∀ i j : J, i ≠ j → |condPair B b i j| < 33 / 1000) →
      (2 * mergeAlpha p) ^ B.rank * signMass B b ≤ lazyMass p B)
    (A : Matrix N I ℚ) :
    (2 * mergeAlpha p) ^ A.rank * signMass A b ≤ lazyMass p A :=
  exact_of_pair_threshold hp (by linarith) (mergeAlpha_gap hle).le b small A

/-- At the larger endpoint the sufficient pair bound is 0.14. -/
theorem exact_of_small_pairs_32 (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (b : N → ℚ)
    (small : 0 < p → ∀ {J : Type} [Fintype J] (B : Matrix N J ℚ),
      0 < B.rank → 0 < signMass B b →
      (∀ i j : J, i ≠ j → |condPair B b i j| < 14 / 100) →
      (2 * mergeAlpha p) ^ B.rank * signMass B b ≤ lazyMass p B)
    (A : Matrix N I ℚ) :
    (2 * mergeAlpha p) ^ A.rank * signMass A b ≤ lazyMass p A :=
  exact_of_pair_threshold hp hle (mergeAlpha_gap_32 hle).2.le b small A

/-- Structural input for the reverse weak comparison at positive rank.
The reduction below requires this assertion for positive p only. -/
def HasLargePair (p : ℝ) (b : N → ℚ) : Prop :=
  ∀ {J : Type} [Fintype J] (B : Matrix N J ℚ), 0 < B.rank → 0 < signMass B b →
    lazyMass p B ≤ (2 * mergeAlpha p) ^ B.rank * signMass B b →
    ∃ i j : J, i ≠ j ∧ 14 / 100 < |condPair B b i j|

/-- A large pair in every system satisfying the reverse comparison suffices. -/
theorem exact_of_large_pair (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (b : N → ℚ) (large : 0 < p → HasLargePair p b) (A : Matrix N I ℚ) :
    (2 * mergeAlpha p) ^ A.rank * signMass A b ≤ lazyMass p A := by
  apply exact_of_small_pairs_32 hp hle b _ A
  intro hp' J inst B hr hm hc
  apply le_of_not_gt
  intro h
  obtain ⟨i, j, hij, hbig⟩ := large hp' B hr hm h.le
  exact (not_lt.mpr (hc i j hij).le) hbig

/-- Given the structural input in every finite dimension, the repeated-pair
lower example attains the optimum above every finite minimum rank. -/
theorem optimal_eq_of_large_pair (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (large : 0 < p → ∀ {N : Type} [Fintype N] (b : N → ℚ), HasLargePair p b)
    (k₀ : ℕ) : optimal p k₀ = 1 / (2 * mergeAlpha p) := by
  have ha := mergeAlpha_pos p
  refine le_antisymm ((optimal_isLeast hp hle k₀).2 ⟨by positivity, ?_⟩)
    (optimal_bounds hp hle k₀).1
  intro I N instI instN A b _
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
  exact exact_of_large_pair hp hle b (fun hp' => large hp' b) A

end LazyWalk
