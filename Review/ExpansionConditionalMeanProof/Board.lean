module

public import Review.ExpansionConditionalMeanProof.Space

@[expose] public section

/-!
# The value of a matrix with a unique witness

At the exact deficiency a witness is the column span. If the witness is unique, the span
on the other side of a square has a score below c. So the value is the score of the
witness.
-/

noncomputable section
namespace FiniteMath.WalkMean

open Finset Module
open scoped Classical Matrix
open FiniteMath.Boundary.Verification

variable {m n k : ℕ} {p : ℝ}

abbrev Board (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

theorem family_eq (m k : ℕ) : Conditioning.family m k = Equality.maximizers m k := by
  unfold Conditioning.family Equality.maximizers
  refine filter_congr fun V _ => and_congr_right fun hd => ?_
  rw [Equality.fair, div_eq_iff (by positivity)]
  have h2 : (1/2:ℝ)^k * 2^m = 2^(finrank ℝ V) := by
    conv_lhs => rw [← hd, pow_add]
    rw [mul_left_comm, ← mul_pow]; norm_num
  rw [h2]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

def columnSpan (X : Board m n) : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range X.col)

def value (p : ℝ) (X : Board m n) : ℝ :=
  if m = n then max (score p (columnSpan X)) (score p (columnSpan Xᵀ)) else score p (columnSpan X)

theorem value_bounds (hp : 0 < p) (hle : p ≤ 1/32) (X : Board m n) :
    0 ≤ value p X ∧ value p X ≤ 1 := by
  unfold value
  split
  · exact ⟨(score_nonneg hp hle _).trans (le_max_left _ _),
      max_le (score_le_one hp hle _) (score_le_one hp hle _)⟩
  · exact ⟨score_nonneg hp hle _, score_le_one hp hle _⟩

theorem columnSpan_dim (X : Board m n) : finrank ℝ (columnSpan X) = X.rank :=
  X.finrank_span_range_col

theorem mem_columnSpan (X : Board m n) (j : Fin n) : (fun i => X i j) ∈ columnSpan X :=
  Submodule.subset_span ⟨j, rfl⟩

theorem witness_eq {V : Submodule ℝ (Fin m → ℝ)} (hV : V ∈ Conditioning.family m k) {X : Board m n}
    (hr : X.rank + k = m) (h : ∀ j, (fun i => X i j) ∈ V) : columnSpan X = V := by
  have hd := (mem_filter.mp hV).2.1
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact h j
  · rw [columnSpan_dim]; omega

/-- Without a witness on its side a span has a score below c. -/
theorem no_witness (hp : 0 < p) (hle : p ≤ 1/32) {X : Board m n} (hr : X.rank + k = m)
    (h : Conditioning.rowCount (Conditioning.family m k) X = 0) :
    score p (columnSpan X) < WalkNext.pinScore p := by
  by_contra! hs
  have hmem := maximal_of_score hp hle _ hs
  rw [columnSpan_dim, show m - X.rank = k by omega, ← family_eq] at hmem
  have := card_eq_zero.mp h
  have h2 : columnSpan X ∈ (∅ : Finset (Submodule ℝ (Fin m → ℝ))) := by
    rw [← this]
    exact mem_filter.mpr ⟨hmem, mem_columnSpan X⟩
  exact notMem_empty _ h2

theorem rowCount_mono {F F' : Finset (Submodule ℝ (Fin m → ℝ))} (h : F ⊆ F') (X : Board m n) :
    Conditioning.rowCount F X ≤ Conditioning.rowCount F' X :=
  card_le_card (filter_subset_filter _ h)

theorem value_selected (hp : 0 < p) (hle : p ≤ 1/32) {X : Board m n}
    {F : Finset (Submodule ℝ (Fin m → ℝ))} {G : Finset (Submodule ℝ (Fin n → ℝ))}
    (hF : F ⊆ Conditioning.family m k) (hG : G ⊆ Conditioning.colFamily m n k) {s : ℝ}
    (hs : ∀ V ∈ F, score p V = s) (hs' : ∀ V ∈ G, score p V = s)
    (hsc : WalkNext.pinScore p ≤ s) (h : Conditioning.selected k F G X) : value p X = s := by
  obtain ⟨hr, hfull, hsel⟩ := h
  have hr : X.rank + k = m := by simpa [Conditioning.rankTest] using hr
  have h1 := rowCount_mono hF X
  have h2 := rowCount_mono hG Xᵀ
  unfold Conditioning.count at hfull hsel
  rcases show Conditioning.rowCount F X = 1 ∨ Conditioning.rowCount G Xᵀ = 1 by omega with hc | hc
  · obtain ⟨V, hV⟩ := card_pos.mp (show 0 < _ from hc ▸ Nat.one_pos)
    obtain ⟨hVF, hVX⟩ := mem_filter.mp hV
    have hspan := witness_eq (hF hVF) hr hVX
    unfold value
    split
    · next hmn =>
      subst hmn
      have h0 : Conditioning.rowCount (Conditioning.family m k) Xᵀ = 0 := by
        have h3 : Conditioning.colFamily m m k = Conditioning.family m k := ite_eq_left rfl
        rw [h3] at hfull
        omega
      have hlow := no_witness hp hle (X := Xᵀ) (by rw [Matrix.rank_transpose]; exact hr) h0
      rw [hspan, hs V hVF]
      exact max_eq_left (hlow.le.trans hsc)
    · rw [hspan, hs V hVF]
  · obtain ⟨V, hV⟩ := card_pos.mp (show 0 < _ from hc ▸ Nat.one_pos)
    obtain ⟨hVG, hVX⟩ := mem_filter.mp hV
    have hVc := hG hVG
    unfold Conditioning.colFamily at hVc
    split at hVc
    · next hmn =>
      subst hmn
      have hspan := witness_eq hVc (X := Xᵀ) (by rw [Matrix.rank_transpose]; exact hr) hVX
      have h0 : Conditioning.rowCount (Conditioning.family m k) X = 0 := by omega
      have hlow := no_witness hp hle hr h0
      unfold value
      rw [ite_eq_left rfl, hspan, hs' V hVG]
      exact max_eq_right (hlow.le.trans hsc)
    · exact absurd hVc (notMem_empty V)

/-! ### Conditional means -/

/-- The sum of a function over the arrays in the conditioning event. -/
def sumOn (point : Bool) (k m n : ℕ) (g : Board m n → ℝ) : ℝ :=
  ∑ x : Fin m → Fin n → Bool, if Conditioning.rankTest point k (Conditioning.matrix x)
    then g (Conditioning.matrix x) else 0

def mean (point : Bool) (p : ℝ) (k m n : ℕ) : ℝ :=
  sumOn point k m n (fun X => 1 - value p X) / sumOn point k m n fun _ => 1

theorem conditional_over (point : Bool) (k m n : ℕ) (E : Board m n → Prop) :
    Conditioning.conditional point k E =
      sumOn point k m n (fun X => if E X then 1 else 0) / sumOn point k m n fun _ => 1 := by
  have h2 : (2:ℝ)^(m*n) ≠ 0 := by positivity
  rw [Conditioning.conditional, Conditioning.probability, Conditioning.probability,
    div_div_div_cancel_right₀ h2, card_filter, card_filter]
  push_cast
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases h : Conditioning.rankTest point k (Conditioning.matrix x)
  · simp only [h, true_and, ite_true]
  · simp only [h, false_and, ite_false]

theorem over_pos (point : Bool) (k m n : ℕ) (hk : k < m) (hmn : m ≤ n) :
    0 < sumOn point k m n fun _ => 1 := by
  have h := Conditioning.positive point m n k hk (by omega)
  rw [Conditioning.probability, card_filter] at h
  push_cast at h
  exact (div_pos_iff_of_pos_right (by positivity)).mp h

theorem over_mono {point : Bool} {g g' : Board m n → ℝ} (h : ∀ X, g X ≤ g' X) :
    sumOn point k m n g ≤ sumOn point k m n g' :=
  sum_le_sum fun x _ => by split; exacts [h _, le_rfl]

theorem over_linear (point : Bool) (a b c : ℝ) (E E' : Board m n → ℝ) :
    sumOn point k m n (fun X => a * E X + (b + c * E' X)) =
      a * sumOn point k m n E + (b * sumOn point k m n (fun _ => 1) + c * sumOn point k m n E') := by
  simp only [sumOn, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split <;> ring

/-- The mean between the shares of two selections with constant scores. -/
theorem mean_between (hp : 0 < p) (hle : p ≤ 1/32) (point : Bool) (hk : k < m) (hmn : m ≤ n)
    {F F' : Finset (Submodule ℝ (Fin m → ℝ))} {G G' : Finset (Submodule ℝ (Fin n → ℝ))}
    (hF : F ⊆ Conditioning.family m k) (hG : G ⊆ Conditioning.colFamily m n k)
    (hF' : F' ⊆ Conditioning.family m k) (hG' : G' ⊆ Conditioning.colFamily m n k)
    (hFF : Disjoint F F') (hGG : Disjoint G G') {t : ℝ} (ht : WalkNext.pinScore p ≤ t)
    (h1 : ∀ V ∈ F, score p V = 1) (h1' : ∀ V ∈ G, score p V = 1)
    (h2 : ∀ V ∈ F', score p V = t) (h2' : ∀ V ∈ G', score p V = t) :
    (1 - t) * Conditioning.conditional point k (Conditioning.selected k F' G') ≤ mean point p k m n ∧
    mean point p k m n ≤
      (1 - t) * Conditioning.conditional point k (Conditioning.selected k F' G') +
      (1 - Conditioning.conditional point k (Conditioning.selected k F G) -
        Conditioning.conditional point k (Conditioning.selected k F' G')) := by
  have hD := over_pos point k m n hk hmn
  have hc1 := (WalkNext.pinScore_bounds hp hle).2.le
  rw [conditional_over, conditional_over, mean]
  constructor
  · rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hD.le
    have h := over_linear (k := k) point (1 - t) 0 0
      (fun X : Board m n => if Conditioning.selected k F' G' X then 1 else 0) fun _ => 0
    simp only [zero_mul, add_zero] at h
    rw [← h]
    refine over_mono fun X => ?_
    split
    · next hs => rw [value_selected hp hle hF' hG' h2 h2' ht hs, mul_one]
    · rw [mul_zero]; linarith [(value_bounds hp hle X).2]
  · rw [div_le_iff₀ hD]
    have hdist : ((1 - t) * (sumOn point k m n (fun X => if Conditioning.selected k F' G' X then 1 else 0) /
          sumOn point k m n fun _ => 1) +
        (1 - (sumOn point k m n (fun X => if Conditioning.selected k F G X then 1 else 0) /
          sumOn point k m n fun _ => 1) -
          (sumOn point k m n (fun X => if Conditioning.selected k F' G' X then 1 else 0) /
            sumOn point k m n fun _ => 1))) * (sumOn point k m n fun _ => 1) =
        (-t) * sumOn point k m n (fun X => if Conditioning.selected k F' G' X then 1 else 0) +
          (1 * sumOn point k m n (fun _ => 1) +
            (-1) * sumOn point k m n (fun X => if Conditioning.selected k F G X then 1 else 0)) := by
      field_simp; ring
    rw [hdist, ← over_linear]
    refine over_mono fun X => ?_
    by_cases hs' : Conditioning.selected k F' G' X
    · have hs : ¬ Conditioning.selected k F G X := by
        intro hs
        have e1 := hs.2.2
        have e2 := hs'.2.2
        have e3 := hs.2.1
        unfold Conditioning.count at e1 e2 e3
        have a1 : Conditioning.rowCount F X + Conditioning.rowCount F' X ≤
            Conditioning.rowCount (Conditioning.family m k) X := by
          unfold Conditioning.rowCount
          rw [← card_union_of_disjoint (disjoint_filter_filter hFF), ← filter_union]
          exact card_le_card (filter_subset_filter _ (union_subset hF hF'))
        have a2 : Conditioning.rowCount G Xᵀ + Conditioning.rowCount G' Xᵀ ≤
            Conditioning.rowCount (Conditioning.colFamily m n k) Xᵀ := by
          unfold Conditioning.rowCount
          rw [← card_union_of_disjoint (disjoint_filter_filter hGG), ← filter_union]
          exact card_le_card (filter_subset_filter _ (union_subset hG hG'))
        omega
      simp only [hs, hs', ite_true, ite_false]
      rw [value_selected hp hle hF' hG' h2 h2' ht hs']
      linarith
    · by_cases hs : Conditioning.selected k F G X
      · simp only [hs, hs', ite_true, ite_false]
        rw [value_selected hp hle hF hG h1 h1' hc1 hs]
        linarith
      · simp only [hs, hs', ite_false]
        linarith [(value_bounds hp hle X).1]

end FiniteMath.WalkMean
