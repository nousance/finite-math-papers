module

public import FiniteMath.FiniteLaw.JSSMaskBase

@[expose] public section

/-!
# Weighted independent rows

The row law need not be uniform. Graph choices in the union bound below
are counted using Smooth.pr, independently of how the rows are weighted.
-/

noncomputable section
namespace JSS
open Finset
open scoped BigOperators Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {μ wRow : X → ℝ} {m ℓ : ℕ}

/-- Product weight of a finite array of independent rows. -/
def rowProduct (wRow : X → ℝ) (x : I → X) : ℝ := ∏ i, wRow (x i)

omit [Fintype X] in
lemma rowProduct_pos (hpos : ∀ x, 0 < wRow x) (x : I → X) :
    0 < rowProduct wRow x :=
  prod_pos fun _ _ => hpos _

omit [Fintype X] in
lemma rowProduct_nonneg (hpos : ∀ x, 0 < wRow x) (x : I → X) :
    0 ≤ rowProduct wRow x :=
  (rowProduct_pos hpos x).le

/-- Product events factor exactly, including the case of an empty index set. -/
theorem hitMass_rowProduct [DecidableEq I] (wRow : X → ℝ) (H : I → X → Prop) :
    hitMass (rowProduct wRow) (fun x => ∀ i, H i (x i)) =
      ∏ i, hitMass wRow (H i) := by
  unfold hitMass rowProduct
  rw [Fintype.prod_sum (κ := fun _ : I => X) (fun i x => wRow x * flag (H i x))]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib]
  simp [flag, prod_boole]

lemma rowProduct_sum [DecidableEq I] (hsum : ∑ x, wRow x = 1) :
    (∑ x : I → X, rowProduct wRow x) = 1 := by
  unfold rowProduct
  rw [← Fintype.prod_sum (κ := fun _ : I => X) (fun _ x => wRow x)]
  simp [hsum]

/-- The finite union bound for a possibly unnormalized nonnegative mass. -/
theorem hitMass_union_le (h : ∀ x, 0 ≤ μ x) (E : Y → X → Prop) :
    hitMass μ (fun x => ∃ y, E y x) ≤ ∑ y, hitMass μ (E y) := by
  calc
    _ ≤ ∑ x, μ x * ∑ y, flag (E y x) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (h x)
      by_cases he : ∃ y, E y x
      · obtain ⟨y, hy⟩ := he
        have hl := single_le_sum (s := univ) (f := fun y => flag (E y x))
          (fun _ _ => Smooth.flag_nonneg _) (mem_univ y)
        simpa [flag, hy, show ∃ y, E y x from ⟨y, hy⟩] using hl
      · simp [flag, he]
    _ = _ := by
      simp_rw [mul_sum]
      exact sum_comm

/-- Count only those choices satisfying the graph predicate B. -/
theorem hitMass_choice_le (h : ∀ x, 0 ≤ μ x) (B : Y → Prop) (E : Y → X → Prop)
    {σ c : ℝ} (hB : pr B ≤ σ) (hc : 0 ≤ c)
    (hE : ∀ y, B y → hitMass μ (E y) ≤ c) :
    hitMass μ (fun x => ∃ y, B y ∧ E y x) ≤ Fintype.card Y * σ * c := by
  calc
    _ ≤ ∑ y, hitMass μ (fun x => B y ∧ E y x) :=
      hitMass_union_le h (fun y x => B y ∧ E y x)
    _ ≤ ∑ y, flag (B y) * c := by
      refine sum_le_sum fun y _ => ?_
      by_cases hy : B y
      · simpa [flag, hy] using hE y hy
      · simp [hitMass, flag, hy]
    _ = Fintype.card Y * pr B * c := by rw [← sum_mul, pr, Fintype.card_mul_expect]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)) hc

/-- A row restriction is free on indices outside the selected set. -/
theorem hitMass_selected_rows {u : ℝ} (hpos : ∀ x, 0 < wRow x)
    (hsum : ∑ x, wRow x = 1) (P : Fin m → Prop) [DecidablePred P]
    (H : Fin m → X → Prop) (hH : ∀ i, P i → hitMass wRow (H i) ≤ u) :
    hitMass (rowProduct wRow) (fun x => ∀ i, P i → H i (x i)) ≤
      u ^ (univ.filter P).card := by
  rw [hitMass_rowProduct wRow (fun i x => P i → H i x)]
  calc
    _ ≤ ∏ i, if P i then u else 1 := by
      apply prod_le_prod₀ (fun i _ => hitMass_nonneg (fun x => (hpos x).le) _)
      intro i _
      by_cases hi : P i
      · simpa [hi] using hH i hi
      · simp [hi, hitMass, flag, hsum]
    _ = _ := by rw [← prod_filter, prod_const]

/-- Skip exactly the ℓ prescribed positions. Only the other row bounds are needed. -/
theorem hitMass_skip_rows {u : ℝ} (hpos : ∀ x, 0 < wRow x)
    (hsum : ∑ x, wRow x = 1) (_hu : 0 ≤ u) (e : Fin ℓ ↪ Fin m)
    (H : Fin m → X → Prop) (hH : ∀ i, i ∉ Set.range e → hitMass wRow (H i) ≤ u) :
    hitMass (rowProduct wRow) (fun x => ∀ i, i ∉ Set.range e → H i (x i)) ≤
      u ^ (m - ℓ) := by
  have he : (univ.filter fun i => i ∉ Set.range e) = (univ.map e)ᶜ := by
    ext i
    simp [Set.mem_range, mem_map]
  have h := hitMass_selected_rows hpos hsum (fun i => i ∉ Set.range e) H hH
  rw [he, card_compl, card_map, card_univ, Fintype.card_fin, Fintype.card_fin] at h
  exact h

end JSS
