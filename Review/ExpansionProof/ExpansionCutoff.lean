module

public import Review.ExpansionProof.ExpansionAt
public import Review.ExpansionProof.ExpansionIdeal

@[expose] public section

/-! # Raising the finite cutoff while retaining a strict error bound -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset Filter
open scoped Classical

variable {D : Bool} {T B C θ γ ρ δ : ℝ} {h H a b t : ℕ}

theorem Z_difference_rate (hh : h ≤ H) (a b k : ℕ) (T : ℝ) (D : Bool) :
    StrictRate D ((1/2)^h) T (fun t ρ δ =>
      |Z D ((1/2)^H) (t+a) k (t+b) ρ (pos ρ δ) (neg ρ δ) -
       Z D ((1/2)^h) (t+a) k (t+b) ρ (pos ρ δ) (neg ρ δ)|) := by
  let B := (1/2:ℝ)^H
  let C := (1/2:ℝ)^h
  have hBC : B ≤ C := pow_le_pow_of_le_one (by norm_num) (by norm_num) hh
  obtain ⟨S, hS⟩ := exists_active_bound H
  obtain ⟨c, ε, hc, hcC, hε, hgap⟩ := actual_gap C (by unfold C; positivity) S
  have hc₁ : c ≤ 1 := hcC.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  refine StrictRate.of_poly (polynomial_discrepancy D H a k) hc hcC hε ?_
  refine Eventually.of_forall fun t ρ δ hρ hρε hδ hp hn _ _ => ?_
  rw [Z_at_cutoff hBC, Z, ← sum_sub_distrib, discrepancy, add_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    (le_add_of_nonneg_left (by positivity)))
  intro i _
  by_cases hi : C ≤ fair (space i)
  · rw [ite_eq_left hi, sub_self, abs_zero]
    positivity
  · rw [ite_eq_right hi, sub_zero, abs_mul, abs_pow, abs_of_nonneg (Strips.mass_nonneg hρ hp hn _)]
    have hx := hgap (space i) (hS _ _ (space_listed i).2.2) (lt_of_not_ge hi) ρ δ hρ hρε hδ
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (Strips.mass_nonneg hρ hp hn _) hx _).trans
        (pow_le_pow_of_le_one hc.le hc₁ (Nat.le_add_right _ _))) (abs_nonneg _)

theorem sides_difference_rate (hh : h ≤ H) (a b k l : ℕ) (T : ℝ) (D : Bool) :
    StrictRate D ((1/2)^h) T (fun t ρ δ =>
      |sides D ((1/2)^H) (t+a) (t+b) k l ρ δ - sides D ((1/2)^h) (t+a) (t+b) k l ρ δ|) := by
  refine ((Z_difference_rate hh a b k T D).add (Z_difference_rate hh b a l T D)).mono ?_
  intro t _ ρ δ _ _ _ _
  rw [sides, sides, add_sub_add_comm]
  exact abs_add_le _ _

theorem StrictRate.shift {f : ℕ → ℝ → ℝ → ℝ} (hf : StrictRate D B T f) (b : ℕ) :
    ∃ γ η : ℝ, 0 < γ ∧ γ < B ∧ 0 < η ∧
      ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ η → (t:ℝ)*δ^2 ≤ T →
        (D = true ∨ ρ = 0) → f t ρ δ ≤ γ^(t+b) := by
  obtain ⟨c, η, hc, hcB, hη, h⟩ := hf
  obtain ⟨γ, hγ, hγB⟩ := exists_between hcB
  have hγ₀ := hc.trans hγ
  refine ⟨γ, η, hγ₀, hγB, hη, ?_⟩
  filter_upwards [h, Square.eventually_poly_mul_pow hc.le hγ (1/γ^b) 0]
    with t ht he ρ δ hρ hρη hδ hD
  rw [pow_zero, mul_one, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (pow_pos hγ₀ _), ← pow_add] at he
  exact (ht ρ δ hρ hρη hδ hD).trans he.le

private theorem formulasAt_change (hf : formulasAt D B a b t ρ δ θ)
    (he : θ^(t+b) + (|sides D B (t+a) (t+b) a b ρ δ - sides D C (t+a) (t+b) a b ρ δ| +
      |sides D B (t+a) (t+b) (a+1) (b+1) ρ δ - sides D C (t+a) (t+b) (a+1) (b+1) ρ δ|)
      ≤ γ^(t+b)) : formulasAt D C a b t ρ δ γ := by
  have hsub (p q x y : ℝ) : |(p-q) - (x-y)| ≤ |p-x| + |q-y| := by
    rw [show (p-q) - (x-y) = (p-x) - (q-y) by ring]
    exact abs_sub _ _
  constructor
  · exact (abs_sub_le _ _ _).trans
      ((add_le_add hf.1 (le_add_of_nonneg_right (abs_nonneg _))).trans he)
  · exact (abs_sub_le _ _ _).trans ((add_le_add hf.2 (hsub _ _ _ _)).trans he)

/-- A larger cutoff can be imposed on a proved expansion. Only the terms
below it are discarded, and the remaining weights are unchanged. -/
theorem raised_cutoff (hexp : FiniteExpansion) (a b h : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hh : h ≤ a+b-1) (T : ℝ) (D : Bool) :
    ∃ θ ρ₀ : ℝ, 0 < θ ∧ θ < (1/2:ℝ)^h ∧ 0 < ρ₀ ∧
      ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (t:ℝ)*δ^2 ≤ T →
        (D = true ∨ ρ = 0) → formulasAt D ((1/2:ℝ)^h) a b t ρ δ θ := by
  obtain ⟨c, ε, hc, hcB, hε, he⟩ := hexp a b ha hb T D
  have hc' := hcB.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh)
  have hc₁ := hc'.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hr : StrictRate D ((1/2)^h) T (fun t _ _ => c^(t+b)) := by
    refine ⟨c, ε, hc, hc', hε, Eventually.of_forall fun t _ _ _ _ _ _ => ?_⟩
    exact pow_le_pow_of_le_one hc.le hc₁ (Nat.le_add_right _ _)
  have h₀ := sides_difference_rate hh a b a b T D
  have h₁ := sides_difference_rate hh a b (a+1) (b+1) T D
  obtain ⟨θ, η, hθ, hθB, hη, hr'⟩ := (hr.add (h₀.add h₁)).shift b
  refine ⟨θ, min ε η, hθ, hθB, lt_min hε hη, ?_⟩
  filter_upwards [he, hr'] with t ht ht' ρ δ hρ hρ' hδ hD
  obtain ⟨hρε, hρη⟩ := le_min_iff.mp hρ'
  exact formulasAt_change (B := (1/2:ℝ)^(a+b-1)) (ht ρ δ hρ hρε hδ hD)
    (ht' ρ δ hρ hρη hδ hD)

end FiniteMath.Boundary.Expansion
end
