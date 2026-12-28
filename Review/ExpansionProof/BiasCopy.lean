module

public import Review.ExpansionProof.BiasAverage
public import Review.ExpansionProof.GainOrientation

@[expose] public section

/-!
# Bias averages of actual powers for copies and maximal-gain extensions

The entry law is fixed while the equations are reoriented. The uniform
bound survives summation over every relative orientation and, for the
marked family, every allowed direction.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Expansion Finset Filter Real
open scoped Classical

variable {m k S : ℕ} (C : SignedCopy m k)

private theorem reorient_active (x : C.Orientations) :
    active (C.reorient x).space = active C.space := by
  ext i
  rw [active_copy_iff, active_copy_iff]
  rfl

private theorem reorient_fair (x : C.Orientations) :
    fair (C.reorient x).space = fair C.space := by
  rw [fair, fair, card, card]

private theorem copy_fair_pos : 0 < fair C.space := by
  rw [fair, card]
  positivity

/-- Uniform bounds for the product of the binomial factors on the blocks. -/
theorem block_product_bounds (hs : (active C.space).card ≤ S)
    {ξ T : ℝ} (hξ : 0 ≤ ξ) (hT : ξ ≤ T) :
    exp (-(4 * (S : ℝ)^2 * T)) ≤ ∏ b, blockFactor (C.size b) ξ ∧
    (∏ b, blockFactor (C.size b) ξ) ≤ exp (4 * (S : ℝ)^2 * T) := by
  have hi : (univ : Finset C.Orientations).Nonempty := by
    rw [← card_pos, card_univ, C.card_orientations]
    positivity
  have h := bias_average_bounds hi (fun x => (C.reorient x).space)
    (S := S) (fun x _ => by rwa [C.reorient_active]) hξ hT
  rwa [card_univ, C.orientation_average] at h

/-- The average of the actual copy masses to the nth power, with a relative
error tending uniformly to zero. -/
theorem copy_power_average_uniform (S : ℕ) (T L ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → (n : ℝ) * ρ ≤ L * log n → (n : ℝ) * δ^2 ≤ T →
      ∀ {m k : ℕ} (C : SignedCopy m k), (active C.space).card ≤ S →
      let Y := fair C.space ^ n * exp (-(↑(active C.space).card : ℝ) * (n * ρ)) *
        ∏ b, blockFactor (C.size b) (n * δ^2)
      |(∑ x : C.Orientations, actual ρ (pos ρ δ) (neg ρ δ) (C.reorient x).space ^ n) /
          (Fintype.card C.Orientations : ℝ) - Y| ≤ ε * Y := by
  filter_upwards [bias_family_uniform S T L ε hε] with n hn
  intro ρ δ hr hr' hd m k C hs
  have h := hn ρ δ hr hr' hd (univ : Finset C.Orientations) (fun x => (C.reorient x).space)
    (g := 0) hs C.copy_fair_pos
    (fun x _ => ⟨C.reorient_fair x, congrArg Finset.card (C.reorient_active x),
      (C.reorient x).copy_gain⟩)
  have h' := Bias.div_error h (Nat.cast_nonneg (Fintype.card C.Orientations))
  dsimp only at h' ⊢
  rw [zero_sub, mul_div_assoc, C.orientation_average] at h'
  exact h'

/-- For each relative orientation sum over the gain-two directions. The
same block product occurs, multiplied by the number of directions. -/
theorem marked_power_average_uniform (S : ℕ) (T L ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → (n : ℝ) * ρ ≤ L * log n → (n : ℝ) * δ^2 ≤ T →
      ∀ {m k : ℕ} (C : SignedCopy m k), (active C.space).card ≤ S →
      let Y := fair C.space ^ n * exp ((2 - (active C.space).card) * (n * ρ)) *
        ((Marked.directions C.size : ℝ) * ∏ b, blockFactor (C.size b) (n * δ^2))
      |(∑ x : C.Orientations, ∑ V ∈ (C.reorient x).extra with gain V = 2,
          actual ρ (pos ρ δ) (neg ρ δ) V ^ n) /
          (Fintype.card C.Orientations : ℝ) - Y| ≤ ε * Y := by
  filter_upwards [bias_family_uniform S T L ε hε] with n hn
  intro ρ δ hr hr' hd m k C hs
  let A := fair C.space ^ n * exp ((2 - (active C.space).card) * (n * ρ))
  let I := fun x => (C.reorient x).extra.filter fun V => gain V = 2
  let X := fun x => ∑ V ∈ I x, actual ρ (pos ρ δ) (neg ρ δ) V ^ n
  let Y := fun x => A * ∑ V ∈ I x, exp (sigma V * (n * δ^2))
  have h : ∀ x ∈ univ, |X x - Y x| ≤ ε * Y x := by
    intro x _
    apply hn ρ δ hr hr' hd (I x) id (g := 2) hs C.copy_fair_pos
    intro V hv
    obtain ⟨he, hg⟩ := mem_filter.mp hv
    exact ⟨((C.reorient x).extra_fair he).trans (C.reorient_fair x),
      congrArg Finset.card (((C.reorient x).extra_active he).trans (C.reorient_active x)), hg⟩
  have h' := Bias.div_error (Bias.sum_error _ X Y h) (Nat.cast_nonneg (Fintype.card C.Orientations))
  dsimp only [Y, I] at h'
  rw [← mul_sum, mul_div_assoc, C.marked_orientation_average] at h'
  exact h'

end FiniteMath.Boundary.Core.SignedCopy
end
