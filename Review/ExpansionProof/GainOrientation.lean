module

public import Review.ExpansionProof.GainOrientationBlock
public import Review.ExpansionProof.GainCount

@[expose] public section

/-!
# Product of the orientation factors for copies and maximal directions

A positive representative on each block identifies each orientation
exactly once. The signed copy space and all its extra spaces have the
same accepted signs and conditional pair sum. In the marked family the
number of extra spaces of gain two also depends only on block sizes.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Function Finset Expansion
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k)

abbrev Orientations := {x : Fin m → Bool // ∀ b, x (C.rep b) = true}

def reorient (x : C.Orientations) : SignedCopy m k :=
  { C with orient := x.val, orient_rep := x.property }

theorem reorient_injective : Injective fun x : C.Orientations => (C.reorient x).space := by
  intro x y he
  dsimp only at he
  let z := (C.reorient x).lift (fun _ => 1)
  have hz : z ∈ (C.reorient y).space := he ▸ (show z ∈ (C.reorient x).space from ⟨_, rfl⟩)
  apply Subtype.ext
  funext i
  have hi := (C.reorient y).mem_iff.mp hz i
  change (C.reorient x).lift (fun _ => 1) i =
    sign (y.val i) * (C.reorient x).lift (fun _ => 1) ((C.reorient x).rep (C.block i)) at hi
  rw [lift_rep, lift_apply, mul_one, mul_one] at hi
  exact FiniteMath.Review.ExpansionGeometry.sign_injective hi

def representative (b : Fin k) : C.Block b := ⟨C.rep b, C.block_rep b⟩

def orientationEquiv : C.Orientations ≃ ((b : Fin k) → Orientation.Fixed (C.representative b)) where
  toFun x b := ⟨fun i => x.val i.val, x.property b⟩
  invFun p := ⟨fun i => (p (C.block i)).val ⟨i, rfl⟩, fun b => by
    have h (i : Fin m) (hi : C.block i = b) :
        (p (C.block i)).val ⟨i, rfl⟩ = (p b).val ⟨i, hi⟩ := by subst b; rfl
    refine (h _ (C.block_rep b)).trans ?_
    exact (p b).property⟩
  left_inv _ := rfl
  right_inv p := by
    funext b
    apply Subtype.ext
    funext i
    rcases i with ⟨i, rfl⟩
    rfl

theorem card_orientations : Fintype.card C.Orientations = 2^(m-k) := by
  have hmk : k ≤ m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective C.rep
      (Function.LeftInverse.injective C.block_rep)
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^k)
  rw [← pow_add, Nat.add_sub_of_le hmk, Fintype.card_congr C.orientationEquiv, Fintype.card_pi]
  have hk : 2^k = ∏ _ : Fin k, (2:ℕ) := by simp
  rw [hk, ← prod_mul_distrib]
  simp_rw [Orientation.card_fixed]
  rw [prod_pow_eq_pow_sum]
  exact congrArg (fun n => 2^n) (Sixth.Triples.sum_size C)

theorem orientation_weight (x : C.Orientations) (ξ : ℝ) :
    Real.exp (sigma (C.reorient x).space * ξ) =
      ∏ b, Orientation.weight ξ (C.orientationEquiv x b).val := by
  rw [(C.reorient x).copy_sigma, mul_right_comm (2 : ℝ), mul_sum, Real.exp_sum]
  refine prod_congr rfl fun b _ => ?_
  have he : ∑ i ∈ C.labels b, sign (x.val i) =
      ∑ i : C.Block b, sign (x.val i.val) :=
    sum_subtype (C.labels b) (fun _ => C.mem_labels) _
  change Real.exp (2 * ξ * ((∑ i ∈ C.labels b, sign (x.val i))^2 - (C.size b : ℝ))) = _
  rw [he]
  rfl

/-- Average over all 2^(m-k) relative orientations. -/
theorem orientation_average (ξ : ℝ) :
    (∑ x : C.Orientations, Real.exp (sigma (C.reorient x).space * ξ)) /
      (Fintype.card C.Orientations : ℝ) = ∏ b, blockFactor (C.size b) ξ := by
  let f := fun b (x : Orientation.Fixed (C.representative b)) => Orientation.weight ξ x.val
  have hsum : (∑ x : C.Orientations, Real.exp (sigma (C.reorient x).space * ξ)) =
      ∏ b, ∑ y, f b y := by
    rw [Fintype.prod_sum]
    exact Fintype.sum_equiv C.orientationEquiv _ _ fun x => C.orientation_weight x ξ
  rw [hsum, Fintype.card_congr C.orientationEquiv, Fintype.card_pi, Nat.cast_prod,
    ← prod_div_distrib]
  exact prod_congr rfl fun b _ => Orientation.fixed_sign (C.representative b) ξ

/-- The sum of exponentiated biases over all gain-two directions,
averaged over their parent orientations. -/
theorem marked_orientation_average (ξ : ℝ) :
    (∑ x : C.Orientations, ∑ V ∈ (C.reorient x).extra with gain V = 2,
        Real.exp (sigma V * ξ)) / (Fintype.card C.Orientations : ℝ) =
      (Marked.directions C.size : ℝ) * ∏ b, blockFactor (C.size b) ξ := by
  rw [← C.orientation_average, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have he (V) (hV : V ∈ (C.reorient x).extra.filter (fun V => gain V = 2)) :
      Real.exp (sigma V * ξ) = Real.exp (sigma (C.reorient x).space * ξ) := by
    rw [(C.reorient x).extra_sigma (mem_filter.mp hV).1, (C.reorient x).copy_sigma]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, (C.reorient x).card_maximal]
  rfl

end FiniteMath.Boundary.Core.SignedCopy
end
