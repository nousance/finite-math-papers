module

public import Review.ExpansionProof.MaskDefs

@[expose] public section

/-!
# Disintegration over the visibility mask

The finite sums below do not divide by the probability of a mask. In particular
the identities include the case of fair signs on a deterministic support.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

variable {m l : ℕ}

/-- A representation of a one-entry law by two independent choices lifts
coordinatewise to any finite product. -/
theorem lift_mask_weights {I A B C : Type} [Fintype I] [DecidableEq I]
    [DecidableEq A] [Fintype B] [Fintype C]
    (f : A → ℝ) (g : B → ℝ) (p : C → ℝ) (h : B → C → A)
    (hf : ∀ a, f a = ∑ b, g b * ∑ c, if h b c = a then p c else 0) (x : I → A) :
    (∏ i, f (x i)) = ∑ Z : I → B, (∏ i, g (Z i)) *
      ∑ y : I → C, if (fun i => h (Z i) (y i)) = x then ∏ i, p (y i) else 0 := by
  simp_rw [hf]
  rw [Fintype.prod_sum]
  refine Fintype.sum_congr _ _ fun Z => ?_
  rw [prod_mul_distrib, Fintype.prod_sum]
  congr 1
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [Fintype.prod_ite_zero]
  simp only [funext_iff]

private theorem letter_mask_law (ρ δ : ℝ) (x : Fin 3) :
    ![ρ, pos ρ δ, neg ρ δ] x =
      ∑ b : Bool, (if b then 1-ρ else ρ) *
        ∑ y : Fin 3, if (if b then y else 0) = x then ![0, 1/2+δ, 1/2-δ] y else 0 := by
  fin_cases x <;> simp [Fin.sum_univ_three, pos, neg]
  ring

private theorem col_mask_law (ρ δ : ℝ) (x : Word m) :
    colMass ρ (pos ρ δ) (neg ρ δ) x =
      ∑ z : MaskCol m, (∏ i, if z i then 1-ρ else ρ) *
        ∑ y : Word m, if maskedCol z y = x then colMass 0 (1/2+δ) (1/2-δ) y else 0 :=
  lift_mask_weights ![ρ, pos ρ δ, neg ρ δ] (fun b : Bool => if b then 1-ρ else ρ)
    ![0, 1/2+δ, 1/2-δ] (fun b y => if b then y else 0) (letter_mask_law ρ δ) x

theorem weight_mask_law (ρ δ : ℝ) (x : Sample m l) :
    weight ρ (pos ρ δ) (neg ρ δ) x =
      ∑ Z : Mask m l, maskWeight ρ Z *
        ∑ y : Sample m l, if masked Z y = x then weight 0 (1/2+δ) (1/2-δ) y else 0 :=
  lift_mask_weights (colMass ρ (pos ρ δ) (neg ρ δ))
    (fun z : MaskCol m => ∏ i, if z i then 1-ρ else ρ)
    (colMass 0 (1/2+δ) (1/2-δ)) maskedCol (col_mask_law ρ δ) x

/-- Sample the mask first, then sample independent signs on all entries.
The test function only sees the signs on the visible entries. -/
theorem sum_mask (ρ δ : ℝ) (f : Sample m l → ℝ) :
    ∑ x, weight ρ (pos ρ δ) (neg ρ δ) x * f x =
      ∑ Z : Mask m l, maskWeight ρ Z *
        ∑ y, weight 0 (1/2+δ) (1/2-δ) y * f (masked Z y) := by
  simp_rw [weight_mask_law ρ δ, sum_mul, mul_assoc]
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun Z => ?_
  rw [← mul_sum]
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem maskWeight_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (Z : Mask m l) :
    0 ≤ maskWeight ρ Z := by
  refine prod_nonneg fun j _ => prod_nonneg fun i _ => ?_
  split
  · exact sub_nonneg.mpr hρ1
  · exact hρ

theorem sum_maskWeight (ρ : ℝ) :
    ∑ Z : Mask m l, maskWeight ρ Z = 1 := by
  unfold maskWeight
  rw [← Fintype.prod_sum (fun (_ : Fin l) (z : MaskCol m) => ∏ i, if z i then 1-ρ else ρ)]
  simp_rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then 1-ρ else ρ)]
  simp

theorem mask_masked_of_weight_ne_zero {δ : ℝ} {x : Sample m l} (Z : Mask m l)
    (hx : weight 0 (1/2+δ) (1/2-δ) x ≠ 0) : mask (masked Z x) = Z := by
  funext j i
  have hy := prod_ne_zero_iff.mp (prod_ne_zero_iff.mp hx j (mem_univ j)) i (mem_univ i)
  have hi : x j i ≠ 0 := by
    intro h
    apply hy
    rw [h]
    rfl
  cases hz : Z j i <;> simp [mask, masked, maskedCol, hz, hi]

/-- Reducing either sign modulo two gives the same visible bit. -/
theorem kills_two_mask (v : Fin m → ℤ) (x : Sample m l) :
    kills 2 v (mat x) ↔ kills 2 v (maskMat (mask x)) := by
  refine forall_congr' fun j => dvd_iff_dvd_of_dvd_sub ?_
  rw [← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  rw [← mul_sub]
  refine dvd_mul_of_dvd_right ?_ _
  change (2 : ℤ) ∣ letter (x j i) - if decide (x j i ≠ 0) then 1 else 0
  generalize x j i = a
  fin_cases a <;> decide

/-- For each fixed mask, the column tests are independent. -/
theorem prob_masked_kills (δ : ℝ) (q : ℕ) (v : Fin m → ℤ) (Z : Mask m l) :
    prob 0 (1/2+δ) (1/2-δ) (fun x => kills q v (mat (masked Z x))) =
      ∏ j, maskedAtom δ q v (Z j) := by
  unfold prob maskedAtom
  rw [Fintype.prod_sum]
  refine Fintype.sum_congr _ _ fun x => ?_
  rw [Fintype.prod_ite_zero]
  simp only [kills, mat, masked, Matrix.of_apply, weight]
  congr 1

end FiniteMath.Boundary
end
