module

public import Review.ExpansionProof.Mask
public import Review.RareZero.Mask.SmallBall

@[expose] public section

/-!
# A column estimate from three coefficients

Condition on which entries are nonzero. When all three selected entries
are present the biased-sign antichain estimate applies, uniformly in the
rest of the coefficients and the center. The discarded masks have total
mass exactly `1 - (1 - ρ)^3`.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical
open Tikhomirov (bern bernVec ind)
open NearFair.TailSmallBall (signSum)

variable {m : ℕ} {ρ δ t : ℝ}

private def signedLetter (z b : Bool) : Fin 3 :=
  if z then (if b then 1 else 2) else 0

private theorem signedLetter_law (ρ δ : ℝ) (a : Fin 3) :
    ![ρ, pos ρ δ, neg ρ δ] a = ∑ z, bern (1-ρ) z *
      ∑ b, if signedLetter z b = a then bern (1/2+δ) b else 0 := by
  fin_cases a <;> simp [signedLetter, bern, pos, neg]
  left
  ring

private theorem colMass_signedLetter (ρ δ : ℝ) (y : Word m) :
    colMass ρ (pos ρ δ) (neg ρ δ) y =
      ∑ z, bernVec (1-ρ) (Fin m) z *
        ∑ b, if (fun i => signedLetter (z i) (b i)) = y then
          bernVec (1/2+δ) (Fin m) b else 0 :=
  lift_mask_weights ![ρ, pos ρ δ, neg ρ δ] (bern (1-ρ)) (bern (1/2+δ))
    signedLetter (signedLetter_law ρ δ) y

private theorem expect_signedLetter (ρ δ : ℝ) (f : Word m → ℝ) :
    ∑ y, colMass ρ (pos ρ δ) (neg ρ δ) y * f y =
      ∑ z, bernVec (1-ρ) (Fin m) z *
        ∑ b, bernVec (1/2+δ) (Fin m) b * f (fun i => signedLetter (z i) (b i)) := by
  simp_rw [colMass_signedLetter ρ δ, sum_mul, mul_assoc]
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun z => ?_
  rw [← mul_sum]
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

private theorem signedLetter_sum (z b : Fin m → Bool) (v : Fin m → ℝ) :
    (∑ i, (vector (fun j => signedLetter (z j) (b j)) i : ℝ) * v i) =
      signSum (fun i => if z i then v i else 0) b := by
  apply sum_congr rfl
  intro i _
  cases hz : z i <;> cases hb : b i <;>
    norm_num [vector, signedLetter, hz, hb, letter]

/-- A uniform interval estimate, including radius zero. At `ρ = δ = 0`
the right side is `3/8`. -/
theorem colMass_three_large (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (v : Fin m → ℝ) (S : Finset (Fin m)) (hS : S.card = 3)
    (hv : ∀ i ∈ S, t < |v i|) (a : ℝ) :
    (∑ y : Word m, if |(∑ i, (vector y i : ℝ) * v i) - a| ≤ t then
        colMass ρ (pos ρ δ) (neg ρ δ) y else 0) ≤
      1 - (1 - 3 * (1/2 + |δ|)^3) * (1-ρ)^3 := by
  let u : ℝ := 3 * (1/2 + |δ|)^3
  let good := fun z : Fin m → Bool => ∀ i ∈ S, z i = true
  let E := fun (z b : Fin m → Bool) =>
    |signSum (fun i => if z i then v i else 0) b - a| ≤ t
  have hp0 : 0 ≤ 1/2 + δ := by linarith [(abs_le.mp hδ).1]
  have hp1 : 1/2 + δ ≤ 1 := by linarith [(abs_le.mp hδ).2]
  have hsign := Tikhomirov.isLaw_bernVec hp0 hp1 (Fin m)
  have hmask := Tikhomirov.isLaw_bernVec (sub_nonneg.mpr hρ1)
    (by linarith : 1 - ρ ≤ 1) (Fin m)
  have hcond (z : Fin m → Bool) :
      Tikhomirov.prob (bernVec (1/2+δ) (Fin m)) (E z) ≤ 1 - (1-u) * ind (good z) := by
    by_cases hz : good z
    · rw [Tikhomirov.ind_of hz, mul_one, sub_sub_cancel]
      refine (Tikhomirov.prob_le_levy _ (signSum (fun i => if z i then v i else 0))
        t a).trans ?_
      exact NearFair.Compressible.signLevy_le_of_three_large hp0 hp1
        (add_le_add_right (le_abs_self δ) _)
        (by linarith [neg_le_abs δ] : 1 - (1/2 + δ) ≤ 1/2 + |δ|)
        (fun i => if z i then v i else 0) S hS (fun i hi => by simpa [hz i hi] using hv i hi)
    · rw [Tikhomirov.ind_of_not hz, mul_zero, sub_zero]
      exact hsign.prob_le_one (E z)
  have hm : (∑ z, bernVec (1-ρ) (Fin m) z * ind (good z)) = (1-ρ)^3 := by
    simpa only [hS, good, Tikhomirov.prob] using RareZero.prob_retains_set (1-ρ) S
  calc
    _ = ∑ z, bernVec (1-ρ) (Fin m) z *
        Tikhomirov.prob (bernVec (1/2+δ) (Fin m)) (E z) := by
      have h := expect_signedLetter ρ δ
        (fun y : Word m => ind (|(∑ i, (vector y i : ℝ) * v i) - a| ≤ t))
      simpa only [signedLetter_sum, Tikhomirov.prob, E, ind, mul_ite, mul_one, mul_zero] using h
    _ ≤ ∑ z, bernVec (1-ρ) (Fin m) z * (1 - (1-u) * ind (good z)) :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hcond z) (hmask.nonneg z)
    _ = _ := by
      simp_rw [mul_sub, mul_one, mul_left_comm _ (1-u)]
      rw [sum_sub_distrib, hmask.sum_one, ← mul_sum, hm]

/-- A scalar equation with three nonzero coefficients in a ternary column. -/
theorem colMass_three_atom (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (v : Fin m → ℝ) (S : Finset (Fin m)) (hS : S.card = 3)
    (hv : ∀ i ∈ S, v i ≠ 0) (a : ℝ) :
    (∑ y : Word m, if (∑ i, (vector y i : ℝ) * v i) = a then
        colMass ρ (pos ρ δ) (neg ρ δ) y else 0) ≤
      1 - (1 - 3 * (1/2 + |δ|)^3) * (1-ρ)^3 := by
  simpa only [abs_nonpos_iff, sub_eq_zero] using
    colMass_three_large hρ hρ1 hδ v S hS (fun i hi => abs_pos.mpr (hv i hi)) a

end FiniteMath.Boundary
end
