module

public import Review.NearFair.FixedNormal
public import Review.NearFair.Dyadic

@[expose] public section

/-!
# The probabilistic fixed-span reduction

This gives the actual probability of a relation involving fixed vectors in
terms of the two kernel events.  The normal is chosen from the retained
matrix; no random vector is treated as fixed before conditioning.
-/

namespace NearFair

open Tikhomirov Finset Matrix

noncomputable section

def HasCompressibleKernel (δ ν : ℝ) {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  ∃ x ∈ Comp n δ ν, signMatrixRect W *ᵥ x = 0

theorem signMatrixRect_eq_two_shift {m n : ℕ} (W : Fin m → Fin n → Bool) :
    signMatrixRect W = (2 : ℝ) • shiftMat (-1 / 2) W := by
  funext i j
  cases h : W i j <;> norm_num [signMatrixRect, shiftMat, bit, h]

theorem sign_kernel_iff_shift {m n : ℕ} (W : Fin m → Fin n → Bool) (x : Fin n → ℝ) :
    signMatrixRect W *ᵥ x = 0 ↔ shiftMat (-1 / 2) W *ᵥ x = 0 := by
  rw [signMatrixRect_eq_two_shift, Matrix.smul_mulVec]
  simp

theorem fixedNormal_incomp_of_no_comp {δ ν : ℝ} {m n i : ℕ}
    (hsize : m + i < n) (W : Fin m → Fin n → Bool) (g : Fin i → Fin n → ℝ)
    (hW : ¬ HasCompressibleKernel δ ν W) :
    fixedNormal hsize W g ∈ Incomp n δ ν := by
  refine ⟨fixedNormal_mem_sphere hsize W g, ?_⟩
  intro hcomp
  exact hW ⟨_, hcomp, fixedNormal_kernel hsize W g⟩

/-- A finite-dimensional fixed-span inequality. Its right side consists of
the actual exceptional-event probabilities, plus the independent row atom.
There are no random-matrix estimates assumed in this theorem. -/
theorem prob_augmentedRelation_le {p L δ ν b : ℝ} {m n i : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL : 1 ≤ L) (hb : 0 ≤ b)
    (hsize : m + i < n) (g : Fin i → Fin n → ℝ) (hg : LinearIndependent ℝ g) :
    prob (bernMat p (Fin (m + 1)) (Fin n))
        (fun W => AugmentedRelation (signMatrixRect W) g) ≤
      ((m : ℝ) + 1) *
        (prob (bernMat p (Fin m) (Fin n)) (HasCompressibleKernel δ ν) +
          prob (bernMat p (Fin m) (Fin n)) (Rectangular.BadThreshold p (-1 / 2) L δ ν b) +
          L * b ^ n) := by
  let Y : (Fin m → Fin n → Bool) → Fin n → ℝ := fun W => fixedNormal hsize W g
  let B : (Fin m → Fin n → Bool) → Prop := fun W =>
    HasCompressibleKernel δ ν W ∨ Rectangular.BadThreshold p (-1 / 2) L δ ν b W
  have hgood : ∀ W, True → ¬ B W → threshold p (Y W) L ≤ b ^ n := by
    intro W _ hB
    have hcomp : ¬ HasCompressibleKernel δ ν W := fun h => hB (Or.inl h)
    have hx := fixedNormal_incomp_of_no_comp hsize W g hcomp
    by_contra ht
    apply hB
    exact Or.inr ⟨Y W, hx, (sign_kernel_iff_shift W _).mp (fixedNormal_kernel hsize W g),
      lt_of_not_ge ht⟩
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin n)
  have hcover := prob_mono hlaw.nonneg (fun W hW => augmentedRelation_selected_orth hsize W g hg hW)
  have hunion := prob_exists_le hlaw.nonneg (univ : Finset (Fin (m + 1)))
    (fun k W => TailSmallBall.signSum (Y (dropRow k W)) (W k) = 0)
  have hpoint : ∀ k : Fin (m + 1),
      prob (bernMat p (Fin (m + 1)) (Fin n))
        (fun W => TailSmallBall.signSum (Y (dropRow k W)) (W k) = 0) ≤
      prob (bernMat p (Fin m) (Fin n)) B + L * b ^ n := by
    intro k
    have h := prob_selected_row_atom_le hp0 hp1 hL (pow_nonneg hb n) k Y
      (fun _ => True) B hgood
    have ht : prob (bernMat p (Fin m) (Fin n)) (fun _ => True) = 1 := by
      simp only [prob, ind, ite_true, mul_one]
      exact (isLaw_bernMat hp0 hp1 _ _).sum_one
    simpa only [true_and, ht, mul_one] using h
  have hB := prob_or_le (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).nonneg
    (HasCompressibleKernel δ ν) (Rectangular.BadThreshold p (-1 / 2) L δ ν b)
  have hu : prob (bernMat p (Fin (m + 1)) (Fin n))
      (fun W => ∃ k : Fin (m + 1), TailSmallBall.signSum (Y (dropRow k W)) (W k) = 0) ≤
      ((m : ℝ) + 1) * (prob (bernMat p (Fin m) (Fin n)) B + L * b ^ n) := by
    have hsum := hunion.trans (sum_le_sum (fun k _ => hpoint k))
    simpa only [mem_univ, true_and, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using hsum
  calc prob (bernMat p (Fin (m + 1)) (Fin n))
        (fun W => AugmentedRelation (signMatrixRect W) g)
      ≤ ((m : ℝ) + 1) * (prob (bernMat p (Fin m) (Fin n)) B + L * b ^ n) := hcover.trans hu
    _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [B]; linarith) (by positivity)

end

end NearFair
