module

public import Review.NearFair.Analytic.FrameSmallBall

@[expose] public section

/-!
# Finite frame-block events and their exact independence

The events contain only finitely many approximation constraints. A spectral
norm condition is used to cover the original kernel event, but is never
included in either event whose probabilities are multiplied here.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair

noncomputable section

def frameGrid (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => Compressible.shiftGrid n)

theorem frameGrid_card (d n : ℕ) : ((frameGrid d n).card : ℝ) = (4 * (n : ℝ) + 3) ^ d := by
  rw [frameGrid, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    Compressible.shiftGrid_card]
  push_cast
  rfl

def frameShift {d : ℕ} (ν : ℝ) (a : Fin d → ℤ) : Fin d → ℝ := fun l => (a l : ℝ) * ν

def FrameBlock {d n : ℕ} (I : Finset (Fin n)) (N : Finset (Matrix (Fin d) (Fin n) ℝ))
    (ν R : ℝ) (A : Fin n → Fin n → Bool) : Prop :=
  ∃ V ∈ N, ∃ a ∈ frameGrid d n, FrameApproxOn Iᶜ R V (frameShift ν a) A

theorem frameApproxOn_congr_rows {d n : ℕ} (S : Finset (Fin n)) (R : ℝ)
    (V : Matrix (Fin d) (Fin n) ℝ) (z : Fin d → ℝ)
    (A B : Fin n → Fin n → Bool) (hAB : ∀ i, i ∈ S → A i = B i) :
    FrameApproxOn S R V z A ↔ FrameApproxOn S R V z B := by
  have he (l : Fin d) :
      (fun i : Fin S.card => TailSmallBall.signSum (V l) (A (subsetEmbedding S i)) - z l) =
        fun i : Fin S.card => TailSmallBall.signSum (V l) (B (subsetEmbedding S i)) - z l := by
    funext i
    rw [hAB _ (subsetEmbedding_mem S i)]
  simp only [FrameApproxOn, he]

theorem frameBlock_congr_rows {d n : ℕ} (I : Finset (Fin n))
    (N : Finset (Matrix (Fin d) (Fin n) ℝ)) (ν R : ℝ)
    (A B : Fin n → Fin n → Bool) (hAB : ∀ i, i ∉ I → A i = B i) :
    FrameBlock I N ν R A ↔ FrameBlock I N ν R B := by
  have he (V : Matrix (Fin d) (Fin n) ℝ) (a : Fin d → ℤ) :=
    frameApproxOn_congr_rows Iᶜ R V (frameShift ν a) A B (fun i hi => hAB i (mem_compl.mp hi))
  simp only [FrameBlock, he]

theorem frameApproxOn_transpose_congr {d n : ℕ} (I S : Finset (Fin n)) (R : ℝ)
    (V : Matrix (Fin d) (Fin n) ℝ) (z : Fin d → ℝ)
    (hV : ∀ l j, j ∉ I → V l j = 0)
    (A B : Fin n → Fin n → Bool) (hAB : ∀ i, i ∈ I → A i = B i) :
    FrameApproxOn S R V z (transposeEquiv (Fin n) (Fin n) A) ↔
      FrameApproxOn S R V z (transposeEquiv (Fin n) (Fin n) B) := by
  have he (l : Fin d) (i : Fin n) :
      TailSmallBall.signSum (V l) (fun j => A j i) =
        TailSmallBall.signSum (V l) (fun j => B j i) := by
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ I
    · exact congrArg (fun b : Bool => (if b then (1 : ℝ) else -1) * V l j)
        (congrFun (hAB j hj) i)
    · rw [hV l j hj, mul_zero, mul_zero]
  simp only [FrameApproxOn, transposeEquiv, Equiv.coe_fn_mk, he]

theorem frameBlock_transpose_congr_rows {d n : ℕ} (I J : Finset (Fin n))
    (N : Finset (Matrix (Fin d) (Fin n) ℝ)) (ν R : ℝ)
    (hN : ∀ V ∈ N, ∀ l i, i ∉ I → V l i = 0)
    (A B : Fin n → Fin n → Bool) (hAB : ∀ i, i ∈ I → A i = B i) :
    FrameBlock J N ν R (transposeEquiv (Fin n) (Fin n) A) ↔
      FrameBlock J N ν R (transposeEquiv (Fin n) (Fin n) B) := by
  constructor
  · rintro ⟨V, hV, a, ha, happrox⟩
    exact ⟨V, hV, a, ha, (frameApproxOn_transpose_congr I Jᶜ R V (frameShift ν a)
      (hN V hV) A B hAB).mp happrox⟩
  · rintro ⟨V, hV, a, ha, happrox⟩
    exact ⟨V, hV, a, ha, (frameApproxOn_transpose_congr I Jᶜ R V (frameShift ν a)
      (hN V hV) A B hAB).mpr happrox⟩

/-- The two off-diagonal frame blocks are independent under the actual law. -/
theorem frameBlocks_independent {d n : ℕ} (p ν R : ℝ) (I J : Finset (Fin n))
    (N₁ N₂ : Finset (Matrix (Fin d) (Fin n) ℝ))
    (hN₂ : ∀ V ∈ N₂, ∀ l i, i ∉ I → V l i = 0) :
    prob (bernMat p (Fin n) (Fin n))
      (fun A => FrameBlock I N₁ ν R A ∧ FrameBlock J N₂ ν R (transposeEquiv (Fin n) (Fin n) A)) =
      prob (bernMat p (Fin n) (Fin n)) (FrameBlock I N₁ ν R) *
        prob (bernMat p (Fin n) (Fin n)) (FrameBlock J N₂ ν R) := by
  have h := prob_piW_and_of_coordinate_dependence
    (fun _ : Fin n => bernVec p (Fin n)) (fun _ => Reduction.sum_bernVec p (Fin n))
    (fun i => i ∉ I) (FrameBlock I N₁ ν R)
    (fun A => FrameBlock J N₂ ν R (transposeEquiv (Fin n) (Fin n) A))
    (fun A B hAB => frameBlock_congr_rows I N₁ ν R A B hAB)
    (fun A B hAB => frameBlock_transpose_congr_rows I J N₂ ν R hN₂ A B
      (fun i hi => hAB i (not_not.mpr hi)))
  have htrans := Reduction.prob_comp_equiv (transposeEquiv (Fin n) (Fin n))
    (bernMat_transpose p) (FrameBlock J N₂ ν R)
  change prob (bernMat p (Fin n) (Fin n))
    (fun A => FrameBlock I N₁ ν R A ∧ FrameBlock J N₂ ν R (transposeEquiv (Fin n) (Fin n) A)) =
      prob (bernMat p (Fin n) (Fin n)) (FrameBlock I N₁ ν R) *
        prob (bernMat p (Fin n) (Fin n))
          (fun A => FrameBlock J N₂ ν R (transposeEquiv (Fin n) (Fin n) A)) at h
  rw [htrans] at h
  exact h

/-- The union bound for one finite frame-block event. -/
theorem frameBlock_prob_le {d n : ℕ} {p ν R B : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (I : Finset (Fin n))
    (N : Finset (Matrix (Fin d) (Fin n) ℝ))
    (hpoint : ∀ V ∈ N, ∀ a ∈ frameGrid d n,
      prob (bernMat p (Fin n) (Fin n)) (FrameApproxOn Iᶜ R V (frameShift ν a)) ≤ B) :
    prob (bernMat p (Fin n) (Fin n)) (FrameBlock I N ν R) ≤
      (N.card : ℝ) * (4 * (n : ℝ) + 3) ^ d * B := by
  have hlaw := isLaw_bernMat hp0 hp1 (Fin n) (Fin n)
  have hinner (V : Matrix (Fin d) (Fin n) ℝ) (hV : V ∈ N) :
      prob (bernMat p (Fin n) (Fin n))
        (fun A => ∃ a ∈ frameGrid d n, FrameApproxOn Iᶜ R V (frameShift ν a) A) ≤
      (4 * (n : ℝ) + 3) ^ d * B := by
    have h := (prob_exists_le hlaw.nonneg (frameGrid d n)
      (fun a => FrameApproxOn Iᶜ R V (frameShift ν a))).trans
        (sum_le_sum fun a ha => hpoint V hV a ha)
    simpa only [sum_const, nsmul_eq_mul, frameGrid_card] using h
  have h := (prob_exists_le hlaw.nonneg N
    (fun V A => ∃ a ∈ frameGrid d n, FrameApproxOn Iᶜ R V (frameShift ν a) A)).trans
      (sum_le_sum fun V hV => hinner V hV)
  change prob (bernMat p (Fin n) (Fin n))
    (fun A => ∃ V ∈ N, ∃ a ∈ frameGrid d n, FrameApproxOn Iᶜ R V (frameShift ν a) A) ≤ _
  simpa only [sum_const, nsmul_eq_mul, mul_assoc] using h

end

end FiniteMath.NearFair.Analytic
