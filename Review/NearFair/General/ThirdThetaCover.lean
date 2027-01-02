module

public import Review.NearFair.General.ThetaDeletion
public import Review.NearFair.General.ThirdNoTheta
public import Review.NearFair.Analytic.ThetaCircuitProbability

@[expose] public section

namespace NearFair.General
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

def ThetaRankThreeRows {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  (signMatrixRect W).rank + 3 ≤ m ∧ NoProportionalRows (signMatrixRect W) ∧
    ∃ l : ThetaLabel m, columnEvent (thetaLabelPattern l) W

def ThetaIndependentCircuit (r : ℕ) {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  ∃ l : ThetaLabel m, ∃ b : Fin r ↪ Fin m, ∃ τ : Fin r → Bool,
    embeddedRelation b (fun i => copySign (τ i)) ∉ thetaSpace l ∧
      columnEvent (thetaLabelPattern l) W ∧ BalancedCircuitOn b τ W ∧
        NoProportionalRows (signMatrixRect W)

def ThetaRetainedRemainder {m n : ℕ} (W : Fin (m + 2) → Fin n → Bool) : Prop :=
  ∃ l : ThetaLabel (m + 2),
    ThirdRectangularEvent (thetaDrop l W) ∧ columnEvent (thetaLabelPattern l) W

theorem theta_rankThree_cover {m n : ℕ} (W : Fin (m + 2) → Fin n → Bool)
    (hW : ThetaRankThreeRows W) :
    ThetaIndependentCircuit 4 W ∨ ThetaIndependentCircuit 6 W ∨ ThetaRetainedRemainder W := by
  obtain ⟨hrank, hrows, l, hl⟩ := hW
  by_cases h4 : HasBalancedCircuit 4 (thetaDrop l W)
  · obtain ⟨b, τ, hb⟩ := h4
    exact Or.inl ⟨l, b.trans (thetaRetainedEmbedding l), τ,
      thetaDrop_circuit_independent (by norm_num) l b τ, hl, hb, hrows⟩
  by_cases h6 : HasBalancedCircuit 6 (thetaDrop l W)
  · obtain ⟨b, τ, hb⟩ := h6
    exact Or.inr (Or.inl ⟨l, b.trans (thetaRetainedEmbedding l), τ,
      thetaDrop_circuit_independent (by norm_num) l b τ, hl, hb, hrows⟩)
  apply Or.inr ∘ Or.inr
  refine ⟨l, ⟨?_, ?_, ?_⟩, hl⟩
  · rw [thetaDrop_rank l W hl]
    omega
  · exact noProportionalRows_dropRow (noProportionalRows_dropRow hrows _) _
  · intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact h4
    · exact h6

theorem prob_theta_rankThree_decomposition {m n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (bernMat p (Fin (m + 2)) (Fin n)) ThetaRankThreeRows ≤
      prob (bernMat p (Fin (m + 2)) (Fin n)) (ThetaIndependentCircuit 4) +
      prob (bernMat p (Fin (m + 2)) (Fin n)) (ThetaIndependentCircuit 6) +
      prob (bernMat p (Fin (m + 2)) (Fin n)) ThetaRetainedRemainder := by
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 2)) (Fin n)
  have h0 := (prob_mono hlaw.nonneg theta_rankThree_cover).trans
    (prob_or_le hlaw.nonneg (ThetaIndependentCircuit 4)
      (fun W => ThetaIndependentCircuit 6 W ∨ ThetaRetainedRemainder W))
  have h1 := prob_or_le hlaw.nonneg (ThetaIndependentCircuit 6) ThetaRetainedRemainder
  linarith

theorem prob_rankThree_theta_split {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (bernMat p (Fin n) (Fin n)) (PairlessRankDefect 3) ≤
      2 * prob (bernMat p (Fin n) (Fin n)) ThetaRankThreeRows +
      prob (bernMat p (Fin n) (Fin n)) NoThetaRankThree := by
  let μ := bernMat p (Fin n) (Fin n)
  let A := ThetaRankThreeRows (m := n) (n := n)
  let B := fun W : Fin n → Fin n → Bool => A (fun j i => W i j)
  have hlaw := isLaw_bernMat hp0 hp1 (Fin n) (Fin n)
  have hcover : ∀ W, PairlessRankDefect 3 W → A W ∨ B W ∨ NoThetaRankThree W := by
    intro W hW
    by_cases hθ : NoThetaRows W
    · by_cases hθT : NoThetaRows (fun j i => W i j)
      · exact Or.inr (Or.inr ⟨hW.1, ⟨hW.2.1, hθ⟩, hW.2.2, hθT⟩)
      · apply Or.inr ∘ Or.inl
        refine ⟨?_, hW.2.2, ?_⟩
        · simpa only [show signMatrixRect (fun j i => W i j) = (signMatrixRect W).transpose from rfl,
            Matrix.rank_transpose] using hW.1
        · exact not_not.mp hθT
    · exact Or.inl ⟨hW.1, hW.2.1, not_not.mp hθ⟩
  have h0 := (prob_mono hlaw.nonneg hcover).trans
    (prob_or_le hlaw.nonneg A (fun W => B W ∨ NoThetaRankThree W))
  have h1 := prob_or_le hlaw.nonneg B NoThetaRankThree
  have h2 : prob μ B = prob μ A := Reduction.prob_bernMat_swap p A
  change _ ≤ 2 * prob μ A + prob μ NoThetaRankThree
  change _ ≤ prob μ B + prob μ NoThetaRankThree at h1
  linarith

end
end NearFair.General
