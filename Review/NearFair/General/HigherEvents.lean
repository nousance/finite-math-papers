module
public import Review.NearFair.General.StratumEvents
public import Review.NearFair.General.StrippingEvents
public import Review.NearFair.General.MotifLift
public import Review.NearFair.Main
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

def HigherRemainder (k : ℕ) (Q : ∀ n : ℕ, (Fin n → Fin n → Bool) → Prop)
    {n : ℕ} (W : Fin n → Fin n → Bool) : Prop :=
  (signMatrixRect W).rank + k ≤ n ∧ ¬Q n W

def HigherOutsideProbability (p : ℝ) (k n : ℕ)
    (Q : ∀ n : ℕ, (Fin n → Fin n → Bool) → Prop) : ℝ :=
  prob (bernMat p (Fin n) (Fin n)) (HigherRemainder k Q)

def HigherStratumProbability (p : ℝ) (k a b n : ℕ)
    (Q : ∀ n : ℕ, (Fin n → Fin n → Bool) → Prop) : ℝ :=
  prob (bernMat p (Fin n) (Fin n)) (fun W => CopyDefectStratum a b W ∧ HigherRemainder k Q W)

theorem higherStratum_le_plain {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (k a b n : ℕ) (Q : ∀ n : ℕ, (Fin n → Fin n → Bool) → Prop) :
    HigherStratumProbability p k a b n Q ≤ StratumProbability p k a b n :=
  prob_mono (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg (fun _ h => ⟨h.1, h.2.1⟩)

theorem higherOutside_le_strata {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k n : ℕ)
    (Q : ∀ n : ℕ, (Fin n → Fin n → Bool) → Prop)
    (hQ : ∀ W : Fin n → Fin n → Bool, copyLevelStructuredEvent n k W → Q n W) :
    HigherOutsideProbability p k n Q ≤
      ∑ a ∈ range k, ∑ b ∈ range k, HigherStratumProbability p k a b n Q := by
  have hμ := (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
  have hc : ∀ W : Fin n → Fin n → Bool, HigherRemainder k Q W →
      ∃ a ∈ range k, ∃ b ∈ range k, CopyDefectStratum a b W ∧ HigherRemainder k Q W := by
    intro W hW
    obtain ⟨a, ha, b, hb, hab, _⟩ := outside_structured_stratum_cover W
      ⟨hW.1, fun h => hW.2 (hQ W h)⟩
    exact ⟨a, ha, b, hb, hab, hW⟩
  have hu := prob_exists_le hμ (range k) (fun a W => ∃ b ∈ range k,
    CopyDefectStratum a b W ∧ HigherRemainder k Q W)
  have hs := sum_le_sum (s := range k) (fun a _ => prob_exists_le hμ (range k)
    (fun b W => CopyDefectStratum a b W ∧ HigherRemainder k Q W))
  exact (prob_mono hμ hc).trans (hu.trans hs)

theorem higherStratum_transpose (p : ℝ) (k a b n : ℕ)
    (Q : ∀ n : ℕ, (Fin n → Fin n → Bool) → Prop)
    (hQT : ∀ W : Fin n → Fin n → Bool, Q n W ↔ Q n (fun j i => W i j)) :
    HigherStratumProbability p k a b n Q = HigherStratumProbability p k b a n Q := by
  have hc : ∀ W : Fin n → Fin n → Bool,
      (CopyDefectStratum a b W ∧ HigherRemainder k Q W) ↔
      (CopyDefectStratum b a (fun j i => W i j) ∧ HigherRemainder k Q (fun j i => W i j)) := by
    intro W
    have hr : (signMatrixRect (fun j i => W i j)).rank = (signMatrixRect W).rank := rank_transpose _
    unfold HigherRemainder
    rw [hr, ← hQT W]
    simp only [CopyDefectStratum, and_comm]
  unfold HigherStratumProbability
  rw [prob_congr _ hc]
  exact Reduction.prob_comp_equiv (transposeEquiv (Fin n) (Fin n)) (bernMat_transpose p)
    (fun W => CopyDefectStratum b a W ∧ HigherRemainder k Q W)

theorem twoSidedUnion_transpose {n : ℕ} {Λ : Type*} (P : Λ → (Fin n → Bool) → Prop)
    (W : Fin n → Fin n → Bool) : twoSidedUnion P W ↔ twoSidedUnion P (fun j i => W i j) := by
  constructor
  · rintro ⟨⟨side, l⟩, hl⟩
    cases side
    · exact ⟨(true, l), hl⟩
    · exact ⟨(false, l), hl⟩
  · rintro ⟨⟨side, l⟩, hl⟩
    cases side
    · exact ⟨(true, l), hl⟩
    · exact ⟨(false, l), hl⟩

theorem copyLevel_implies_higherSecond {n k : ℕ} (W : Fin n → Fin n → Bool)
    (hW : copyLevelStructuredEvent n k W) : higherSecondStructuredEvent n k W := by
  obtain ⟨⟨side, l⟩, hl⟩ := hW
  refine ⟨(side, Sum.inl l), ?_⟩
  cases side <;> exact hl

theorem copyLevel_implies_higherThird {n k : ℕ} (W : Fin n → Fin n → Bool)
    (hW : copyLevelStructuredEvent n k W) : higherThirdStructuredEvent n k W :=
  (higherThirdStructuredEvent_iff W).mpr (Or.inl (copyLevel_implies_higherSecond W hW))

theorem R_eq_higherStructured_add_outside (p : ℝ) (k n : ℕ)
    (Q : ∀ n : ℕ, (Fin n → Fin n → Bool) → Prop)
    (hQ : ∀ W : Fin n → Fin n → Bool, Q n W → (signMatrixRect W).rank + k ≤ n) :
    R p k n = prob (bernMat p (Fin n) (Fin n)) (Q n) + HigherOutsideProbability p k n Q :=
  prob_decompose_of_sub (bernMat p (Fin n) (Fin n)) (UnrestrictedRankDefect k) (Q n) hQ

end
end NearFair.General
