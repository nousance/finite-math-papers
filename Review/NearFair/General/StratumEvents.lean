module
public import Review.NearFair.General.StrippingStrata
public import Review.NearFair.General.RectangularProbability
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

def StratumProbability (p : ℝ) (k a b n : ℕ) : ℝ :=
  prob (bernMat p (Fin n) (Fin n))
    (fun W => CopyDefectStratum a b W ∧ (signMatrixRect W).rank + k ≤ n)

def OutsideProbability (p : ℝ) (k n : ℕ) : ℝ :=
  prob (bernMat p (Fin n) (Fin n))
    (fun W => (signMatrixRect W).rank + k ≤ n ∧ ¬copyLevelStructuredEvent n k W)

theorem noProportionalRows_of_defect_zero {m n : ℕ} (W : Fin m → Fin n → Bool)
    (hdef : copyDefect (canonicalRowPartition W) = 0) :
    NoProportionalRows (signMatrixRect W) := by
  have he : copyDependent (canonicalRowPartition W) = ∅ := Finset.card_eq_zero.mp hdef
  have hparent (i : Fin m) : copyParent (canonicalRowPartition W) i = i := by
    have hi : i ∉ copyDependent (canonicalRowPartition W) := by rw [he]; simp
    simpa only [mem_copyDependent, not_not] using hi
  intro i j hij a hcopy
  obtain ⟨s, hs⟩ := proportional_sign_rows_are_copies_general W j i a hcopy
  have hpar := canonicalRowPartition_maximal W j i s hs
  rw [hparent, hparent] at hpar
  exact hij hpar.symm

theorem stratum_zero_le_U {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k n : ℕ) :
    StratumProbability p k 0 0 n ≤ U p k n := by
  apply prob_mono (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
  intro W hW
  exact ⟨hW.2, noProportionalRows_of_defect_zero W hW.1.1,
    noProportionalRows_of_defect_zero (fun j i => W i j) hW.1.2⟩

theorem stratumProbability_transpose (p : ℝ) (k a b n : ℕ) :
    StratumProbability p k a b n = StratumProbability p k b a n := by
  have hc : ∀ W : Fin n → Fin n → Bool,
      (CopyDefectStratum a b W ∧ (signMatrixRect W).rank + k ≤ n) ↔
      (CopyDefectStratum b a (fun j i => W i j) ∧
        (signMatrixRect (fun j i => W i j)).rank + k ≤ n) := by
    intro W
    have hr : (signMatrixRect (fun j i => W i j)).rank = (signMatrixRect W).rank :=
      rank_transpose _
    rw [hr]
    simp only [CopyDefectStratum, and_comm]
  unfold StratumProbability
  rw [prob_congr _ hc]
  exact Reduction.prob_comp_equiv (transposeEquiv (Fin n) (Fin n)) (bernMat_transpose p)
    (fun W => CopyDefectStratum b a W ∧ (signMatrixRect W).rank + k ≤ n)

theorem outsideProbability_le_strata {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k n : ℕ) :
    OutsideProbability p k n ≤ ∑ a ∈ range k, ∑ b ∈ range k, StratumProbability p k a b n := by
  have hμ := (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
  have hc := prob_mono hμ (fun W hW => outside_structured_stratum_cover (k := k) W hW)
  have hu := prob_exists_le hμ (range k) (fun a W => ∃ b ∈ range k,
    CopyDefectStratum a b W ∧ (signMatrixRect W).rank + k ≤ n)
  have hs := sum_le_sum (s := range k) (fun a _ => prob_exists_le hμ (range k)
    (fun b W => CopyDefectStratum a b W ∧ (signMatrixRect W).rank + k ≤ n))
  exact hc.trans (hu.trans hs)

theorem R_le_structured_add_outside {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k n : ℕ) :
    R p k n ≤ prob (bernMat p (Fin n) (Fin n)) (copyLevelStructuredEvent n k) +
      OutsideProbability p k n := by
  have hμ := (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
  refine (prob_mono hμ (fun W (hW : UnrestrictedRankDefect k W) => ?_)).trans
    (prob_or_le hμ (copyLevelStructuredEvent n k)
      (fun W => (signMatrixRect W).rank + k ≤ n ∧ ¬copyLevelStructuredEvent n k W))
  by_cases hs : copyLevelStructuredEvent n k W
  · exact Or.inl hs
  · exact Or.inr ⟨hW, hs⟩

theorem R_eq_structured_add_outside {p : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) (k n : ℕ) :
    R p k n = prob (bernMat p (Fin n) (Fin n)) (copyLevelStructuredEvent n k) +
      OutsideProbability p k n := by
  have hc : ∀ W : Fin n → Fin n → Bool,
      UnrestrictedRankDefect k W ↔
      copyLevelStructuredEvent n k W ∨
        ((signMatrixRect W).rank + k ≤ n ∧ ¬copyLevelStructuredEvent n k W) := by
    intro W
    constructor
    · intro hW
      by_cases hs : copyLevelStructuredEvent n k W
      · exact Or.inl hs
      · exact Or.inr ⟨hW, hs⟩
    · rintro (hW | hW)
      · exact copyLevelStructuredEvent_forces_rank_defect W hW
      · exact hW.1
  unfold R OutsideProbability
  rw [prob_congr _ hc]
  unfold prob
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro W _
  by_cases hs : copyLevelStructuredEvent n k W
  · simp [ind, hs]
  · simp [ind, hs]

end
end NearFair.General
