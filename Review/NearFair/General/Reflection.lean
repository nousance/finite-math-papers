module
public import Review.NearFair.General.RectangularProbability
public import Review.NearFair.Pairless.Deterministic
public import Review.NearFair.CoarseConsequences
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

theorem rank_sign_flip {m n : ℕ} (W : Fin m → Fin n → Bool) :
    (signMatrixRect (flipMat (Fin m) (Fin n) W)).rank = (signMatrixRect W).rank := by
  rw [Pairless.signMatrixRect_flip]
  simpa only [neg_one_smul] using rank_smul_of_mem_nonZeroDivisors (signMatrixRect W)
    (mem_nonZeroDivisors_of_ne_zero (by norm_num : (-1 : ℝ) ≠ 0))

theorem noProportionalRows_neg {ι κ : Type*} (A : Matrix ι κ ℝ) :
    NoProportionalRows (-A) ↔ NoProportionalRows A := by
  change (∀ i j : ι, i ≠ j → ∀ c : ℝ, -(A i) ≠ c • -(A j)) ↔ _
  constructor
  · intro h i j hij c he
    apply h i j hij c
    rw [he, smul_neg]
  · intro h i j hij c he
    apply h i j hij c
    have hh := congrArg (fun v : κ → ℝ => -v) he
    simpa only [smul_neg, neg_neg] using hh

theorem pairlessRankDefect_flip {d m n : ℕ} (W : Fin m → Fin n → Bool) :
    PairlessRankDefect d (flipMat (Fin m) (Fin n) W) ↔ PairlessRankDefect d W := by
  unfold PairlessRankDefect
  rw [rank_sign_flip]
  simp only [Pairless.signMatrixRect_flip,
    noProportionalRows_neg, NoProportionalCols, transpose_neg]

theorem unrestrictedRankDefect_flip {d m n : ℕ} (W : Fin m → Fin n → Bool) :
    UnrestrictedRankDefect d (flipMat (Fin m) (Fin n) W) ↔ UnrestrictedRankDefect d W := by
  simp only [UnrestrictedRankDefect, rank_sign_flip]

theorem D_flip (p : ℝ) (d m n : ℕ) : D p d m n = D (1 - p) d m n := by
  simpa only [D, pairlessRankDefect_flip] using
    prob_bernMat_flip p (PairlessRankDefect d (m := m) (n := n))

theorem R_flip (p : ℝ) (d n : ℕ) : R p d n = R (1 - p) d n := by
  simpa only [R, unrestrictedRankDefect_flip] using
    prob_bernMat_flip p (UnrestrictedRankDefect d (m := n) (n := n))

theorem exists_R_one_bound :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧ ∀ n : ℕ, ∀ p : ℝ,
      |p - 1 / 2| ≤ w → R p 1 n ≤ C * ((63 : ℝ) / 100) ^ n := by
  obtain ⟨w, C, hw, hwcap, hC, h⟩ := exists_coarse_singularity_bound
  have hside (n : ℕ) (p : ℝ) (hp0 : 1 / 2 - w ≤ p) (hp1 : p ≤ 1 / 2) :
      R p 1 n ≤ C * ((63 : ℝ) / 100) ^ n := by
    have hc : ∀ W : Fin n → Fin n → Bool,
        UnrestrictedRankDefect 1 W → (signMatrixRect W).det = 0 := by
      intro W hW
      by_contra hne
      have hr : (signMatrixRect W).rank = n := by
        simpa only [Fintype.card_fin] using rank_of_det_ne_zero hne
      have ht : (signMatrixRect W).rank + 1 ≤ n := hW
      omega
    exact (prob_mono (isLaw_bernMat (by linarith) (by linarith) (Fin n) (Fin n)).nonneg hc).trans
      (h n p hp0 hp1)
  refine ⟨w, C, hw, hwcap, hC, ?_⟩
  intro n p hp
  obtain ⟨hlo, hhi⟩ := abs_le.mp hp
  by_cases hhalf : p ≤ 1 / 2
  · exact hside n p (by linarith) hhalf
  · rw [R_flip]
    exact hside n (1 - p) (by linarith) (by linarith)

end
end NearFair.General
