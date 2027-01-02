module
public import Review.NearFair.General.HigherEvents
public import Review.NearFair.General.StratumRates
public import Review.NearFair.General.ThirdWide
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

theorem prob_higherSecond_stratum_one_le {k n : ℕ} (hk : 2 ≤ k) (hn : k - 1 ≤ n)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    HigherStratumProbability p k (k - 1) 0 n (fun n => higherSecondStructuredEvent n k) ≤
      (2 : ℝ) ^ (k - 1) * (n : ℝ) ^ (2 * (k - 1)) * h ^ ((k - 1) * n) *
        prob (bernMat p (Fin (n - (k - 1))) (Fin n)) (RankDefectWith 1 (NoShortRows {4})) := by
  have ht := prob_copyDefectStratum_event_le (n := n) (a := k - 1) (b := 0)
    hp0 hp1 hh hp hpc (HigherRemainder k (fun n => higherSecondStructuredEvent n k))
    (fun _ _ => RankDefectWith 1 (NoShortRows {4})) (by
      intro r c W hW hE
      have hdef := retainedCore_rankDefect r.val c.val W hW (by rw [r.property]; omega) hE.1
      have hdim : k - copyDefect r.val = 1 := by rw [r.property]; omega
      rw [hdim] at hdef
      refine ⟨hdef.1, hdef.2.1, ?_⟩
      simpa only [Finset.mem_singleton, forall_eq] using
        no_higherSecond_core_no_four r.val c.val W hW.1 r.property hE.2)
  rw [offCore_exponent hn (by omega)] at ht
  simpa only [Nat.add_zero, Nat.sub_zero, Nat.mul_zero, HigherStratumProbability] using ht

theorem prob_higherThird_stratum_one_le {k n : ℕ} (hk : 2 ≤ k) (hn : k - 1 ≤ n)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    HigherStratumProbability p k (k - 1) 0 n (fun n => higherThirdStructuredEvent n k) ≤
      (2 : ℝ) ^ (k - 1) * (n : ℝ) ^ (2 * (k - 1)) * h ^ ((k - 1) * n) *
        prob (bernMat p (Fin (n - (k - 1))) (Fin n)) (RankDefectWith 1 (NoShortRows {4, 6})) := by
  have ht := prob_copyDefectStratum_event_le (n := n) (a := k - 1) (b := 0)
    hp0 hp1 hh hp hpc (HigherRemainder k (fun n => higherThirdStructuredEvent n k))
    (fun _ _ => RankDefectWith 1 (NoShortRows {4, 6})) (by
      intro r c W hW hE
      have hdef := retainedCore_rankDefect r.val c.val W hW (by rw [r.property]; omega) hE.1
      have hdim : k - copyDefect r.val = 1 := by rw [r.property]; omega
      rw [hdim] at hdef
      refine ⟨hdef.1, hdef.2.1, ?_⟩
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact no_higherThird_core_no_four r.val c.val W hW.1 r.property hE.2
      · exact no_higherThird_core_no_six r.val c.val W hW.1 r.property hE.2)
  rw [offCore_exponent hn (by omega)] at ht
  simpa only [Nat.add_zero, Nat.sub_zero, Nat.mul_zero, HigherStratumProbability] using ht

theorem prob_higherThird_stratum_two_le {k n : ℕ} (hk : 3 ≤ k) (hn : k - 2 ≤ n)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    HigherStratumProbability p k (k - 2) 0 n (fun n => higherThirdStructuredEvent n k) ≤
      (2 : ℝ) ^ (k - 2) * (n : ℝ) ^ (2 * (k - 2)) * h ^ ((k - 2) * n) *
        prob (bernMat p (Fin (n - (k - 2))) (Fin n)) WideNoThetaDefect := by
  have ht := prob_copyDefectStratum_event_le (n := n) (a := k - 2) (b := 0)
    hp0 hp1 hh hp hpc (HigherRemainder k (fun n => higherThirdStructuredEvent n k))
    (fun _ _ => WideNoThetaDefect) (by
      intro r c W hW hE
      have hdef := retainedCore_rankDefect r.val c.val W hW (by rw [r.property]; omega) hE.1
      have hdim : k - copyDefect r.val = 2 := by rw [r.property]; omega
      rw [hdim] at hdef
      exact ⟨hdef.1, hdef.2.1,
        no_higherThird_core_no_theta r.val c.val W hW.1 r.property hE.2⟩)
  rw [offCore_exponent hn (by omega)] at ht
  simpa only [Nat.add_zero, Nat.sub_zero, Nat.mul_zero, HigherStratumProbability] using ht

end
end NearFair.General
