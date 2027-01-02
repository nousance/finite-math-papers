module
public import Review.NearFair.General.HigherRemainderRate
public import Review.NearFair.HigherThirdBounds
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

theorem strictRate_rank_error_of_remainder {k : ℕ} {a b : ℝ}
    (Q : ∀ n : ℕ, (Fin n → Fin n → Bool) → Prop) (F : ℕ → ℝ → ℝ)
    (hforce : ∀ n (W : Fin n → Fin n → Bool), Q n W → (signMatrixRect W).rank + k ≤ n)
    (ha : 0 < a) (hab : a < b)
    (hS : UniformExp (fun n p => |prob (bernMat p (Fin n) (Fin n)) (Q n) - F n p|) a)
    (hO : StrictRate (fun n p => HigherOutsideProbability p k n Q) b) :
    StrictRate (fun n p => |R p k n - F n p|) b := by
  have hsum := strictRate_add (show StrictRate
    (fun n p => |prob (bernMat p (Fin n) (Fin n)) (Q n) - F n p|) b from ⟨a, ha, hab, hS⟩) hO
  apply strictRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_ hsum
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hO0 : 0 ≤ HigherOutsideProbability p k n Q :=
    (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).prob_nonneg _
  rw [R_eq_higherStructured_add_outside p k n Q (hforce n)]
  calc
    _ = |(prob (bernMat p (Fin n) (Fin n)) (Q n) - F n p) + HigherOutsideProbability p k n Q| := by
      congr 1
      ring
    _ ≤ _ := by
      simpa only [abs_of_nonneg hO0] using
        abs_add_le (prob (bernMat p (Fin n) (Fin n)) (Q n) - F n p) (HigherOutsideProbability p k n Q)

theorem uniformExp_higherSecond_structured_error {k : ℕ} (hk : 2 ≤ k) :
    UniformExp (fun n p => |prob (bernMat p (Fin n) (Fin n)) (higherSecondStructuredEvent n k) -
      (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k)|)
      ((9 / 8 : ℝ) * (1 / 2) ^ (k + 1)) := by
  obtain ⟨w, hw, hwc, N, hN⟩ := higherSecondStructured_uniform_exponential_error hk
  exact ⟨w, 1, hw, hwc, by norm_num, N, fun n hn p hp => by simpa using hN n hn p hp⟩

theorem uniformExp_higherThird_structured_error {k : ℕ} (hk : 2 ≤ k) :
    UniformExp (fun n p => |prob (bernMat p (Fin n) (Fin n)) (higherThirdStructuredEvent n k) -
      (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k +
        higherThirdSquareFirstMoment p n k)|) ((9 / 8 : ℝ) * (1 / 2) ^ (k + 1)) := by
  obtain ⟨w, hw, hwc, N, hN⟩ := higherThirdStructured_uniform_exponential_error hk
  exact ⟨w, 1, hw, hwc, by norm_num, N, fun n hn p hp => by simpa using hN n hn p hp⟩

end
end NearFair.General
