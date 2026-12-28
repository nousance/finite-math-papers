module

public import Review.ExpansionProof.CubeMean

@[expose] public section

/-! # Finite error bounds for the typical section size and its mean -/

noncomputable section
namespace FiniteMath.Boundary.Cube

open Finset
open scoped Classical

variable {m : ℕ} {ρ δ : ℝ}

def exception (x : Sample m (m+1)) : Prop := ¬full (mat x) ∨ hasColPair x
def pairEvent (x : Sample m (m+1)) : Prop := full (mat x) ∧ hasColPair x

def loss (x : Sample m (m+1)) : ℝ :=
  (charged x).card + (2 * (m : ℝ) + 1) * (if exception x then 1 else 0)

/-- Outside the exception, the excess is exactly the number of charged vertices.
On the exception, X costs at most twice the number of rows. -/
theorem pointwise (x : Sample m (m+1)) :
    (if cubeS x ≠ cubeX x then (1 : ℝ) else 0) ≤ loss x ∧
    |(cubeS x : ℝ) - (cubeX x + (2 : ℝ)^m * (if pairEvent x then 1 else 0))| ≤ loss x := by
  have hx : (cubeX x : ℝ) ≤ 2 * m := by
    have h : zeroFreeRows x ≤ m := by
      simpa [zeroFreeRows] using card_le_univ (univ.filter fun i => ∀ j, x j i ≠ 0)
    exact_mod_cast Nat.mul_le_mul_left 2 h
  by_cases h : full (mat x)
  · by_cases hp : hasColPair x
    · simp only [loss, charged, exception, pairEvent, h, hp, and_self, or_true, ite_true,
        card_empty, Nat.cast_zero, zero_add, mul_one]
      rw [card_of_pair h hp, Nat.cast_pow, Nat.cast_ofNat]
      constructor
      · split <;> linarith [Nat.cast_nonneg (α := ℝ) m]
      · rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (cubeX x)]
    · let k := ((sectionBits x).filter fun b => ¬existing x b).card
      have he : cubeS x = cubeX x + k := card_split h
      simp only [loss, charged, exception, pairEvent, h, hp, and_false, not_true, or_self,
        ite_true, ite_false, mul_zero, add_zero, he, Nat.cast_add]
      change (if cubeX x + k ≠ cubeX x then (1 : ℝ) else 0) ≤ k ∧
        |(cubeX x : ℝ) + k - cubeX x| ≤ k
      constructor
      · split
        · have hk : 1 ≤ k := by omega
          exact_mod_cast hk
        · exact Nat.cast_nonneg _
      · rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
  · simp only [loss, charged, exception, pairEvent, h, false_and, not_false_eq_true,
      true_or, ite_true, ite_false, mul_one, mul_zero, add_zero]
    change (if cubeS x ≠ cubeX x then (1 : ℝ) else 0) ≤ (cubeS x : ℝ) + (2*m + 1) ∧
      |(cubeS x : ℝ) - cubeX x| ≤ (cubeS x : ℝ) + (2*m + 1)
    have hs := Nat.cast_nonneg (α := ℝ) (cubeS x)
    have hz := Nat.cast_nonneg (α := ℝ) (cubeX x)
    constructor
    · split <;> linarith
    · rw [abs_le]
      constructor <;> linarith

theorem expected_loss (ρ δ : ℝ) (m : ℕ) :
    ∑ x : Sample m (m+1), weight ρ (pos ρ δ) (neg ρ δ) x * loss x =
      chargeMean ρ δ m + (2 * (m : ℝ) + 1) * prob ρ (pos ρ δ) (neg ρ δ) (exception (m := m)) := by
  simp only [loss, mul_add, sum_add_distrib, chargeMean, prob_eq_sum, mul_sum]
  congr 1
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem finite_error (hρ : 0 ≤ ρ) (hp : 0 ≤ pos ρ δ) (hn : 0 ≤ neg ρ δ)
    (m : ℕ) :
    let P := prob ρ (pos ρ δ) (neg ρ δ) (pairEvent (m := m))
    let L := chargeMean ρ δ m +
      (2 * (m : ℝ) + 1) * prob ρ (pos ρ δ) (neg ρ δ) (exception (m := m))
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m+1) => cubeS x ≠ cubeX x) ≤ L ∧
      |cubeMean ρ δ m - (2 * (m : ℝ) * (1-ρ)^(m+1) + 2^m * P)| ≤ L := by
  dsimp only
  rw [← expected_loss]
  constructor
  · rw [prob_eq_sum]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hρ hp hn x)
    exact le_trans (le_of_eq (by congr 1)) (pointwise x).1
  · rw [← expected_X, cubeMean, prob_eq_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [mul_left_comm ((2 : ℝ)^m), ← mul_add, ← mul_sub, abs_mul,
      abs_of_nonneg (weight_nonneg hρ hp hn x)]
    exact mul_le_mul_of_nonneg_left (pointwise x).2 (weight_nonneg hρ hp hn x)

end FiniteMath.Boundary.Cube
end
