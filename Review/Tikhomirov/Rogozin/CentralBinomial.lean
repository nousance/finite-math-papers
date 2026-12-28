module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The middle binomial coefficient

`choose k (k / 2) ^ 2 * (k + 1) ≤ 4 ^ k` for every `k`, that is
`choose k (k / 2) / 2 ^ k ≤ 1 / √(k + 1)`. The proof is the classical induction
for `centralBinom n ^ 2 * (3 * n + 1) ≤ 16 ^ n`.
-/

namespace Tikhomirov.Rogozin

/-- `C(2n, n)² (3n + 1) ≤ 16ⁿ`. -/
theorem centralBinom_sq_mul_le (n : ℕ) : n.centralBinom ^ 2 * (3 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have hpos : 0 < (n + 1) ^ 2 * (3 * n + 1) := by positivity
    have hpoly : 16 * (n + 1) ^ 2 * (3 * n + 1) = 4 * (2 * n + 1) ^ 2 * (3 * n + 4) + 4 * n := by
      ring
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (n + 1) ^ 2 * (3 * n + 1) * ((n + 1).centralBinom ^ 2 * (3 * (n + 1) + 1))
        = ((n + 1) * (n + 1).centralBinom) ^ 2 * ((3 * n + 1) * (3 * n + 4)) := by ring
      _ = (2 * (2 * n + 1) * n.centralBinom) ^ 2 * ((3 * n + 1) * (3 * n + 4)) := by rw [h]
      _ = (n.centralBinom ^ 2 * (3 * n + 1)) * (4 * (2 * n + 1) ^ 2 * (3 * n + 4)) := by ring
      _ ≤ 16 ^ n * (4 * (2 * n + 1) ^ 2 * (3 * n + 4)) := Nat.mul_le_mul_right _ ih
      _ ≤ 16 ^ n * (16 * (n + 1) ^ 2 * (3 * n + 1)) :=
          Nat.mul_le_mul_left _ (by rw [hpoly]; exact Nat.le_add_right _ _)
      _ = (n + 1) ^ 2 * (3 * n + 1) * 16 ^ (n + 1) := by ring

/-- `C(k, ⌊k/2⌋)² (k + 1) ≤ 4ᵏ`. -/
theorem choose_half_sq_mul_le (k : ℕ) : (k.choose (k / 2)) ^ 2 * (k + 1) ≤ 4 ^ k := by
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · have h1 : 2 * n / 2 = n := by omega
    rw [h1, ← Nat.centralBinom_eq_two_mul_choose]
    calc n.centralBinom ^ 2 * (2 * n + 1) ≤ n.centralBinom ^ 2 * (3 * n + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ n := centralBinom_sq_mul_le n
      _ = 4 ^ (2 * n) := by rw [pow_mul]; norm_num
  · have h1 : (2 * n + 1) / 2 = n := by omega
    rw [h1]
    have h2 : (n + 1).centralBinom = 2 * (2 * n + 1).choose n := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have h : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
      rw [h, Nat.choose_succ_succ', Nat.choose_symm_half]
      ring
    have h3 := centralBinom_sq_mul_le (n + 1)
    rw [h2] at h3
    have h4 : (16 : ℕ) ^ (n + 1) = 4 * 4 ^ (2 * n + 1) := by
      have h16 : (16 : ℕ) = 4 ^ 2 := by norm_num
      rw [h16, ← pow_mul]
      ring
    refine Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 4)
    calc 4 * ((2 * n + 1).choose n ^ 2 * (2 * n + 1 + 1))
        = (2 * (2 * n + 1).choose n) ^ 2 * (2 * n + 2) := by ring
      _ ≤ (2 * (2 * n + 1).choose n) ^ 2 * (3 * (n + 1) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ (n + 1) := h3
      _ = 4 * 4 ^ (2 * n + 1) := h4

end Tikhomirov.Rogozin
