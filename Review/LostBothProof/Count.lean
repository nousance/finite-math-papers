module

public import Review.LostBothProof.Double
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

/-!
# The number of points of the staircase
-/

noncomputable section
open Finset
open scoped Classical Nat
namespace FiniteMath.LostBoth

/-- The number of points of the staircase: n^r/(r+1)! up to terms of lower order. -/
theorem stair_count {r : ℕ} (hr : 1 ≤ r) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |(Nat.card {q : Fin r → ℕ | ∑ i, q i + univ.sup q + 1 ≤ n} : ℝ) - (n:ℝ)^r / (r+1)!| ≤ C * (n:ℝ)^(r-1) := by
  let A : ℝ := r + loss r
  have A0 : 0 ≤ A := by positivity
  have f0 : (0:ℝ) < ((r+1)! : ℝ) := by positivity
  have f1 : (1:ℝ) ≤ ((r+1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (r+1)
  refine ⟨r * A * (1+A)^(r-1), fun n hn => ?_⟩
  have e : (Nat.card {q : Fin r → ℕ | ∑ i, q i + univ.sup q + 1 ≤ n}) = Fintype.card (Stair r n) :=
    Nat.card_eq_fintype_card (α := Stair r n)
  rw [e]
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  -- a^r - b^r ≤ r (a-b) a^(r-1)
  have diff {a b : ℝ} (hb : 0 ≤ b) (ab : b ≤ a) : a^r - b^r ≤ r * (a-b) * a^(r-1) := by
    have h1 := le_trans (le_abs_self _) (abs_pow_sub_pow_le a b r)
    rw [abs_of_nonneg (sub_nonneg.mpr ab), abs_of_nonneg hb, abs_of_nonneg (hb.trans ab), max_eq_left ab] at h1
    linarith
  have top : (n + A)^(r-1) ≤ (1+A)^(r-1) * (n:ℝ)^(r-1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hi : ((r+1)! : ℝ) * Fintype.card (Stair r n) ≤ ((n:ℝ) + r)^r := by exact_mod_cast stair_le (r := r) n
  have lo : ((n - loss r : ℕ) : ℝ)^r ≤ ((r+1)! : ℝ) * Fintype.card (Stair r n) := by exact_mod_cast stair_ge hr n
  have up1 : ((n:ℝ) + r)^r - (n:ℝ)^r ≤ r * A * ((1+A)^(r-1) * (n:ℝ)^(r-1)) := by
    have h1 := diff (a := (n:ℝ) + r) (b := n) (by positivity) (by simp)
    have h2 : ((n:ℝ) + r)^(r-1) ≤ (n + A)^(r-1) := pow_le_pow_left₀ (by positivity) (by simp [A]) _
    refine h1.trans ?_
    rw [add_sub_cancel_left]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by simp [A]) (by positivity)) (h2.trans top)
      (by positivity) (by positivity)
  have lo1 : (n:ℝ)^r - ((n - loss r : ℕ) : ℝ)^r ≤ r * A * ((1+A)^(r-1) * (n:ℝ)^(r-1)) := by
    have h0 : ((n - loss r : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
    have h1 := diff (a := (n:ℝ)) (b := ((n - loss r : ℕ) : ℝ)) (by positivity) h0
    have h2 : (n:ℝ)^(r-1) ≤ (n + A)^(r-1) := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h3 : (n:ℝ) - ((n - loss r : ℕ) : ℝ) ≤ A := by
      have : (n:ℝ) ≤ ((n - loss r : ℕ) : ℝ) + loss r := by exact_mod_cast (by omega : n ≤ n - loss r + loss r)
      simp only [A]; linarith [Nat.cast_nonneg (α := ℝ) r]
    refine h1.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) (h2.trans top)
      (by positivity) (by positivity)
  have key : |((r+1)! : ℝ) * Fintype.card (Stair r n) - (n:ℝ)^r| ≤ r * A * (1+A)^(r-1) * (n:ℝ)^(r-1) := by
    rw [abs_le]; constructor <;> linarith
  have : (Fintype.card (Stair r n) : ℝ) - (n:ℝ)^r / (r+1)! =
      (((r+1)! : ℝ) * Fintype.card (Stair r n) - (n:ℝ)^r) / (r+1)! := by field_simp
  rw [this, abs_div, abs_of_pos f0]
  exact (div_le_self (abs_nonneg _) f1).trans key

end FiniteMath.LostBoth
