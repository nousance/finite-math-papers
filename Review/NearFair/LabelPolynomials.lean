module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The second and third label-count polynomial identities at corank two

These equalities simplify the canonical label counts for all matrix sizes,
including the small sizes where some of the binomial coefficients vanish.
They do not assert that the labels exhaust the rank-defect event.
-/

namespace NearFair

theorem pair_four_choose_identity (n : ℕ) :
    n.choose 2 * (n - 1).choose 4 = 15 * n.choose 6 + 10 * n.choose 5 := by
  cases n with
  | zero => norm_num [Nat.choose]
  | succ n =>
    cases n with
    | zero => norm_num [Nat.choose]
    | succ n =>
      have h6 := Nat.choose_mul (n := n + 2) (k := 6) (s := 2) (by decide)
      have h5 := Nat.choose_mul (n := n + 2) (k := 5) (s := 2) (by decide)
      norm_num at h6 h5
      change (n + 2).choose 6 * 15 = (n + 2).choose 2 * n.choose 4 at h6
      change (n + 2).choose 5 * 10 = (n + 2).choose 2 * n.choose 3 at h5
      change (n + 2).choose 2 * (n + 1).choose 4 =
        15 * (n + 2).choose 6 + 10 * (n + 2).choose 5
      rw [Nat.choose_succ_succ n 3]
      nlinarith [h6, h5]

theorem pair_six_choose_identity (n : ℕ) :
    n.choose 2 * (n - 1).choose 6 = 28 * n.choose 8 + 21 * n.choose 7 := by
  cases n with
  | zero => norm_num [Nat.choose]
  | succ n =>
    cases n with
    | zero => norm_num [Nat.choose]
    | succ n =>
      have h8 := Nat.choose_mul (n := n + 2) (k := 8) (s := 2) (by decide)
      have h7 := Nat.choose_mul (n := n + 2) (k := 7) (s := 2) (by decide)
      norm_num at h8 h7
      change (n + 2).choose 8 * 28 = (n + 2).choose 2 * n.choose 6 at h8
      change (n + 2).choose 7 * 21 = (n + 2).choose 2 * n.choose 5 at h7
      change (n + 2).choose 2 * (n + 1).choose 6 =
        28 * (n + 2).choose 8 + 21 * (n + 2).choose 7
      rw [Nat.choose_succ_succ n 5]
      nlinarith [h8, h7]

/-- The two-sided count of a signed copy pair and a four-circuit. -/
theorem second_count_polynomial (n : ℕ) :
    32 * (n.choose 2 * (n - 1).choose 4) =
      480 * n.choose 6 + 320 * n.choose 5 := by
  rw [pair_four_choose_identity]
  ring

/-- The two-sided count of a signed pair and six-circuit, together with
the 480 theta spaces on each six-set on each side. -/
theorem third_count_polynomial (n : ℕ) :
    128 * (n.choose 2 * (n - 1).choose 6) + 960 * n.choose 6 =
      3584 * n.choose 8 + 2688 * n.choose 7 + 960 * n.choose 6 := by
  rw [pair_six_choose_identity]
  ring

end NearFair
