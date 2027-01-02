module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Arithmetic in the two-strip estimate for an arbitrary fixed expansion depth.
Here h is the depth, K the loss on the smaller side, α + β the gap,
and a ≤ b the excesses left after the two pivot deletions.
-/

namespace RelativeStrips

def trim (h a b : ℕ) := min b (a + h)
def central (h x : ℕ) := (x + h) / (h + 1)
def tests (a x d : ℕ) := a + x - d
def surplus (α d₂ x d : ℕ) := α + d₂ + x - d

theorem rounding (h x : ℕ) (hh : 1 ≤ h) (hx : 1 ≤ x) :
    let d := central h x
    1 ≤ d ∧ x ≤ h * d + d ∧ h * d + d ≤ x + h ∧ 2 * d ≤ x + 1 := by
  let d := central h x
  have hq : h * d + d + (x + h) % (h + 1) = x + h := by
    simpa only [d, central, add_mul, one_mul] using Nat.div_add_mod (x + h) (h + 1)
  have hr : (x + h) % (h + 1) < h + 1 := Nat.mod_lt _ (by omega)
  have hd : 1 ≤ d := by
    by_contra! bad
    have hz : d = 0 := by omega
    rw [hz, Nat.mul_zero] at hq
    omega
  have step : d + h ≤ h * d + 1 := by
    have hstep := Nat.mul_le_mul_right (d - 1) hh
    rw [one_mul, Nat.mul_sub, Nat.mul_one] at hstep
    have : h ≤ h * d := by simpa using Nat.mul_le_mul_left h hd
    omega
  change 1 ≤ d ∧ x ≤ h * d + d ∧ h * d + d ≤ x + h ∧ 2 * d ≤ x + 1
  omega

theorem parameters (h a b : ℕ) (hh : 1 ≤ h) (ha : 1 ≤ a) (hab : a ≤ b) :
    let x := trim h a b
    let d := central h x
    a ≤ x ∧ 1 ≤ d ∧ d ≤ a ∧ 2 * (a - d) ≤ 2 * h * d ∧
      2 * (x - d) ≤ 2 * h * d := by
  let x := trim h a b
  let d := central h x
  have hl : a ≤ x := le_min hab (Nat.le_add_right a h)
  have hu : x ≤ a + h := min_le_right _ _
  have hr : 1 ≤ d ∧ x ≤ h * d + d ∧ h * d + d ≤ x + h ∧ 2 * d ≤ x + 1 :=
    rounding h x hh (ha.trans hl)
  have hd : d ≤ a := by
    by_contra! bad
    have h2 : 2 ≤ d := by omega
    have hp : h * 2 ≤ h * d := Nat.mul_le_mul_left h h2
    omega
  change a ≤ x ∧ 1 ≤ d ∧ d ≤ a ∧ 2 * (a - d) ≤ 2 * h * d ∧
      2 * (x - d) ≤ 2 * h * d
  rw [Nat.mul_assoc]
  omega

theorem margin (K α β h d₁ d₂ a b : ℕ) (hh : 1 ≤ h)
    (hg : h < K + α + β) (ha : 1 ≤ a) (hab : a ≤ b)
    (h₁ : a + d₁ = K + α) (h₂ : b + d₂ = K + β) :
    let x := trim h a b
    let d := central h x
    let P := surplus α d₂ x d
    let A := tests a x d
    d₁ + d₂ + A = K + P ∧ h ≤ P ∧ α + d₂ ≤ P ∧
      x ≤ 2 * P + 1 ∧ a ≤ 3 * P ∧ A ≤ 4 * P ∧ (P = h → d ≤ 2 * h + 1) := by
  let x := trim h a b
  let d := central h x
  have hl : a ≤ x := le_min hab (Nat.le_add_right a h)
  have hu : h < α + d₂ + x := by unfold x trim; omega
  have hr : 1 ≤ d ∧ x ≤ h * d + d ∧ h * d + d ≤ x + h ∧ 2 * d ≤ x + 1 :=
    rounding h x hh (ha.trans hl)
  have he : h + d ≤ α + d₂ + x := by
    by_cases h2 : 2 ≤ d
    · have hp := Nat.mul_le_mul_left h h2
      omega
    · omega
  change d₁ + d₂ + tests a x d = K + surplus α d₂ x d ∧
    h ≤ surplus α d₂ x d ∧ α + d₂ ≤ surplus α d₂ x d ∧
    x ≤ 2 * surplus α d₂ x d + 1 ∧ a ≤ 3 * surplus α d₂ x d ∧
    tests a x d ≤ 4 * surplus α d₂ x d ∧ (surplus α d₂ x d = h → d ≤ 2 * h + 1)
  dsimp only [tests, surplus]
  omega

/-- A lower bound for the saving after reconstruction and both strips.
The error ε stands for the entire fractional loss in the strip estimate. -/
theorem exponent (n K α β d d₁ d₂ A P ε : ℝ)
    (hK : 0 ≤ K) (hn : K + α + β ≤ n) (hd : 0 ≤ d)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h₁ : d₁ ≤ K + α)
    (h₂ : 0 ≤ d₂) (h₂P : α + d₂ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ 4 * P)
    (h : d₁ + d₂ + A = K + P) (hε : 0 ≤ ε) (he : ε ≤ 1) :
    n * K + (n * (1 - 4 * ε) - 6 * (K + α + β)) * P ≤
      (n - α) * d₁ + (n - β) * d₂ - d₁ * d₂ +
        (1 - ε) * (n - (K + α + β) + d) * A := by
  have hG : 0 ≤ K + α + β := by linarith
  have h₃ := mul_le_mul_of_nonneg_right (show d₁ ≤ K + α + β by linarith)
    (add_nonneg hα h₂)
  have h₄ := mul_le_mul_of_nonneg_left h₂P hG
  have h₅ := mul_le_mul_of_nonneg_right (show β ≤ K + α + β by linarith) h₂
  have h₆ := mul_le_mul_of_nonneg_left (show d₂ ≤ P by linarith) hG
  have h₇ := mul_le_mul_of_nonneg_left hAP hG
  have h₈ := mul_le_mul_of_nonneg_left hAP (mul_nonneg (hG.trans hn) hε)
  have h₉ := mul_nonneg (mul_nonneg hε hG) hA
  have h₁₀ := mul_nonneg (mul_nonneg (sub_nonneg.mpr he) hd) hA
  nlinarith only [h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, congrArg (n * ·) h]

end RelativeStrips
