module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.MarginCostProof.Answer

@[expose] public section

/-! # The probability of the line sums of a binary table

Paper 8, Lemma 3.1 and Lemma 3.2. The entries of an M by n table are independent
with probability p of a one, and p lies between η and 1 - η. An error e^{o(n)}
as M grows, uniformly for n ≥ M and in p, is written with ε and a cutoff
depending only on η and ε. -/

noncomputable section
namespace FiniteMath.Verification.MarginCost
open Finset MeasureTheory
open scoped Real Classical

/-- Row sums r and column sums t. -/
def HasSums {M n : ℕ} (Y : Fin M → Fin n → Bool) (r : Fin M → ℕ) (t : Fin n → ℕ) : Prop :=
  (∀ i, #{j | Y i j = true} = r i) ∧ ∀ j, #{i | Y i j = true} = t j

/-- The probability of one table under independent entries. -/
def weight {M n : ℕ} (p : ℝ) (Y : Fin M → Fin n → Bool) : ℝ :=
  ∏ i, ∏ j, if Y i j then p else 1 - p

/-- The probability of prescribed line sums. -/
def prob {M n : ℕ} (p : ℝ) (r : Fin M → ℕ) (t : Fin n → ℕ) : ℝ :=
  ∑ Y : Fin M → Fin n → Bool, if HasSums Y r t then weight p Y else 0

/-- The normalizing factor B(M), with variance σ² = p (1 - p). -/
def B (p : ℝ) (M n : ℕ) : ℝ :=
  (2 * π * (p * (1 - p)) * M) ^ (-(n : ℝ) / 2) * (2 * π * (p * (1 - p)) * n) ^ (-(M : ℝ) / 2)

/-- The modulus of 1 - p + p exp(2πix) on the circle of length one. -/
def K (p : ℝ) (x : UnitAddCircle) : ℝ :=
  ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * (AddCircle.toCircle x : ℂ)‖

/-- One column phase is integrated out. -/
def Psi {M : ℕ} (p : ℝ) (y : Fin M → UnitAddCircle) : ℝ :=
  ∫ u : UnitAddCircle, ∏ i, K p (y i + u)

lemma prob_same {M n : ℕ} (p : ℝ) (r : Fin M → ℕ) (t : Fin n → ℕ) :
    prob p r t = _root_.MarginCost.Answer.prob p r t :=
  sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl

/-- Lemma 3.1, Part 1. Arbitrary prescribed line sums. -/
theorem cost_upper {η ε : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ (r : Fin M → ℕ) (t : Fin n → ℕ), prob p r t ≤ B p M n * Real.exp (ε * n) := by
  simp only [prob_same]
  exact (_root_.MarginCost.Answer.cost_upper hη hε)

/-- Lemma 3.1, Part 2. Equal row sums pn = a, and column sums whose deviations from
pM are of smaller order than the square root of M. -/
theorem cost_lower {η ε : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ δ > 0, ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a : ℕ, (a : ℝ) = p * n → ∀ t : Fin n → ℕ, ∑ j, t j = a * M →
        (∀ j, |(t j : ℝ) - p * M| ≤ δ * Real.sqrt M) →
          B p M n * Real.exp (-(ε * n)) ≤ prob p (fun _ : Fin M => a) t := by
  simp only [prob_same]
  exact (_root_.MarginCost.Answer.cost_lower hη hε)

/-- The probability of regularity, stated after Lemma 3.1. -/
theorem regular_cost {η ε : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * M →
        B p M n * Real.exp (-(ε * n)) ≤ prob p (fun _ : Fin M => a) (fun _ : Fin n => c) ∧
        prob p (fun _ : Fin M => a) (fun _ : Fin n => c) ≤ B p M n * Real.exp (ε * n) := by
  simp only [prob_same]
  exact (_root_.MarginCost.Answer.regular_cost hη hε)

/-- Lemma 3.2. -/
theorem phase_integral {η ε : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∫ y : Fin M → UnitAddCircle, (Psi p y + 2 * (M : ℝ) ^ (-10 : ℤ)) ^ n ≤
        B p M n * Real.exp (ε * n) := by
  exact (_root_.MarginCost.Answer.phase_integral hη hε)

/-- An exact lower bound behind Part 2, valid in every size: with equal row sums the
probability is at least the product of the binomial probabilities of all lines. -/
theorem exact_lower {M n a : ℕ} (ha : 0 < a) (han : a < n) (t : Fin n → ℕ)
    (ht : ∀ j, t j ≤ M) (hs : ∑ j, t j = a * M) {p : ℝ} (hp : p = a / n) :
    (n.choose a * p ^ a * (1 - p) ^ (n - a)) ^ M *
        ∏ j, ((M.choose (t j) : ℝ) * p ^ t j * (1 - p) ^ (M - t j)) ≤
      prob p (fun _ : Fin M => a) t := by
  rw [prob_same]
  exact _root_.MarginCost.Answer.exact_lower ha han t ht hs hp

end FiniteMath.Verification.MarginCost
