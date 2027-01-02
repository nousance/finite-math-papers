module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Optimal conditional sampling on a finite union of witnesses

Let p be a probability mass function on a finite space Ω. The target is p
conditioned on F. A witness i accepts the event A i. Witnesses can overlap,
and do not have to imply F. Choose i with probability proportional to its
mass, then condition p on A i. If the total witness mass is positive and at
most p(F), this procedure is optimal in total variation among all probability
laws supported on the union. In the matrix application, the inequality on
the total mass is proved separately, on paper.
-/

noncomputable section
namespace FiniteMath.Review.ExpansionSampling

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]

def law (p : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def mass (p : Ω → ℝ) (F : Ω → Bool) : ℝ :=
  ∑ x, if F x then p x else 0

def conditional (p : Ω → ℝ) (F : Ω → Bool) (x : Ω) : ℝ :=
  (if F x then p x else 0) / mass p F

def count (A : ι → Ω → Bool) (x : Ω) : ℕ :=
  ∑ i, if A i x then 1 else 0

def totalMass (p : Ω → ℝ) (A : ι → Ω → Bool) : ℝ :=
  ∑ i, mass p (A i)

def mixture (p : Ω → ℝ) (A : ι → Ω → Bool) (x : Ω) : ℝ :=
  ∑ i, (mass p (A i) / totalMass p A) * conditional p (A i) x

def missed (p : Ω → ℝ) (F : Ω → Bool) (A : ι → Ω → Bool) : ℝ :=
  ∑ x, if count A x = 0 then conditional p F x else 0

def tv (u v : Ω → ℝ) : ℝ :=
  (∑ x, |u x - v x|) / 2

def supported (q : Ω → ℝ) (A : ι → Ω → Bool) : Prop :=
  ∀ x, count A x = 0 → q x = 0

def uncovered (p : Ω → ℝ) (F : Ω → Bool) (A : ι → Ω → Bool) : ℝ :=
  ∑ x, if count A x = 0 then (if F x then p x else 0) else 0

def outside (p : Ω → ℝ) (F : Ω → Bool) (A : ι → Ω → Bool) : ℝ :=
  ∑ x, if count A x = 0 then 0 else (if F x then 0 else p x)

def pairMass (p : Ω → ℝ) (A : ι → Ω → Bool) : ℝ :=
  ∑ x, p x * ((count A x).choose 2 : ℝ)

/-- The overcount in the sum of witness masses is controlled by pairs and
the witnesses outside the target. The left inequality needs no disjointness. -/
theorem signed_error (p : Ω → ℝ) (F : Ω → Bool) (A : ι → Ω → Bool)
    (hp : law p) :
    0 ≤ uncovered p F A - (mass p F - totalMass p A) ∧
    uncovered p F A - (mass p F - totalMass p A) ≤ outside p F A + pairMass p A := by
  sorry

/-- The probability of a point under the mixture counts every accepting witness. -/
theorem mixture_formula (p : Ω → ℝ) (A : ι → Ω → Bool)
    (hA : ∀ i, 0 < mass p (A i)) (x : Ω) :
    mixture p A x = p x * count A x / totalMass p A := by
  sorry

/-- The normalized union mixture minimizes total variation, with an explicit value. -/
theorem tv_optimal (p : Ω → ℝ) (F : Ω → Bool) (A : ι → Ω → Bool)
    (hp : law p) (hA : ∀ i, 0 < mass p (A i))
    (ht : 0 < totalMass p A) (hdom : totalMass p A ≤ mass p F) :
    law (conditional p F) ∧ law (mixture p A) ∧ supported (mixture p A) A ∧
    tv (conditional p F) (mixture p A) = missed p F A ∧
    ∀ q : Ω → ℝ, law q → supported q A →
      tv (conditional p F) (mixture p A) ≤ tv (conditional p F) q := by
  sorry

end FiniteMath.Review.ExpansionSampling
end
