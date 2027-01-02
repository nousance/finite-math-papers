module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # A marked column replacement

Finite inequalities in Section 4 of The second term. The columns are arbitrary
words in X, with independent laws w i. A mark q is counted once when there exists
a witness v meeting the requirements for that mark. In particular the reverse
estimate does not assume that both matrices have the same selected witness.
All weights may be unnormalised. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionSwitch

open Finset Function
open scoped Classical

variable {ι X Q V : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Q]

def mass (p : X → ℝ) (E : X → Prop) : ℝ :=
  ∑ x, if E x then p x else 0

def weight (w : ι → X → ℝ) (A : ι → X) : ℝ :=
  ∏ i, w i (A i)

def marked (w : ι → X → ℝ) (E : Q → (ι → X) → Prop) : ℝ :=
  ∑ q, mass (weight w) (E q)

/-- A mark needs only one witness, regardless of multiplicity. -/
def hasMark (ok : (ι → X) → Prop) (fits : Q → V → Prop)
    (hit : Q → V → X → Prop) (q : Q) (A : ι → X) : Prop :=
  ok A ∧ ∃ v, fits q v ∧ ∀ i, hit q v (A i)

/-- Exchanging one column with a fresh word is a weighted involution. -/
theorem exchange (w : ι → X → ℝ) (ν : X → ℝ) (i : ι) (F : (ι → X) → X → ℝ) :
    (∑ A, weight w A * ∑ y, ν y * F A y) =
    ∑ B, weight (update w i ν) B * ∑ x, w i x * F (update B i x) (B i) := by
  sorry

/-- Fixed index. The two tests can use different witnesses on the two sides. -/
theorem one_step (w : ι → X → ℝ) (ν : X → ℝ) (i : ι)
    (ok : (ι → X) → Prop) (fits : Q → V → Prop) (hit : Q → V → X → Prop)
    (can : Q → (ι → X) → ι → Prop) (a b d : ℝ)
    (hw : ∀ j x, 0 ≤ w j x) (hn : ∀ y, 0 ≤ ν y)
    (hlo : ∀ q v, fits q v → a ≤ mass ν (hit q v))
    (hhi : ∀ q v, fits q v → mass (w i) (hit q v) ≤ b)
    (hloss : ∀ q A, hasMark ok fits hit q A → can q A i →
      mass ν (fun y => ¬ok (update A i y)) ≤ d)
    (hspan : ∀ q A, hasMark ok fits hit q A → can q A i →
      ∀ v, fits q v → (∀ j, j ≠ i → hit q v (A j)) → hit q v (A i)) :
    (a - d) * marked w (fun q A => hasMark ok fits hit q A ∧ can q A i) ≤
      b * marked (update w i ν) (hasMark ok fits hit) := by
  sorry

/-- Simultaneous sum over original columns, with a separate mass for exceptions. -/
theorem many_steps (w : ι → X → ℝ) (ν : X → ℝ) (I : Finset ι)
    (ok : (ι → X) → Prop) (fits : Q → V → Prop) (hit : Q → V → X → Prop)
    (can : Q → (ι → X) → ι → Prop) (bad : Q → (ι → X) → Prop) (a b d k : ℝ)
    (hw : ∀ j x, 0 ≤ w j x) (hn : ∀ y, 0 ≤ ν y) (hda : d ≤ a) (hk : 0 ≤ k)
    (hcount : ∀ q A, hasMark ok fits hit q A → ¬bad q A →
      k ≤ ((I.filter (can q A)).card : ℝ))
    (hlo : ∀ q v, fits q v → a ≤ mass ν (hit q v))
    (hhi : ∀ i ∈ I, ∀ q v, fits q v → mass (w i) (hit q v) ≤ b)
    (hloss : ∀ i ∈ I, ∀ q A, hasMark ok fits hit q A → can q A i →
      mass ν (fun y => ¬ok (update A i y)) ≤ d)
    (hspan : ∀ i ∈ I, ∀ q A, hasMark ok fits hit q A → can q A i →
      ∀ v, fits q v → (∀ j, j ≠ i → hit q v (A j)) → hit q v (A i)) :
    (a - d) * k * (marked w (hasMark ok fits hit) - marked w bad) ≤
      b * ∑ i ∈ I, marked (update w i ν) (hasMark ok fits hit) := by
  sorry

end FiniteMath.Verification.ExpansionSwitch
