module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification

open Module Finset
open scoped Classical

namespace SignCores

/-- An allowed space on m labelled coordinates. Its codimension is the
dimension of the relation space. -/
abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

/-- The accepted sign vectors span the space and attain half the maximal
sign count in its dimension, equivalently fair mass 2^(-(d+1)). -/
def HalfSection (d : ℕ) (V : Space m) : Prop :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧ ∀ i, x i = 1 ∨ x i = -1} = V ∧
  finrank ℝ V + d = m ∧
  2 * ((univ : Finset (Fin m → Bool)).filter fun y =>
    (fun i => if y i then (1 : ℝ) else -1) ∈ V).card = 2 ^ finrank ℝ V

/-- Every label is active and distinct coordinate functions never agree
on the whole space, even after a sign change. -/
def IsCore (r : ℕ) (V : Space m) : Prop :=
  HalfSection r V ∧ (∀ i, Pi.single i (1 : ℝ) ∉ V) ∧
    ∀ i j, ((∀ x ∈ V, x i = x j) ∨ (∀ x ∈ V, x i = -x j)) → i = j

/-- Each triple gives the reduced defect, number of active labels and
count on that fixed labelled set, including orientations. -/
def rows : List (ℕ × ℕ × ℕ) :=
  [(1, 5, 80), (2, 6, 1440), (3, 7, 13440), (4, 8, 26880),
   (2, 8, 26880), (3, 8, 161280)]

/-- A lift uses m−d+r blocks, signs for the d−r deleted members and
a choice of s active representatives. -/
def liftCount (m d : ℕ) : ℕ :=
  (rows.map fun (r, s, u) =>
    if r ≤ d then 2 ^ (d - r) * Nat.stirlingSecond m (m - d + r) *
      ((m - d + r).choose s * u) else 0).sum

end SignCores

open SignCores

/-- The six core counts on fixed labels, with zero for all other sizes
and defects. The finite set includes each subspace exactly once. -/
theorem six_core_counts :
    ∀ s r : ℕ, ∃ L : Finset (Space s), (∀ V, V ∈ L ↔ IsCore r V) ∧
      L.card = (rows.map fun (a, b, u) => if s = b ∧ r = a then u else 0).sum := by
  sorry

/-- The total number of sign-spanned spaces at the half-mass threshold,
including all placements, signed copies and inactive coordinates. -/
theorem signed_lift_count :
    ∀ m d : ℕ, ∃ L : Finset (Space m), (∀ V, V ∈ L ↔ HalfSection d V) ∧
      L.card = liftCount m d := by
  sorry

/-- The five-label cores are precisely the signed equations whose
coefficient magnitudes are 2,1,1,1,1. -/
theorem five_label_core :
    ∀ V : Space 5, IsCore 1 V ↔
      ∃ (i : Fin 5) (ε : Fin 5 → ℝ), (∀ j, ε j = 1 ∨ ε j = -1) ∧
        ∀ x : Fin 5 → ℝ, x ∈ V ↔ 2 * ε i * x i = ∑ j ∈ univ.erase i, ε j * x j := by
  sorry

/-- The doubled coefficient is detected by allowing one zero at its
label and requiring signs everywhere else. -/
theorem five_label_doubled :
    ∀ (V : Space 5) (i : Fin 5),
      IsCore 1 V ∧ (∃ x ∈ V, x i = 0 ∧ ∀ j, j ≠ i → x j = 1 ∨ x j = -1) ↔
        ∃ ε : Fin 5 → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
          ∀ x : Fin 5 → ℝ, x ∈ V ↔ 2 * ε i * x i = ∑ j ∈ univ.erase i, ε j * x j := by
  sorry

end FiniteMath.Boundary.Verification
end
