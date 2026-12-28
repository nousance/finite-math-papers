module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification

open Module Finset
open scoped Classical

namespace SignedLifts

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m d k s : ℕ}

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

/-- Each space spanned by signs occurs once. Retain those of codimension d
with exactly half the maximal sign count in their dimension. -/
def sections (m d : ℕ) : Finset (Space m) :=
  let words := (univ : Finset (Fin m → Bool))
  let spaces := words.powerset.image fun S : Finset (Fin m → Bool) =>
    Submodule.span ℝ (signs '' (S : Set (Fin m → Bool)))
  spaces.filter fun V => finrank ℝ V + d = m ∧
    2 * (words.filter fun y => signs y ∈ V).card = 2 ^ finrank ℝ V

def SameBlock (V : Space m) (i j : Fin m) : Prop :=
  (∀ x ∈ V, x i = x j) ∨ (∀ x ∈ V, x i = -x j)

/-- All labels are active and no two coordinate functions are signed copies. -/
def cores (s r : ℕ) : Finset (Space s) :=
  (sections s r).filter fun V =>
    (∀ i, Pi.single i (1 : ℝ) ∉ V) ∧ ∀ i j, SameBlock V i j → i = j

/-- A partition into k blocks with one relative sign per label.
P sends a label to the least member of its block. Representatives
have positive orientation. -/
abbrev Signing (m k : ℕ) :=
  {q : (Fin m → Fin m) × (Fin m → Bool) //
    let P := q.1
    (∀ i, P i ≤ i) ∧ (∀ i, P (P i) = P i) ∧
      (univ.image P).card = k ∧ ∀ i, q.2 (P i) = true}

/-- Number representatives in increasing order. -/
def representative (q : Signing m k) (j : Fin k) : Fin m :=
  ((univ.image q.val.1).orderIsoOfFin q.property.2.2.1 j).val

abbrev ActiveSet (k s : ℕ) := ↥(powersetCard s (univ : Finset (Fin k)))

/-- Fix a numbering of each selected subset, so it contributes only once. -/
def selected (A : ActiveSet k s) (j : Fin s) : Fin k :=
  ((equivFinOfCardEq (mem_powersetCard.mp A.property).2).symm j).val

/-- A core of defect r and size s on s of the k representatives. -/
abbrev PlacedCore (k r : ℕ) :=
  Σ s : Fin (k + 1), ActiveSet k s.val × ↥(cores s.val r)

/-- After deleting d−r copies, m−d+r representatives remain. -/
abbrev Records (m d : ℕ) :=
  Σ r : Fin (d + 1), Signing m (m - d + r.val) × PlacedCore (m - d + r.val) r.val

/-- Impose the signed copies and the core equations. Representatives
outside the selected subset have no further constraints. -/
def Allows (p : Records m d) (x : Fin m → ℝ) : Prop :=
  let ⟨_, q, _, A, T⟩ := p
  (∀ i, x i = signs q.val.2 i * x (q.val.1 i)) ∧
    (fun j => x (representative q (selected A j))) ∈ T.val

def blockRep (p : Records m d) : Fin m → Fin m := p.2.1.val.1

end SignedLifts

open SignedLifts

/-- Signed lifting is bijective. The original coordinate functions recover
the partition, and every weight is evaluated on the full labelled space. -/
theorem signed_lift_equivalence :
    ∀ m d : ℕ, ∃ E : Records m d ≃ ↥(sections m d),
      (∀ p x, x ∈ (E p).val ↔ Allows p x) ∧
      (∀ p i j, SameBlock (E p).val i j ↔ blockRep p i = blockRep p j) ∧
      ∀ (B : Type) [AddCommMonoid B] (f : Space m → B),
        (∑ V ∈ sections m d, f V) = ∑ p : Records m d, f (E p).val := by
  sorry

end FiniteMath.Boundary.Verification
end
