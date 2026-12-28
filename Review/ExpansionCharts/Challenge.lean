module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic
-- Use the same EquivLike instance for linear equivalences as the solution.
public import Mathlib.LinearAlgebra.DFinsupp

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.SignCharts

open Module Finset
open scoped Classical

/-!
# Coordinate charts of reduced sign sections

A chart reads k independent coordinates from a real subspace. Its inverse
expresses the remaining coordinates as linear forms in the k inputs.
The normal forms below are identities on all real inputs.
-/

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m k : ℕ} {V : Space m}

def IsSign (t : ℝ) : Prop := t = 1 ∨ t = -1

/-- The sign vectors span V and attain half the maximal count in its
dimension. Every label is active and no two are signed copies. -/
def IsCore (V : Space m) : Prop :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧ ∀ i, IsSign (x i)} = V ∧
  2 * ((univ : Finset (Fin m → Bool)).filter fun y =>
    (fun i => if y i then (1 : ℝ) else -1) ∈ V).card = 2 ^ finrank ℝ V ∧
  (∀ i, Pi.single i (1 : ℝ) ∉ V) ∧
  ∀ i j, ((∀ x ∈ V, x i = x j) ∨ (∀ x ∈ V, x i = -x j)) → i = j

/-- I lists the input labels. Reading their values gives the isomorphism R. -/
def Reads (I : Fin k ↪ Fin m) (R : V ≃ₗ[ℝ] (Fin k → ℝ)) : Prop :=
  ∀ (x : V) j, R x j = x.val (I j)

def outputs (I : Fin k ↪ Fin m) : Finset (Fin m) := (univ.image I)ᶜ

def row (R : V ≃ₗ[ℝ] (Fin k → ℝ)) (i : Fin m) (x : Fin k → ℝ) : ℝ :=
  (R.symm x).val i

def coefficient (R : V ≃ₗ[ℝ] (Fin k → ℝ)) (i : Fin m) (j : Fin k) : ℝ :=
  row R i (Pi.single j 1)

def uses (R : V ≃ₗ[ℝ] (Fin k → ℝ)) (i : Fin m) : Finset (Fin k) :=
  univ.filter fun j => coefficient R i j ≠ 0

/-- The possible dimensions and numbers of active labels. -/
theorem core_dimensions :
    ∀ (m : ℕ) (V : Space m), IsCore V →
      (finrank ℝ V = 4 ∧ 5 ≤ m ∧ m ≤ 8) ∨
      (finrank ℝ V = 5 ∧ m = 8) ∨ (finrank ℝ V = 6 ∧ m = 8) := by
  sorry

/-- Every chart with at least five inputs has only signed triples and
five-term sums as outputs. Different outputs have different supports
and their signs agree up to one reversal on the shared inputs. -/
theorem chart_coefficients :
    ∀ (m k : ℕ) (V : Space m) (I : Fin k ↪ Fin m) (R : V ≃ₗ[ℝ] (Fin k → ℝ)),
      IsCore V → 5 ≤ k → Reads I R →
      (∀ i j, coefficient R i j = 0 ∨ IsSign (coefficient R i j)) ∧
      (∀ i ∈ outputs I, (uses R i).card = 3 ∨ (uses R i).card = 5) ∧
      ∀ i ∈ outputs I, ∀ j ∈ outputs I, (uses R i = uses R j → i = j) ∧
        ∃ u : ℝ, IsSign u ∧ ∀ l ∈ uses R i ∩ uses R j,
          coefficient R j l = u * coefficient R i l := by
  sorry

/-- In a chart consisting entirely of triples, the first two can be
written 123 and 124. The third is 135 or 3−4+5 in the same signed
input coordinates. Indices in the formulas start at zero. -/
theorem triple_forms :
    ∀ (m k : ℕ) (V : Space m) (I : Fin k ↪ Fin m) (R : V ≃ₗ[ℝ] (Fin k → ℝ)),
      IsCore V → 5 ≤ k → Reads I R → (∀ i ∈ outputs I, (uses R i).card = 3) →
      k = 5 ∧ m = 8 ∧
      ∃ (p q r : Fin m) (π : Fin 5 ≃ Fin k) (ε : Fin 5 → ℝ) (u v : ℝ),
        let z := fun (x : Fin k → ℝ) (i : Fin 5) => ε i * x (π i)
        outputs I = {p,q,r} ∧ (∀ i, IsSign (ε i)) ∧ IsSign u ∧ IsSign v ∧
        (∀ x, row R p x = z x 0 + z x 1 + z x 2) ∧
        (∀ x, u * row R q x = z x 0 + z x 1 + z x 3) ∧
        ((∀ x, v * row R r x = z x 0 + z x 2 + z x 4) ∨
         (∀ x, v * row R r x = z x 2 - z x 3 + z x 4)) := by
  sorry

/-- Every five-dimensional core admits a chart with one full sum and
two triples. The triples meet in either one or two positions. -/
theorem five_term_forms :
    ∀ (m : ℕ) (V : Space m), IsCore V → finrank ℝ V = 5 →
      ∃ (I : Fin 5 ↪ Fin m) (R : V ≃ₗ[ℝ] (Fin 5 → ℝ)) (p q r : Fin m)
        (π : Equiv.Perm (Fin 5)) (ε : Fin 5 → ℝ) (u v w : ℝ),
        let z := fun (x : Fin 5 → ℝ) (i : Fin 5) => ε i * x (π i)
        Reads I R ∧ outputs I = {p,q,r} ∧ (∀ i, IsSign (ε i)) ∧
        IsSign u ∧ IsSign v ∧ IsSign w ∧
        (∀ x, u * row R p x = ∑ i, z x i) ∧
        (∀ x, v * row R q x = z x 0 + z x 1 + z x 2) ∧
        ((∀ x, w * row R r x = z x 2 + z x 3 + z x 4) ∨
         (∀ x, w * row R r x = z x 1 + z x 2 + z x 3)) := by
  sorry

/-- The four singleton positions form a balanced square. The remaining
two pairs give its first row and first column sums. -/
theorem five_input_core :
    ∀ V : Space 8, IsCore V ∧ finrank ℝ V = 5 ↔
      ∃ (π : Equiv.Perm (Fin 8)) (ε : Fin 8 → ℝ), (∀ i, IsSign (ε i)) ∧
        ∀ x : Fin 8 → ℝ, x ∈ V ↔
          let z := fun i => ε i * x (π i)
          z 0 + z 1 + z 2 + z 3 = 0 ∧
          z 4 + z 5 = z 0 + z 1 ∧ z 6 + z 7 = z 0 + z 2 := by
  sorry

/-- Six free inputs correspond exactly to equal signed sums on
classes of sizes 2,2,4. -/
theorem six_input_core :
    ∀ V : Space 8, IsCore V ∧ finrank ℝ V = 6 ↔
      ∃ (π : Equiv.Perm (Fin 8)) (ε : Fin 8 → ℝ), (∀ i, IsSign (ε i)) ∧
        ∀ x : Fin 8 → ℝ, x ∈ V ↔
          let z := fun i => ε i * x (π i)
          z 0 + z 1 = z 4 + z 5 + z 6 + z 7 ∧
          z 2 + z 3 = z 4 + z 5 + z 6 + z 7 := by
  sorry

end FiniteMath.Boundary.Verification.SignCharts
end
