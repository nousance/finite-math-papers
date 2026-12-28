module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The size of a catalogue that names binary sets over a fixed finite field -/

@[expose] public section

namespace FiniteMath.Verification.SymmFixedFibres

variable (F : Type*) [Field F] {t : ℕ}

def cube (x : Fin t → Bool) : Fin t → F := fun j => if x j then 1 else 0

def dir (P : Finset (Fin t → Bool)) : Submodule F (Fin t → F) :=
  Submodule.span F {z | ∃ x ∈ P, ∃ y ∈ P, cube F x - cube F y = z}

end FiniteMath.Verification.SymmFixedFibres

namespace FiniteMath.Verification.SymmFixedBudget

noncomputable def epsilon (q : ℕ) : ℝ := 1 / (48 * Real.logb 2 q)

end FiniteMath.Verification.SymmFixedBudget

namespace FiniteMath.Verification.SymmFixedNaming

open Module FiniteMath.Verification.SymmFixedFibres FiniteMath.Verification.SymmFixedBudget

variable {F : Type*} [Field F] [Fintype F] {ι : Type*} [Fintype ι] {t : ℕ}

/-- It suffices to name sets with at least the square root of all cube points. -/
theorem many_names (S : ι → Submodule F (Fin t → F))
    (ht : 4 * Real.logb 2 (Fintype.card F) ≤ t)
    (name : ∀ P : Finset (Fin t → Bool), 2 ^ t ≤ P.card ^ 2 →
      ∃ i, t ≤ 3 * finrank F (S i) ∧
        finrank F (S i) ≤ finrank F ↥(S i ⊓ dir F P) + ⌊epsilon (Fintype.card F) * t⌋₊) :
    2 ^ (t * t) ≤ Fintype.card ι ^ 24 ∧
      (2 : ℝ) ^ (epsilon (Fintype.card F) * (t : ℝ) ^ 2) < Fintype.card ι := by
  sorry

/-- Inner naming with tolerance ε exceeds the budget with that tolerance. -/
theorem inner_obstruction (S : ι → Submodule F (Fin t → F))
    (ht : 4 * Real.logb 2 (Fintype.card F) ≤ t)
    (name : ∀ P : Finset (Fin t → Bool), P.Nonempty → ∃ i,
      Real.logb 2 P.card - epsilon (Fintype.card F) * t ≤ finrank F (S i) ∧
      (finrank F (S i) : ℝ) - finrank F ↥(S i ⊓ dir F P) ≤ epsilon (Fintype.card F) * t) :
    2 ^ (t * t) ≤ Fintype.card ι ^ 24 ∧
      (2 : ℝ) ^ (epsilon (Fintype.card F) * (t : ℝ) ^ 2) < Fintype.card ι := by
  sorry

/-- Trade naming with tolerance ε/2 already exceeds the larger budget at ε. -/
theorem trade_obstruction (S : ι → Submodule F (Fin t → F))
    (ht : 4 * Real.logb 2 (Fintype.card F) ≤ t)
    (name : ∀ σ : ℝ, 0 ≤ σ → σ ≤ t → ∀ X Y : Finset (Fin t → Bool),
      (2 : ℝ) ^ σ ≤ X.card → (2 : ℝ) ^ σ ≤ Y.card → ∃ i j,
      min (finrank F (S i) : ℝ) (finrank F (S j) : ℝ) -
        2 * (((finrank F (S i) : ℝ) - finrank F ↥(S i ⊓ dir F X)) +
          ((finrank F (S j) : ℝ) - finrank F ↥(S j ⊓ dir F Y))) ≥
        σ - epsilon (Fintype.card F) / 2 * t) :
    2 ^ (t * t) ≤ Fintype.card ι ^ 24 ∧
      (2 : ℝ) ^ (epsilon (Fintype.card F) * (t : ℝ) ^ 2) < Fintype.card ι := by
  sorry

end FiniteMath.Verification.SymmFixedNaming
