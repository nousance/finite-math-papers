module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Small atoms with a prescribed subspace of image vectors

The deterministic subspace is chosen outside the exceptional probability.
Both the deficit and its dimension bound are allowed to be arbitrary
fixed constants. The fresh tests may use an exposed-block dependent
choice of vector and of the target scalars.
-/

noncomputable section
namespace FiniteMath.Review.ExpansionProjection

open Finset
open scoped Classical

def value : Option Bool → ℝ
  | none => 0
  | some true => 1
  | some false => -1

def entry (ρ δ : ℝ) : Option Bool → ℝ
  | none => ρ
  | some true => (1 - ρ) * (1 / 2 + δ)
  | some false => (1 - ρ) * (1 / 2 - δ)

def linear {n : ℕ} (x : Fin n → ℝ) (v : Fin n → Option Bool) : ℝ :=
  ∑ i, value (v i) * x i

def freshAtom {n : ℕ} (ρ δ : ℝ) (x : Fin n → ℝ) (z : ℝ) : ℝ :=
  ∑ v : Fin n → Option Bool, (∏ i, entry ρ δ (v i)) * if linear x v = z then 1 else 0

def incompressible {n : ℕ} (α ν : ℝ) (x : Fin n → ℝ) : Prop :=
  (∑ i, x i ^ 2) = 1 ∧
  ∀ y : Fin n → ℝ, ((univ.filter (fun i => y i ≠ 0)).card : ℝ) ≤ α * n →
    ν < Real.sqrt (∑ i, (x i - y i) ^ 2)

abbrev Block (m n : ℕ) := Fin m → Fin n → Option Bool

def fits {m n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (M : Block m n) (x : Fin n → ℝ) : Prop :=
  WithLp.toLp 2 (fun i => linear x (M i)) ∈ V

def bad {m n : ℕ} (ρ δ α ν η : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (M : Block m n) : Prop :=
  ∃ x : Fin n → ℝ, incompressible α ν x ∧ fits V M x ∧
    ∃ z : ℝ, (1 / 2 + η) ^ n < freshAtom ρ δ x z

def mass {m n : ℕ} (ρ δ : ℝ) (M : Block m n) : ℝ :=
  ∏ i, ∏ j, entry ρ δ (M i j)

def eventMass {m n : ℕ} (ρ δ : ℝ) (E : Block m n → Prop) : ℝ :=
  ∑ M : Block m n, mass ρ δ M * if E M then 1 else 0

/-- Probability of an exposed event together with all the fresh scalar tests.
The functions selecting a vector and centers see the revealed block only. -/
def exposure {m n s : ℕ} (ρ δ : ℝ) (E : Block m n → Prop)
    (u : Block m n → Fin n → ℝ) (z : Block m n → Fin s → ℝ) : ℝ :=
  ∑ M : Block m n, mass ρ δ M * if E M then
    eventMass (m := s) (n := n) ρ δ (fun Y => ∀ i, linear (u M) (Y i) = z M i)
    else 0

theorem projected_atoms {α ν η : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    (hν : 0 < ν) (hν' : ν ≤ 1) (hη : 0 < η) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧
      ∀ T : ℝ, 0 ≤ T → ∀ j k : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n m : ℕ, N ≤ n → m ≤ n → n - m ≤ j →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ 1 / 2 → n * δ ^ 2 ≤ T →
        ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin m)), Module.finrank ℝ V ≤ k →
          eventMass (n := n) ρ δ (bad ρ δ α ν η V) ≤ ξ ^ n := by
  sorry

theorem adaptive_exposure {α ν η : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    (hν : 0 < ν) (hν' : ν ≤ 1) (hη : 0 < η) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧
      ∀ T : ℝ, 0 ≤ T → ∀ j k : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n m : ℕ, N ≤ n → m ≤ n → n - m ≤ j →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ 1 / 2 → n * δ ^ 2 ≤ T →
        ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin m)), Module.finrank ℝ V ≤ k →
          ∀ s : ℕ, ∀ E : Block m n → Prop, ∀ u : Block m n → Fin n → ℝ,
            ∀ z : Block m n → Fin s → ℝ,
            (∀ M, E M → incompressible α ν (u M) ∧ fits V M (u M)) →
            exposure ρ δ E u z ≤ ξ ^ n + eventMass ρ δ E * ((1 / 2 + η) ^ n) ^ s := by
  sorry

end FiniteMath.Review.ExpansionProjection
end
