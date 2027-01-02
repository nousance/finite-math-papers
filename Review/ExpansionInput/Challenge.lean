module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Uniform small atoms for fresh rows under a ternary law with sign bias

A sample has values −1, 0 and 1. The parameter δ is the change in the
conditional probability of a positive sign given a nonzero entry. The
density window is chosen before the fixed row deficit and exception base.
-/

noncomputable section
namespace FiniteMath.Review.ExpansionInput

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

def exceptional {m n : ℕ} (ρ δ α ν η : ℝ)
    (M : Fin m → Fin n → Option Bool) : Prop :=
  ∃ x : Fin n → ℝ, incompressible α ν x ∧ (∀ i, linear x (M i) = 0) ∧
    ∃ z : ℝ, (1 / 2 + η) ^ n < freshAtom ρ δ x z

def exceptionProbability (ρ δ α ν η : ℝ) (m n : ℕ) : ℝ :=
  ∑ M : Fin m → Fin n → Option Bool, (∏ i, ∏ j, entry ρ δ (M i j)) *
    if exceptional ρ δ α ν η M then 1 else 0

/-- Except on a set of arbitrarily small exponential base, every incompressible
unit normal to the random rows has small fresh-row atoms at every center.
All estimates are uniform under the bound n δ² ≤ T. -/
theorem kernel_atoms {α ν η : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    (hν : 0 < ν) (hν' : ν ≤ 1) (hη : 0 < η) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧
      ∀ T : ℝ, 0 ≤ T → ∀ j : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n m : ℕ, N ≤ n → m ≤ n → n - m ≤ j →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ 1 / 2 → n * δ ^ 2 ≤ T →
        exceptionProbability ρ δ α ν η m n ≤ ξ ^ n := by
  sorry

end FiniteMath.Review.ExpansionInput
end
