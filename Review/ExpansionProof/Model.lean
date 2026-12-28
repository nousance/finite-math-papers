module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

/-! # Law, column convention and modular events for the finite expansion -/

noncomputable section
namespace FiniteMath.Boundary

open Matrix Finset
open scoped Classical

abbrev Word (m : ℕ) := Fin m → Fin 3
abbrev Sample (m l : ℕ) := Fin l → Word m
abbrev ZMatrix (m l : ℕ) := Matrix (Fin m) (Fin l) ℤ

variable {m l : ℕ}

def letter : Fin 3 → ℤ := ![0, 1, -1]

def vector (y : Word m) : Fin m → ℤ := fun i => letter (y i)

def mat (x : Sample m l) : ZMatrix m l := Matrix.of fun i j => vector (x j) i

def colMass (r p b : ℝ) (y : Word m) : ℝ := ∏ i, ![r, p, b] (y i)

def weight (r p b : ℝ) (x : Sample m l) : ℝ := ∏ j, colMass r p b (x j)

def prob (r p b : ℝ) (E : Sample m l → Prop) : ℝ :=
  ∑ x, if E x then weight r p b x else 0

def full (A : ZMatrix m l) : Prop :=
  Function.Injective fun u : Fin m → ℚ => u ᵥ* A.map (Int.castRingHom ℚ)

def primitive (q : ℕ) (v : Fin m → ℤ) : Prop :=
  ∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1

def kills (q : ℕ) (v : Fin m → ℤ) (A : ZMatrix m l) : Prop :=
  ∀ j, (q : ℤ) ∣ ∑ i, v i * A i j

def atom (r p b : ℝ) (q : ℕ) (v : Fin m → ℤ) : ℝ :=
  ∑ y : Word m, if (q : ℤ) ∣ ∑ i, v i * vector y i then colMass r p b y else 0

def energy (q : ℕ) [NeZero q] (v : Fin m → ℤ) : ℝ :=
  ∑ i, ‖ZMod.toAddCircle (v i : ZMod q)‖ ^ 2

def modularBad (r p b c : ℝ) (x : Sample m l) : Prop :=
  full (mat x) ∧ ∃ q : ℕ, 2 ≤ q ∧ ∃ v : Fin m → ℤ,
    primitive q v ∧ kills q v (mat x) ∧
    max (16 / (q : ℝ)) (Real.exp (-(c*m))) < atom r p b q v

def clears (A : ZMatrix m l) (h : ℕ) : Prop :=
  ∀ i : Fin m, ∃ u : Fin l → ℤ, A *ᵥ u = Pi.single i (h : ℤ)

def largeExponent (κ : ℝ) (A : ZMatrix m l) : Prop :=
  full A ∧ ∀ h : ℕ, 0 < h → clears A h → Real.exp (κ * m) ≤ (h : ℝ)

def pos (ρ δ : ℝ) : ℝ := (1-ρ) * (1/2+δ)
def neg (ρ δ : ℝ) : ℝ := (1-ρ) * (1/2-δ)

end FiniteMath.Boundary
end
