module

public import Review.MarginHalfProof.Tail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # The words of the statement file -/

noncomputable section
namespace MarginHalf.Answer
open Finset Matrix
open scoped Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (Y : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | Y i j = true} = a) ∧ ∀ j, #{i | Y i j = true} = c

/-- The deficiency m - rk Y, with the rank over the reals. -/
def deficiency {m n : ℕ} (Y : Fin m → Fin n → Bool) : ℕ :=
  m - (Matrix.of fun i j => if Y i j then (1 : ℝ) else 0).rank

/-- The probability of an event for a uniform regular table. -/
def pr (m n a c : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{Y : Fin m → Fin n → Bool | Regular a c Y ∧ E Y} : ℝ) /
    #{Y : Fin m → Fin n → Bool | Regular a c Y}

/-- The number F(u) of regular tables with u rows, n columns and density one half. -/
def F (n u : ℕ) : ℕ := #{Y : Fin u → Fin n → Bool | Regular (n / 2) (u / 2) Y}

/-- The matrix of signs of a binary table. -/
def signMatrix {u n : ℕ} (Y : Fin u → Fin n → Bool) : Matrix (Fin u) (Fin n) ℝ :=
  Matrix.of fun i j => if Y i j then (1 : ℝ) else -1

end MarginHalf.Answer
