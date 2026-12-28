module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Fair rectangular arrays and row deficiency -/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset
open scoped Classical

/-- Boolean words are equally likely. The second letter is zero for bits and minus one for signs. -/
def array (bits : Bool) {m n : ℕ} (x : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if x i j then 1 else if bits then 0 else -1

/-- The point flag selects exact row deficiency. Otherwise we count deficiency at least k. -/
def rankMass (bits point : Bool) (m n k : ℕ) : ℝ :=
  (((univ : Finset (Fin m → Fin n → Bool)).filter fun x =>
    if point then (array bits x).rank + k = m else (array bits x).rank + k ≤ m).card : ℝ) /
      2 ^ (m * n)

end FiniteMath.Boundary.Links
