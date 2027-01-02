module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Review.BallsCornerProof.Corner

@[expose] public section

/-! # Paying for zeros in the outer corner

Companion to Paper 8, The largest rank balls in regular binary matrices, display (13). The four lists
are disjoint sets of rows A₊, A₋ and of columns B₊, B₋ of a square with every line sum d. The table
should have zeros at equal signs and ones at opposite signs. Cells where it does not are conflicts. -/

noncomputable section
namespace FiniteMath.Verification.BallsCorner
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- Every line sum is d. -/
def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

/-- E: a one at equal signs or a zero at opposite signs. -/
def conflicts {n : ℕ} (X : Table n) (Ap Am Bp Bm : Finset (Fin n)) : ℕ :=
  #{c ∈ Ap ×ˢ Bp ∪ Am ×ˢ Bm | X c.1 c.2 = true} + #{c ∈ Ap ×ˢ Bm ∪ Am ×ˢ Bp | X c.1 c.2 = false}

/-- C: the zeros outside both lists. -/
def outside {n : ℕ} (X : Table n) (Ap Am Bp Bm : Finset (Fin n)) : ℕ :=
  #{c : Fin n × Fin n | c.1 ∉ Ap ∪ Am ∧ c.2 ∉ Bp ∪ Bm ∧ X c.1 c.2 = false}

/-- F(u, v) = (u + v) log (u + v) - u log u - v log v, with 0 log 0 = 0. -/
def F (u v : ℝ) : ℝ := (u + v) * Real.log (u + v) - u * Real.log u - v * Real.log v

/-- W(U) = binom(a₊ + a₋, a₊) binom(b₊ + b₋, b₋). -/
def W (ap am bp bm : ℕ) : ℕ := (ap + am).choose ap * (bp + bm).choose bm

/-- The first line of (13), with q = n - d, z = n - 2d, R² = qz, x = q - (a₊ + b₊)/2 and
y = q - (a₋ + b₋)/2. -/
theorem outer_corner {n d : ℕ} {X : Table n} (hX : Regular X d) (hd : d ≤ n)
    {Ap Am Bp Bm : Finset (Fin n)} (hA : Disjoint Ap Am) (hB : Disjoint Bp Bm) :
    (outside X Ap Am Bp Bm : ℝ) - conflicts X Ap Am Bp Bm ≤
        ((n - d : ℝ) - #Ap) * ((n - d : ℝ) - #Bp) + ((n - d : ℝ) - #Am) * ((n - d : ℝ) - #Bm) -
          (n - d) * (n - 2 * d) ∧
      ((n - d : ℝ) - #Ap) * ((n - d : ℝ) - #Bp) + ((n - d : ℝ) - #Am) * ((n - d : ℝ) - #Bm) -
          (n - d) * (n - 2 * d) ≤
        ((n - d : ℝ) - (#Ap + #Bp) / 2) ^ 2 + ((n - d : ℝ) - (#Am + #Bm) / 2) ^ 2 -
          (n - d) * (n - 2 * d) := ⟨BallsCor.corner hX hd hA hB, by
    have := BallsCor.square_bound (n - d) #Ap #Bp #Am #Bm (n - 2 * d)
    linarith⟩

/-- The second line of (13). -/
theorem entropy (ap am bp bm : ℕ) :
    Real.log (W ap am bp bm) ≤ F ap am + F bp bm ∧
      F ap am + F bp bm ≤ 2 * F ((ap + bp) / 2) ((am + bm) / 2) := BallsCor.entropy ap am bp bm

end FiniteMath.Verification.BallsCorner
