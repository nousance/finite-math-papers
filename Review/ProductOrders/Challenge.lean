module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Basic squares and partitions of arbitrary zero-one matrices

Corollary 12 and the rectangle bounds in Section 9.1.
All dimensions and matrix ranks are exact. The partition
bounds allow fewer rectangles because some of the indexed pieces may be empty.
The graph counts include the empty set. -/

noncomputable section
namespace FiniteMath.Verification.ProductOrders

def feasible (m a b : ℕ) : Prop :=
  ∃ M : Matrix (Fin a) (Fin b) ℝ, M.rank = m ∧ (∀ i j, M i j = 0 ∨ M i j = 1) ∧
    Function.Injective M.row ∧ Function.Injective M.col ∧
    (∀ i, M.row i ≠ 0) ∧ (∀ j, M.col j ≠ 0)

def squares (m : ℕ) : Set ℕ := {n | feasible m n n}
def shortSides (m : ℕ) : Set ℕ := {n | ∃ a b, feasible m a b ∧ n = min a b}
def graphSizes (m : ℕ) : Set ℕ :=
  {n | ∃ G : SimpleGraph (Fin m),
    min {s : Set (Fin m) | G.IsClique s}.ncard {s : Set (Fin m) | G.IsIndepSet s}.ncard = n}

/-- Work back through doublings and increments. The input is the pair
of sizes with the two origins included. -/
def accepts : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (a ≤ 1 ∧ b ≤ 1)
  | m+1, a, b => accepts m ((a+1)/2) (b-1) || accepts m (a-1) ((b+1)/2)

/-- Every one belongs to a rectangle, no zero does and no two rectangles overlap. -/
def Partition {I J : Type} (M : Matrix I J ℝ) (q : ℕ) : Prop :=
  ∃ rows : Fin q → Set I, ∃ cols : Fin q → Set J, ∀ i j,
    (M i j = 1 ↔ ∃ k, i ∈ rows k ∧ j ∈ cols k) ∧
    ∀ k l, i ∈ rows k → j ∈ cols k → i ∈ rows l → j ∈ cols l → k = l

/-- A size decision uses just natural numbers. -/
theorem test (m a b : ℕ) :
    feasible m a b ↔ m ≤ a ∧ m ≤ b ∧ accepts m (a+1) (b+1) = true := by
  sorry

/-- One maximum gives all three, and every intermediate square order occurs. -/
theorem maximum (m : ℕ) :
    ∃ k, IsGreatest (squares m) k ∧ IsGreatest (shortSides m) k ∧
      IsGreatest (graphSizes m) (k+1) ∧ ∀ n, n ∈ squares m ↔ m ≤ n ∧ n ≤ k := by
  sorry

theorem first_twelve :
    IsGreatest (squares 1) 1 ∧ IsGreatest (squares 2) 2 ∧
    IsGreatest (squares 3) 4 ∧ IsGreatest (squares 4) 7 ∧
    IsGreatest (squares 5) 11 ∧ IsGreatest (squares 6) 17 ∧
    IsGreatest (squares 7) 25 ∧ IsGreatest (squares 8) 37 ∧
    IsGreatest (squares 9) 55 ∧ IsGreatest (squares 10) 79 ∧
    IsGreatest (squares 11) 127 ∧ IsGreatest (squares 12) 164 := by
  sorry

/-- Zero and repeated lines are allowed. -/
theorem partition {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (bits : ∀ i j, M i j = 0 ∨ M i j = 1) (m k : ℕ) (rank : M.rank ≤ m)
    (best : IsGreatest (squares m) k) :
    Partition M k := by
  sorry

theorem small_partitions {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (bits : ∀ i j, M i j = 0 ∨ M i j = 1) :
    (M.rank ≤ 7 → Partition M 25) ∧ (M.rank ≤ 8 → Partition M 37) := by
  sorry

/-- A cover allows all-one rectangles to overlap. -/
def Cover {I J : Type} (M : Matrix I J ℝ) (q : ℕ) : Prop :=
  ∃ rows : Fin q → Set I, ∃ cols : Fin q → Set J, ∀ i j,
    M i j = 1 ↔ ∃ k, i ∈ rows k ∧ j ∈ cols k

abbrev Triple := ↥((Finset.univ : Finset (Fin 6)).powersetCard 3)

/-- Each coordinate contributes its membership test and the complement. -/
def tripleMatrix : Matrix Triple (Fin 6 × Bool) ℝ :=
  Matrix.of fun r j => if decide (j.1 ∈ r.val) = j.2 then 1 else 0

/-- At real rank six both the cover and partition numbers can reach twelve. -/
theorem triple_example :
    Fintype.card Triple = 20 ∧ Fintype.card (Fin 6 × Bool) = 12 ∧
    (∀ i j, tripleMatrix i j = 0 ∨ tripleMatrix i j = 1) ∧ tripleMatrix.rank = 6 ∧
    IsLeast {q | Cover tripleMatrix q} 12 ∧ IsLeast {q | Partition tripleMatrix q} 12 := by
  sorry

end FiniteMath.Verification.ProductOrders
