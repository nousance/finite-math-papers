module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

/-! # The sizes of pairs of sets with a triangle, and cliques and stable sets of graphs

Two finite sets of vectors in `ℝ^m` with all products zero or one. If some of the products
form a triangular matrix of order `m`, then the pair of sizes is at most one of the maximal
pairs `F_m`. These are also the maximal pairs of numbers of cliques and of stable sets of a
graph with `m` vertices, where the empty set counts as a clique and as a stable set. Pairs of
numbers are compared in both entries. The comparison `ProductStandardSets` has the graph that
belongs to a pair of sets.

If both sets span but there is no triangle, then the bound is stated for `m ≤ 4` and for
pairs in which one set has more than `2^(m-1)` elements. Whether the sizes of the other
pairs lie below `F_m` is not claimed. For all pairs of spanning sets `spanning` gives a weaker
bound. -/

noncomputable section
namespace FiniteMath.Verification.ProductTrianglePairs

open Set

abbrev Space (m : ℕ) := Fin m → ℝ

variable {V : Type} {m : ℕ} {A B : Set (Space m)}

/-! ## Pairs of numbers -/

/-- The sets `F_m`. The first is `{(1, 1)}`. The next one consists of the maximal pairs among
`(2a, b+1)` and `(a+1, 2b)` with `(a, b)` in the one before. -/
def front : ℕ → Set (ℕ × ℕ)
  | 0 => {(1, 1)}
  | m + 1 => {p | Maximal (fun q : ℕ × ℕ =>
      ∃ a b, (a, b) ∈ front m ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b))) p}

/-- The pair is at most some element of `F_m`. -/
def Below (m : ℕ) (p : ℕ × ℕ) : Prop := ∃ q ∈ front m, p ≤ q

/-- An element of `F_m` is not smaller than another pair below `F_m`. Reversing the pairs
maps `F_m` to itself. Both steps lead from pairs below `F_m` to pairs below `F_(m+1)`. -/
theorem front_order (m : ℕ) :
    (∀ p ∈ front m, ∀ q, p ≤ q → Below m q → q = p) ∧
    (∀ a b, (a, b) ∈ front m → (b, a) ∈ front m) ∧
    ∀ a b, Below m (a, b) → Below (m+1) (2*a, b+1) ∧ Below (m+1) (a+1, 2*b) := by
  sorry

/-! ## Graphs -/

def stableSets (G : SimpleGraph V) : Set (Set V) := {S | G.IsIndepSet S}

def cliques (G : SimpleGraph V) : Set (Set V) := {C | G.IsClique C}

/-- The vertices can be added one at a time, in the order `e`, such that each one is adjacent
to all earlier vertices or to none of them. The set `U` contains the places of the first kind.
Whether it contains the place `0` does not matter. -/
def Threshold [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (e : V ≃ Fin (Fintype.card V)) (U : Set (Fin (Fintype.card V))),
    ∀ v w, e v < e w → (G.Adj v w ↔ e w ∈ U)

/-- The numbers of cliques and stable sets of a graph lie below `F_m`. If they are an element
of `F_m`, then the graph is a threshold graph. The converse is not true. -/
theorem graphs [Fintype V] (G : SimpleGraph V) :
    Below (Fintype.card V) ((cliques G).ncard, (stableSets G).ncard) ∧
    (((cliques G).ncard, (stableSets G).ncard) ∈ front (Fintype.card V) → Threshold G) := by
  sorry

/-- Every element of `F_m` occurs for a threshold graph. -/
theorem graphs_attained {a b : ℕ} (h : (a, b) ∈ front m) :
    ∃ G : SimpleGraph (Fin m), Threshold G ∧ (cliques G).ncard = a ∧
      (stableSets G).ncard = b := by
  sorry

/-! ## Pairs of sets -/

/-- Finite sets that contain the origin, with all products zero or one. -/
def BinaryPair (A B : Set (Space m)) : Prop :=
  A.Finite ∧ B.Finite ∧ 0 ∈ A ∧ 0 ∈ B ∧ ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1

/-- Elements `x_1, …, x_m` of `A` and `y_1, …, y_m` of `B` whose products form a triangular
matrix with ones on the diagonal. -/
def Triangle (A B : Set (Space m)) (x y : Fin m → Space m) : Prop :=
  (∀ i, x i ∈ A) ∧ (∀ j, y j ∈ B) ∧ (∀ i j, j < i → x i ⬝ᵥ y j = 0) ∧ ∀ i, x i ⬝ᵥ y i = 1

/-- The bound for pairs with a triangle. -/
theorem triangle (pair : BinaryPair A B) {x y : Fin m → Space m} (tri : Triangle A B x y) :
    Below m (A.ncard, B.ncard) := by
  sorry

/-- No triangle is needed if both sets span and one has more than `2^(m-1)` elements. This
test is doubled, so that no exponent is negative. -/
theorem large (pair : BinaryPair A B) (spanA : Submodule.span ℝ A = ⊤)
    (spanB : Submodule.span ℝ B = ⊤) (test : 2^m < 2*A.ncard ∨ 2^m < 2*B.ncard) :
    Below m (A.ncard, B.ncard) := by
  sorry

/-- For all pairs of spanning sets, an explicit bound for one size in terms of the other. The
exponents are integers and can be negative. -/
theorem spanning (pair : BinaryPair A B) (spanA : Submodule.span ℝ A = ⊤)
    (spanB : Submodule.span ℝ B = ⊤) :
    (A.ncard : ℝ) ≤ (2 : ℝ)^((m : ℤ)-1) + (2 : ℝ)^(2*(m : ℤ)-(B.ncard : ℤ)) := by
  sorry

/-- Up to dimension four it is enough that both sets span. In dimension zero both are `{0}`. -/
theorem small (pair : BinaryPair A B) (spanA : Submodule.span ℝ A = ⊤)
    (spanB : Submodule.span ℝ B = ⊤) (le : m ≤ 4) :
    Below m (A.ncard, B.ncard) := by
  sorry

end FiniteMath.Verification.ProductTrianglePairs
