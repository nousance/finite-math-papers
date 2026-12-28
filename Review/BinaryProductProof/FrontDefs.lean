module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic

@[expose] public section

/-! # Definitions for the maximal pairs of vertices and facets

The definitions that the first five proof modules share: `FrontPairs` (the sets `F_m`),
`FrontGraphs` (cliques and threshold graphs), `FrontSpan` (monomials), `FrontOrders` (the two
orders) and `FrontConfig` (sets of zero-one functions). This file has no theorem. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

/-! ## The sets `F_m` -/

/-- The text is that of the statement files. -/
def front : ℕ → Set (ℕ × ℕ)
  | 0 => {(1, 1)}
  | m + 1 => {p | Maximal (fun q : ℕ × ℕ =>
      ∃ a b, (a, b) ∈ front m ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b))) p}

def Below (m : ℕ) (p : ℕ × ℕ) : Prop := ∃ q ∈ front m, p ≤ q

/-- All pairs that `m` steps can reach. -/
inductive Reach : ℕ → ℕ → ℕ → Prop
  | zero : Reach 0 1 1
  | double {m a b} : Reach m a b → Reach (m+1) (2*a) (b+1)
  | succ {m a b} : Reach m a b → Reach (m+1) (a+1) (2*b)

/-! ## Graphs -/

section Graphs
variable {V : Type} [Fintype V]

/-- The number of cliques inside `S`. For stable sets use the complement of the graph. -/
def cl (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (S.powerset.filter fun K : Finset V => G.IsClique (K : Set V)).card

def Threshold (G : SimpleGraph V) : Prop :=
  ∃ (e : V ≃ Fin (Fintype.card V)) (U : Set (Fin (Fintype.card V))),
    ∀ v w, e v < e w → (G.Adj v w ↔ e w ∈ U)
end Graphs

/-! ## Monomials and the graph of a weight -/

section Span
variable {X ι : Type}

/-- Two different indices are joined if the product is not a combination of `1`, the functions
and the products of smaller weight. -/
def graph (w : ι → ℤ) (z : ι → X → ℝ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ z i * z j ∉ Submodule.span ℝ ({1} ∪ range z ∪
    {f | ∃ k l, k ≠ l ∧ w k + w l < w i + w j ∧ f = z k * z l})
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [mul_comm (z j), add_comm (w j)]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def monomial (z : ι → X → ℝ) (I : Finset ι) : X → ℝ := ∏ i ∈ I, z i
end Span

/-! ## The two orders as weights -/

/-- Weights that order the pairs. The lexicographic order is `-2^(m-1-i)`, the colexicographic
order is `2^i`. -/
structure Weight {m : ℕ} (w : Fin m → ℤ) : Prop where
  mono : StrictMono w
  sums : ∀ i j k l, i < j → k < l → w i + w j = w k + w l → i = k ∧ j = l

def lex (m : ℕ) (i : Fin m) : ℤ := -2^(m-1-i.val)
def colex (m : ℕ) (i : Fin m) : ℤ := 2^i.val

/-! ## Sets of zero-one functions that are closed under `1 - φ` -/

section Config
variable {m : ℕ} {X : Type}

/-- The set `X` stands for `A`, and `Φ` for the functions `x ⬝ y` and `1 - x ⬝ y` with `y` in
`B`. So `Φ` has `2 |B|` elements. The affine dimension of `X` is at most `m`. -/
structure Config (m : ℕ) (Φ : Set (X → ℝ)) : Prop where
  bin : ∀ φ ∈ Φ, ∀ x, φ x = 0 ∨ φ x = 1
  compl : ∀ φ ∈ Φ, 1 - φ ∈ Φ
  zero : 0 ∈ Φ
  sep : ∀ x x', (∀ φ ∈ Φ, φ x = φ x') → x = x'
  rank : finrank ℝ (Submodule.span ℝ Φ) ≤ m+1

/-- The functions of a triangle at some point `p`. -/
def Flag (Φ : Set (X → ℝ)) (φ : Fin m → X → ℝ) : Prop :=
  (∀ i, φ i ∈ Φ) ∧ ∃ (p : X) (q : Fin m → X), (∀ i, φ i p = 0) ∧
    (∀ i j, j < i → φ j (q i) = 0) ∧ ∀ i, φ i (q i) = 1

/-- The restrictions of the functions to a set of points. -/
def trace (Φ : Set (X → ℝ)) (S : Set X) : Set (S → ℝ) := (fun φ x => φ x.val) '' Φ

/-- The functions of a pair of sets of vectors, on the points of `A`. -/
def ofPair (A B : Set (Fin m → ℝ)) : Set (A → ℝ) :=
  {f | ∃ y ∈ B, (f = fun x => x.val ⬝ᵥ y) ∨ f = fun x => 1 - x.val ⬝ᵥ y}
end Config

end SignProjection.Front
