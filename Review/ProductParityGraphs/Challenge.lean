module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # The two graphs of a table at a maximal pair

A zero-one table of real rank `m` without repeated rows or columns, whose sizes are one of the
maximal pairs `F_m`, is written modulo two as `x ⬝ y` with labels `x` of the rows and `y` of the
columns in `F^m`, where `F` is the field with two elements. Each side has a graph on the
coordinates. The statements describe the two graphs, show that their isomorphism types do not
depend on the labels, and cut the table at an isolated vertex. -/

noncomputable section
namespace FiniteMath.Verification.ProductParityGraphs

open Module

abbrev F := ZMod 2

variable {m : ℕ} {A I J V W : Type}

/-- The sets `F_m`. The first is `{(1, 1)}`. The next one consists of the maximal pairs among
`(2a, b+1)` and `(a+1, 2b)` with `(a, b)` in the one before. Pairs of numbers are compared in
both entries. -/
def front : ℕ → Set (ℕ × ℕ)
  | 0 => {(1, 1)}
  | m + 1 => {p | Maximal (fun q : ℕ × ℕ =>
      ∃ a b, (a, b) ∈ front m ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b))) p}

/-- A zero-one table of rank `m` with distinct rows and distinct columns, whose sizes are in
`F_m`. -/
structure Extreme [Fintype I] [Fintype J] (M : Matrix I J ℝ) (m : ℕ) : Prop where
  bits : ∀ i j, M i j = 0 ∨ M i j = 1
  rows : Function.Injective M.row
  cols : Function.Injective M.col
  rank : M.rank = m
  sizes : (Fintype.card I, Fintype.card J) ∈ front m

def parity (M : Matrix I J ℝ) : Matrix I J F :=
  Matrix.of fun i j => if M i j = 0 then 0 else 1

/-! ## Standard sets and graphs -/

/-- The colexicographic order of two sets of the same size. The largest of the elements that
lie in just one of them lies in `J`. -/
def ColexLess (I J : Finset (Fin m)) : Prop := ∃ j ∈ J, j ∉ I ∧ ∀ i ∈ symmDiff I J, i ≤ j

/-- Smaller sets come first, and sets of the same size are in the order `r`. -/
def Before (r : Finset (Fin m) → Finset (Fin m) → Prop) (I J : Finset (Fin m)) : Prop :=
  I.card < J.card ∨ I.card = J.card ∧ r I J

/-- The product of the coordinates with index in `I`, as a function of the label. -/
def product (z : A → Fin m → F) (I : Finset (Fin m)) (a : A) : F := ∏ i ∈ I, z a i

/-- The product is not a linear combination of the products of the sets before `I`. -/
def Standard (r : Finset (Fin m) → Finset (Fin m) → Prop) (z : A → Fin m → F)
    (I : Finset (Fin m)) : Prop :=
  product z I ∉ Submodule.span F (product z '' {J | Before r J I})

/-- The edges are the standard sets with two elements. -/
def graph (r : Finset (Fin m) → Finset (Fin m) → Prop) (z : A → Fin m → F) :
    SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ Standard r z {i, j}
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph of the rows, for the colexicographic order. -/
def rowGraph (x : I → Fin m → F) : SimpleGraph (Fin m) := graph ColexLess x

/-- The graph of the columns, for the reverse order. -/
def colGraph (y : J → Fin m → F) : SimpleGraph (Fin m) := graph (Function.swap ColexLess) y

/-- Labels of the rows and columns in `F^m` with the entries modulo two as products. -/
def Labels (M : Matrix I J ℝ) (x : I → Fin m → F) (y : J → Fin m → F) : Prop :=
  ∀ i j, parity M i j = x i ⬝ᵥ y j

/-- The vertices can be added one at a time, in the order `e`, such that each one is adjacent
to all earlier vertices or to none of them. -/
def Threshold [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (e : V ≃ Fin (Fintype.card V)) (U : Set (Fin (Fintype.card V))),
    ∀ v w, e v < e w → (G.Adj v w ↔ e w ∈ U)

/-- The number of cliques with `k` vertices. -/
def cliqueNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  {C : Finset V | G.IsClique ↑C ∧ C.card = k}.ncard

/-- The dimension of the space of functions on the labels that are given by polynomials of
degree at most `k`. The products of at most `k` different coordinates span it, since the
square of a coordinate is the coordinate. -/
def degreeDim (z : A → Fin m → F) (k : ℕ) : ℕ :=
  finrank F (Submodule.span F (product z '' {I | I.card ≤ k}))

def IsolatedVertex (G : SimpleGraph V) (v : V) : Prop := ∀ w, ¬ G.Adj v w

variable [Fintype I] [Fintype J] {M : Matrix I J ℝ}

/-- For all labels in `F^m` the two graphs are complementary threshold graphs, and the standard
sets are their cliques. The numbers of cliques of each size are differences of dimensions. -/
theorem two_graphs (ext : Extreme M m) {x : I → Fin m → F} {y : J → Fin m → F}
    (labels : Labels M x y) :
    colGraph y = (rowGraph x)ᶜ ∧ Threshold (rowGraph x) ∧
    (∀ S, Standard ColexLess x S ↔ (rowGraph x).IsClique (S : Set (Fin m))) ∧
    (∀ S, Standard (Function.swap ColexLess) y S ↔ (colGraph y).IsClique (S : Set (Fin m))) ∧
    (∀ k, cliqueNumber (rowGraph x) (k+1) + degreeDim x k = degreeDim x (k+1)) ∧
    ∀ k, cliqueNumber (colGraph y) (k+1) + degreeDim y k = degreeDim y (k+1) := by
  sorry

/-- The numbers of cliques of each size determine a threshold graph. -/
theorem determined [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : Threshold G) (hH : Threshold H) (same : ∀ k, cliqueNumber G k = cliqueNumber H k) :
    Nonempty (G ≃g H) := by
  sorry

/-- The isomorphism types of the two graphs do not depend on the labels. -/
theorem same_types (ext : Extreme M m) {x x' : I → Fin m → F} {y y' : J → Fin m → F}
    (labels : Labels M x y) (labels' : Labels M x' y') :
    Nonempty (rowGraph x ≃g rowGraph x') ∧ Nonempty (colGraph y ≃g colGraph y') := by
  sorry

/-- The columns `c 1, …, c m` are a basis of the column space modulo two. Each row is labelled
by its entries in these columns, and each column by its coordinates in the basis. -/
def ColumnLabels (M : Matrix I J ℝ) (c : Fin m → J) (y : J → Fin m → F) : Prop :=
  LinearIndependent F (fun k => (parity M).col (c k)) ∧
    Labels M (fun i k => parity M i (c k)) y

/-- Every basis of columns gives labels. -/
theorem column_labels (ext : Extreme M m) :
    (∃ c : Fin m → J, LinearIndependent F (fun k => (parity M).col (c k))) ∧
    ∀ c : Fin m → J, LinearIndependent F (fun k => (parity M).col (c k)) →
      ∃! y, ColumnLabels M c y := by
  sorry

/-- For the table or for its transpose, the graph of the columns has an isolated vertex for
every choice of a basis of columns. -/
theorem isolated_vertex (pos : 0 < m) (ext : Extreme M m) :
    (∀ (c : Fin m → J) (y : J → Fin m → F), ColumnLabels M c y →
      ∃ v, IsolatedVertex (colGraph y) v) ∨
    ∀ (c : Fin m → I) (x : I → Fin m → F), ColumnLabels M.transpose c x →
      ∃ v, IsolatedVertex (colGraph x) v := by
  sorry

/-- For an isolated vertex `v` keep the rows with a zero in the basis column `c v`. They are
half of the rows. The only two columns that agree on these rows are the zero column and
`c v`. -/
theorem two_halves (ext : Extreme M m) {c : Fin m → J} {y : J → Fin m → F}
    (labels : ColumnLabels M c y) {v : Fin m} (iso : IsolatedVertex (colGraph y) v) :
    2 * {i | M i (c v) = 0}.ncard = Fintype.card I ∧
    ∃ z, M.col z = 0 ∧ z ≠ c v ∧ ∀ j j', j ≠ j' →
      ((∀ i, M i (c v) = 0 → M i j = M i j') ↔ (j = z ∧ j' = c v) ∨ (j = c v ∧ j' = z)) := by
  sorry

end FiniteMath.Verification.ProductParityGraphs
