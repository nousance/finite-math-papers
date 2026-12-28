module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Review.BinaryProductProof.FrontGraphs
public import Review.BinaryProductProof.FrontStandard

@[expose] public section

/-! # Standard sets, and the two graphs of a pair of sets with a triangle

For functions `z_1, …, z_m` with values zero and one on a finite set, the products of these
functions are sorted. A set of indices is standard if its product is not a combination of
earlier ones. The standard sets with two elements are the edges of a graph.

Two finite sets of vectors in `ℝ^m` with all products zero or one, such that some of the
products form a triangular matrix of order `m`, give two such graphs. They have no common
edge. So the two sizes are at most the numbers of cliques and of stable sets of one of them.
The empty set counts as a clique and as a stable set. -/

noncomputable section
namespace FiniteMath.Verification.ProductStandardSets

open Set Module

variable {V X : Type} {m : ℕ}

/-! ## Standard sets -/

/-- The lexicographic order of two sets of the same size. The smallest of the elements that
lie in just one of them lies in `I`. -/
def LexLess (I J : Finset (Fin m)) : Prop := ∃ i ∈ I, i ∉ J ∧ ∀ j ∈ symmDiff I J, i ≤ j

/-- The colexicographic order of two sets of the same size. The largest of the elements that
lie in just one of them lies in `J`. -/
def ColexLess (I J : Finset (Fin m)) : Prop := ∃ j ∈ J, j ∉ I ∧ ∀ i ∈ symmDiff I J, i ≤ j

/-- The orders in use for sets of the same size are these two and their reverses. -/
def Order (r : Finset (Fin m) → Finset (Fin m) → Prop) : Prop :=
  r = LexLess ∨ r = ColexLess ∨ r = Function.swap LexLess ∨ r = Function.swap ColexLess

/-- Smaller sets come first, and sets of the same size are in the order `r`. -/
def Before (r : Finset (Fin m) → Finset (Fin m) → Prop) (I J : Finset (Fin m)) : Prop :=
  I.card < J.card ∨ I.card = J.card ∧ r I J

/-- The product of the functions with index in `I`. -/
def product (z : Fin m → X → ℝ) (I : Finset (Fin m)) (x : X) : ℝ := ∏ i ∈ I, z i x

/-- The product is not a linear combination of the products of the sets before `I`. -/
def Standard (r : Finset (Fin m) → Finset (Fin m) → Prop) (z : Fin m → X → ℝ)
    (I : Finset (Fin m)) : Prop :=
  product z I ∉ Submodule.span ℝ (product z '' {J | Before r J I})

/-- The functions given by polynomials of degree at most `k` in `z_1, …, z_m`. -/
def polynomials (z : Fin m → X → ℝ) (k : ℕ) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ {f | ∃ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k ∧
    f = fun x => MvPolynomial.eval (fun i => z i x) p}

/-- Functions with values zero and one that separate the points. -/
def Separating (z : Fin m → X → ℝ) : Prop :=
  (∀ i x, z i x = 0 ∨ z i x = 1) ∧ ∀ x x', (∀ i, z i x = z i x') → x = x'

variable {z : Fin m → X → ℝ} {r : Finset (Fin m) → Finset (Fin m) → Prop}

/-! ## The definitions of the library -/

theorem product_eq (z : Fin m → X → ℝ) : product z = SignProjection.Front.monomial z := by
  funext I x
  rw [product, SignProjection.Front.monomial, Finset.prod_apply]

theorem standard_iff {I : Finset (Fin m)} :
    Standard r z I ↔ SignProjection.Front.Standard r z I := by
  rw [Standard, product_eq]; rfl

theorem sums (hr : Order r) : ∃ w, SignProjection.Front.Sums r w := by
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨_, SignProjection.Front.sums_lex⟩
  · exact ⟨_, SignProjection.Front.sums_colex⟩
  · exact ⟨_, SignProjection.Front.sums_lex.swap⟩
  · exact ⟨_, SignProjection.Front.sums_colex.swap⟩

theorem square (hz : Separating z) (i : Fin m) : z i * z i = z i := by
  funext x
  rcases hz.1 i x with h | h <;> simp [h]

/-- The products of the standard sets are a basis of the space of all functions. The numbers
of standard sets, and of those with at most `k` elements, are dimensions. -/
theorem basis [Finite X] (hz : Separating z) (hr : Order r) :
    LinearIndependent ℝ (fun I : {I // Standard r z I} => product z I.val) ∧
    Submodule.span ℝ (product z '' {I | Standard r z I}) = ⊤ ∧
    {I | Standard r z I}.ncard = Nat.card X ∧
    ∀ k, {I | Standard r z I ∧ I.card ≤ k}.ncard = finrank ℝ (polynomials z k) := by
  obtain ⟨w, s⟩ := sums hr
  have h := s.basis (square hz) hz.2
  have same : Standard r z = SignProjection.Front.Standard r z :=
    funext fun I => propext standard_iff
  rw [same, product_eq]
  refine ⟨h.1, h.2.1, h.2.2.1, fun k => (h.2.2.2 k).trans ?_⟩
  rw [polynomials, SignProjection.Front.polynomials_span (square hz)]

#print axioms basis

/-- Every subset of a standard set is standard. -/
theorem subsets [Finite X] (hz : Separating z) (hr : Order r) {I J : Finset (Fin m)}
    (hI : Standard r z I) (le : J ⊆ I) : Standard r z J := by
  obtain ⟨w, s⟩ := sums hr
  rw [standard_iff] at hI ⊢
  exact s.subsets (square hz) hI le

#print axioms subsets

/-- A set that is standard for a part of the points is standard for all of them. -/
theorem restriction [Finite X] (hz : Separating z) (hr : Order r) {S : Set X}
    {I : Finset (Fin m)} (hI : Standard r (fun i (x : S) => z i x.val) I) : Standard r z I := by
  let _ := hz
  let _ := hr
  rw [standard_iff] at hI ⊢
  exact SignProjection.Front.standard_restriction hI

#print axioms restriction

/-- If `z_j` is a combination of `1` and of functions before it, then `j` lies in no standard
set. -/
theorem omitted [Finite X] (hz : Separating z) (hr : Order r) {j : Fin m}
    (hj : z j ∈ Submodule.span ℝ ({fun _ => 1} ∪ {f | ∃ k, Before r {k} {j} ∧ f = z k}))
    {I : Finset (Fin m)} (hI : Standard r z I) : j ∉ I := by
  obtain ⟨w, s⟩ := sums hr
  rw [standard_iff] at hI
  exact s.omitted (square hz) hj hI

#print axioms omitted

/-! ## The two graphs -/

/-- The edges are the standard sets with two elements. -/
def graph (r : Finset (Fin m) → Finset (Fin m) → Prop) (z : Fin m → X → ℝ) :
    SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ Standard r z {i, j}
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def stableSets (G : SimpleGraph V) : Set (Set V) := {S | G.IsIndepSet S}

def cliques (G : SimpleGraph V) : Set (Set V) := {C | G.IsClique C}

abbrev Space (m : ℕ) := Fin m → ℝ

variable {A B : Set (Space m)}

/-- Finite sets that contain the origin, with all products zero or one. -/
def BinaryPair (A B : Set (Space m)) : Prop :=
  A.Finite ∧ B.Finite ∧ 0 ∈ A ∧ 0 ∈ B ∧ ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1

/-- Elements `x_1, …, x_m` of `A` and `y_1, …, y_m` of `B` whose products form a triangular
matrix with ones on the diagonal. -/
def Triangle (A B : Set (Space m)) (x y : Fin m → Space m) : Prop :=
  (∀ i, x i ∈ A) ∧ (∀ j, y j ∈ B) ∧ (∀ i j, j < i → x i ⬝ᵥ y j = 0) ∧ ∀ i, x i ⬝ᵥ y i = 1

/-- The functions `x ↦ x ⬝ y_j` on `A`. -/
def xi (A : Set (Space m)) (y : Fin m → Space m) (j : Fin m) (x : A) : ℝ := x.val ⬝ᵥ y j

/-- The functions `y ↦ x_i ⬝ y` on `B`. -/
def eta (B : Set (Space m)) (x : Fin m → Space m) (i : Fin m) (y : B) : ℝ := x i ⬝ᵥ y.val

/-- The graph of `A` for one of the two orders and the graph of `B` for its reverse have no
common edge. So the graph of `A` bounds both sizes. -/
theorem two_orders (pair : BinaryPair A B) {x y : Fin m → Space m} (tri : Triangle A B x y)
    (hr : r = LexLess ∨ r = ColexLess) :
    (∀ i j, (graph r (xi A y)).Adj i j → ¬ (graph (Function.swap r) (eta B x)).Adj i j) ∧
    A.ncard ≤ (cliques (graph r (xi A y))).ncard ∧
    B.ncard ≤ (stableSets (graph r (xi A y))).ncard := by
  obtain ⟨fA, fB, zA, zB, bin⟩ := pair
  obtain ⟨hx, hy, low, diag⟩ := tri
  obtain ⟨w, hw, s⟩ : ∃ w, SignProjection.Front.Weight w ∧ SignProjection.Front.Sums r w := by
    rcases hr with rfl | rfl
    · exact ⟨_, SignProjection.Front.lex_weight m, SignProjection.Front.sums_lex⟩
    · exact ⟨_, SignProjection.Front.colex_weight m, SignProjection.Front.sums_colex⟩
  have h := SignProjection.Front.pair_orders fA fB zA zB bin hx hy low diag hw
  have same : ∀ {Y : Type} {r : Finset (Fin m) → Finset (Fin m) → Prop} {w : Fin m → ℤ}
      (_ : SignProjection.Front.Sums r w) (z : Fin m → Y → ℝ),
      graph r z = SignProjection.Front.graph w z := by
    intro Y r w s z
    ext i j
    refine ⟨fun h => ?_, fun h => ⟨h.1, ?_⟩⟩
    · exact (s.graph h.1).1 (standard_iff.1 h.2)
    · exact standard_iff.2 ((s.graph h.1).2 h)
  rw [same s, same s.swap, cliques, stableSets, SignProjection.Front.cl_cliques,
    SignProjection.Front.cl_stable]
  exact ⟨fun i j a b => h.1 i j ⟨a, b⟩, h.2⟩

#print axioms two_orders

end FiniteMath.Verification.ProductStandardSets
