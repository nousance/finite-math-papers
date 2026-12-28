module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Review.BinaryProductProof.FrontTranslateApex

@[expose] public section

/-! # Pairs of sets whose sizes are the numbers of cliques and stable sets of their graph

Two finite sets `A` and `B` of vectors in `ℝ^m` with all products zero or one and with a
triangle, as in the comparison `ProductStandardSets`. Their graph `G` is that of `A` for the
lexicographic order, and `|A| ≤ c(G)` and `|B| ≤ i(G)`, where `c` and `i` are the numbers of
cliques and of stable sets, the empty set included. The pair is tight if both are equalities.
The statements are the steps from tight pairs to a point of `A` outside a hyperplane that
contains the others. The indices are `0, …, m-1`, so the first vertex of the graph is `0`. -/

noncomputable section
namespace FiniteMath.Verification.ProductTightPairs

open Set Module

-- The proofs import more than the statement file. Without this instance the affine maps to `ℝ`
-- are read as there.
attribute [-instance] NormedAddTorsor.toAddTorsor

abbrev Space (m : ℕ) := Fin m → ℝ

variable {V X : Type} {m k : ℕ} {A B : Set (Space m)}

/-! ## Pairs of sets and graphs -/

/-- Finite sets that contain the origin, with all products zero or one. -/
def BinaryPair (A B : Set (Space m)) : Prop :=
  A.Finite ∧ B.Finite ∧ 0 ∈ A ∧ 0 ∈ B ∧ ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1

/-- Elements `x_1, …, x_m` of `A` and `y_1, …, y_m` of `B` whose products form a triangular
matrix with ones on the diagonal. -/
def Triangle (A B : Set (Space m)) (x y : Fin m → Space m) : Prop :=
  (∀ i, x i ∈ A) ∧ (∀ j, y j ∈ B) ∧ (∀ i j, j < i → x i ⬝ᵥ y j = 0) ∧ ∀ i, x i ⬝ᵥ y i = 1

def stableSets (G : SimpleGraph V) : Set (Set V) := {S | G.IsIndepSet S}

def cliques (G : SimpleGraph V) : Set (Set V) := {C | G.IsClique C}

/-- The vertices can be added one at a time, in the order `e`, such that each one is adjacent
to all earlier vertices or to none of them. The set `U` contains the places of the first kind.
Whether it contains the place `0` does not matter. -/
def Threshold [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (e : V ≃ Fin (Fintype.card V)) (U : Set (Fin (Fintype.card V))),
    ∀ v w, e v < e w → (G.Adj v w ↔ e w ∈ U)

/-- The lexicographic order of two sets of the same size. The smallest of the elements that
lie in just one of them lies in `I`. -/
def LexLess (I J : Finset (Fin m)) : Prop := ∃ i ∈ I, i ∉ J ∧ ∀ j ∈ symmDiff I J, i ≤ j

/-- The colexicographic order of two sets of the same size. The largest of the elements that
lie in just one of them lies in `J`. -/
def ColexLess (I J : Finset (Fin m)) : Prop := ∃ j ∈ J, j ∉ I ∧ ∀ i ∈ symmDiff I J, i ≤ j

/-- Smaller sets come first, and sets of the same size are in the order `r`. -/
def Before (r : Finset (Fin m) → Finset (Fin m) → Prop) (I J : Finset (Fin m)) : Prop :=
  I.card < J.card ∨ I.card = J.card ∧ r I J

/-- The product of the functions with index in `I`. -/
def product (z : Fin m → X → ℝ) (I : Finset (Fin m)) (x : X) : ℝ := ∏ i ∈ I, z i x

/-- The product is not a linear combination of the products of the sets before `I`. -/
def Standard (r : Finset (Fin m) → Finset (Fin m) → Prop) (z : Fin m → X → ℝ)
    (I : Finset (Fin m)) : Prop :=
  product z I ∉ Submodule.span ℝ (product z '' {J | Before r J I})

/-- The edges are the standard sets with two elements. -/
def graph (r : Finset (Fin m) → Finset (Fin m) → Prop) (z : Fin m → X → ℝ) :
    SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ Standard r z {i, j}
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The functions `x ↦ x ⬝ y_j` on `A`. -/
def xi (A : Set (Space m)) (y : Fin m → Space m) (j : Fin m) (x : A) : ℝ := x.val ⬝ᵥ y j

/-- The graph `G` of a triangle, for the lexicographic order. It depends only on `A` and on
`y_1, …, y_m`. -/
def lexGraph (A : Set (Space m)) (y : Fin m → Space m) : SimpleGraph (Fin m) :=
  graph LexLess (xi A y)

/-- Both sizes are equal to their bounds. -/
def Tight (A B : Set (Space m)) (y : Fin m → Space m) : Prop :=
  A.ncard = (cliques (lexGraph A y)).ncard ∧ B.ncard = (stableSets (lexGraph A y)).ncard

/-! ## The first cut -/

/-- Coordinates on the hyperplane `W` of all `x` with `x ⬝ y = 0`: a linear map from `ℝ^m` to
`ℝ^(m+1)` that is injective and has the image `W`. -/
def Coordinates (e : Space m →ₗ[ℝ] Space (m+1)) (y : Space (m+1)) : Prop :=
  Function.Injective e ∧ range e = {x | x ⬝ᵥ y = 0}

/-- The set `A'` of the points of `A` in `W`. -/
def points (e : Space m →ₗ[ℝ] Space (m+1)) (A : Set (Space (m+1))) : Set (Space m) :=
  {x | e x ∈ A}

/-- The vector `y'` with `x ⬝ y' = e x ⬝ y` for all `x`. It stands for the linear form that
`y` gives on `W`. -/
def form (e : Space m →ₗ[ℝ] Space (m+1)) (y : Space (m+1)) : Space m :=
  fun j => e (Pi.single j 1) ⬝ᵥ y

/-- The set `B'` of the linear forms on `W` that are given by the elements of `B`. -/
def forms (e : Space m →ₗ[ℝ] Space (m+1)) (B : Set (Space (m+1))) : Set (Space m) :=
  form e '' B

/-- The forms `y_1, …, y_m` on `W`, without `y_0`. -/
def tail (e : Space m →ₗ[ℝ] Space (m+1)) (y : Fin (m+1) → Space (m+1)) : Fin m → Space m :=
  fun l => form e (y l.succ)

/-- The set `R` of the points of `A` outside `W`. -/
def rest (A : Set (Space m)) (y : Space m) : Set (Space m) := {x ∈ A | x ⬝ᵥ y ≠ 0}

/-- The set `D` of the forms on `W` that come from two elements of `B`. -/
def doubles (e : Space m →ₗ[ℝ] Space (m+1)) (B : Set (Space (m+1))) : Set (Space m) :=
  {z | ∃ y ∈ B, ∃ y' ∈ B, y ≠ y' ∧ form e y = z ∧ form e y' = z}

/-- The set `N`. On the linear span `E` of the differences of points of `R`, the function
`x ↦ x ⬝ y_l` is not a combination of the earlier ones, where `y_0` is left out. -/
def directions (A : Set (Space (m+1))) (y : Fin (m+1) → Space (m+1)) : Set (Fin m) :=
  {l | (fun v : vectorSpan ℝ (rest A (y 0)) => v.val ⬝ᵥ y l.succ) ∉ Submodule.span ℝ
    {f | ∃ j < l, f = fun v : vectorSpan ℝ (rest A (y 0)) => v.val ⬝ᵥ y j.succ}}

section Cut
variable {A B : Set (Space (m+1))} {x y : Fin (m+1) → Space (m+1)}
  {e : Space m →ₗ[ℝ] Space (m+1)}

/-- The cut gives a pair with a triangle in one dimension less. -/
theorem first_cut (pair : BinaryPair A B) (tri : Triangle A B x y) (he : Coordinates e (y 0)) :
    BinaryPair (points e A) (forms e B) ∧
    (∃ x', (∀ i, e (x' i) = x i.succ) ∧ Triangle (points e A) (forms e B) x' (tail e y)) ∧
    A.ncard = (points e A).ncard + (rest A (y 0)).ncard ∧
    B.ncard = (forms e B).ncard + (doubles e B).ncard :=
  SignProjection.Front.Translate.first_cut pair tri he

#print axioms first_cut

/-- The graph `G'` of the smaller pair is a subgraph of `G` without the first vertex, which is
adjacent to every `l` in `N`. The two parts that are cut off are bounded by cliques inside `N`
and by stable sets of `G'` outside `N`. -/
theorem cut (pair : BinaryPair A B) (tri : Triangle A B x y) (he : Coordinates e (y 0)) :
    (∀ i j, (lexGraph (points e A) (tail e y)).Adj i j → (lexGraph A y).Adj i.succ j.succ) ∧
    (∀ l ∈ directions A y, (lexGraph A y).Adj 0 l.succ) ∧
    (rest A (y 0)).ncard ≤
      (cliques ((lexGraph A y).induce (Fin.succ '' directions A y))).ncard ∧
    (doubles e B).ncard ≤
      (stableSets ((lexGraph (points e A) (tail e y)).induce (directions A y)ᶜ)).ncard :=
  SignProjection.Front.Translate.cut pair tri he

#print axioms cut

/-- For a tight pair `N` is the set of all neighbours of the first vertex, the smaller pair is
tight and its graph is `G` without the first vertex. -/
theorem tight_cut (pair : BinaryPair A B) (tri : Triangle A B x y) (he : Coordinates e (y 0))
    (tight : Tight A B y) :
    (∀ l, l ∈ directions A y ↔ (lexGraph A y).Adj 0 l.succ) ∧
    (rest A (y 0)).ncard =
      (cliques ((lexGraph A y).induce (Fin.succ '' directions A y))).ncard ∧
    lexGraph (points e A) (tail e y) = (lexGraph A y).comap Fin.succ ∧
    Tight (points e A) (forms e B) (tail e y) :=
  SignProjection.Front.Translate.tight_cut pair tri he tight

#print axioms tight_cut

end Cut

/-- The functions `x ↦ x ⬝ y` and `x ↦ 1 - x ⬝ y` with `y` in `B`. -/
def functions (B : Set (Space m)) : Set (Space m → ℝ) :=
  {φ | ∃ y ∈ B, (φ = fun x => x ⬝ᵥ y) ∨ φ = fun x => 1 - x ⬝ᵥ y}

/-- Nothing can be added to a tight pair: no affine function with values zero and one on `A`,
and no point at which the elements of `B` have values zero and one. -/
theorem complete (pair : BinaryPair A B) {x y : Fin m → Space m} (tri : Triangle A B x y)
    (tight : Tight A B y) :
    (∀ φ : Space m →ᵃ[ℝ] ℝ, (∀ p ∈ A, φ p = 0 ∨ φ p = 1) → ⇑φ ∈ functions B) ∧
    ∀ p : Space m, (∀ q ∈ B, p ⬝ᵥ q = 0 ∨ p ⬝ᵥ q = 1) → p ∈ A :=
  SignProjection.Front.Translate.complete pair tri tight

#print axioms complete

/-! ## Other origins and chains -/

/-- The first set of the pair at `p`. -/
def pointsAt (p : Space m) (A : Set (Space m)) : Set (Space m) := (fun x => x - p) '' A

/-- The second set of the pair at `p`. An element `y` with `p ⬝ y = 1` is replaced by `-y`. -/
def formsAt (p : Space m) (B : Set (Space m)) : Set (Space m) :=
  {z | ∃ y ∈ B, (p ⬝ᵥ y = 0 ∧ z = y) ∨ (p ⬝ᵥ y = 1 ∧ z = -y)}

/-- A chain of length `k`: nonempty sets `T = S 0 ⊃ S 1 ⊃ ⋯ ⊃ S k`, no two of them equal. Each
one after the first is the set of zeros in the one before of one of the functions of `B`. -/
def Chain (T B : Set (Space m)) (S : Fin (k+1) → Set (Space m)) : Prop :=
  S 0 = T ∧ (∀ i, (S i).Nonempty) ∧ Function.Injective S ∧
    ∀ i : Fin k, ∃ φ ∈ functions B, S i.succ = {x ∈ S i.castSucc | φ x = 0}

/-- There is a chain of length `m` if and only if there is a triangle at some point. -/
theorem chain_iff (pair : BinaryPair A B) :
    (∃ S : Fin (m+1) → Set (Space m), Chain A B S) ↔
      ∃ p ∈ A, ∃ x y, Triangle (pointsAt p A) (formsAt p B) x y :=
  SignProjection.Front.Translate.chain_iff pair

#print axioms chain_iff

/-- There is a chain, and for every triangle at every point the pair is tight and its graph is
a threshold graph. -/
def FullyTight (A B : Set (Space m)) : Prop :=
  (∃ S : Fin (m+1) → Set (Space m), Chain A B S) ∧
    ∀ p ∈ A, ∀ x y, Triangle (pointsAt p A) (formsAt p B) x y →
      Tight (pointsAt p A) (formsAt p B) y ∧ Threshold (lexGraph (pointsAt p A) y)

/-- The sets `F_m`. The first is `{(1, 1)}`. The next one consists of the maximal pairs among
`(2a, b+1)` and `(a+1, 2b)` with `(a, b)` in the one before. Pairs of numbers are compared in
both entries. -/
def front : ℕ → Set (ℕ × ℕ)
  | 0 => {(1, 1)}
  | m + 1 => {p | Maximal (fun q : ℕ × ℕ =>
      ∃ a b, (a, b) ∈ front m ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b))) p}

theorem front_same : ∀ m, front m = SignProjection.Front.front m
  | 0 => rfl
  | m + 1 => by simp only [front, SignProjection.Front.front, front_same m]

/-- A pair with a chain and with sizes in `F_m` is fully tight. -/
theorem fully_tight (pos : 1 ≤ m) (pair : BinaryPair A B)
    (chain : ∃ S : Fin (m+1) → Set (Space m), Chain A B S)
    (sizes : (A.ncard, B.ncard) ∈ front m) : FullyTight A B :=
  let _ := pos
  SignProjection.Front.Translate.fully_tight pair chain (front_same m ▸ sizes)

#print axioms fully_tight

/-- The first cut of a fully tight pair is fully tight. -/
theorem fully_tight_cut (pos : 1 ≤ m) {A B : Set (Space (m+1))} (pair : BinaryPair A B)
    (full : FullyTight A B) {x y : Fin (m+1) → Space (m+1)} (tri : Triangle A B x y)
    {e : Space m →ₗ[ℝ] Space (m+1)} (he : Coordinates e (y 0)) :
    FullyTight (points e A) (forms e B) :=
  let _ := pos
  SignProjection.Front.Translate.fully_tight_cut pair full tri he

#print axioms fully_tight_cut

/-! ## Isolated vertices -/

/-- The number of cliques with `k` vertices. -/
def cliqueNumber (G : SimpleGraph V) (k : ℕ) : ℕ := {C ∈ cliques G | C.ncard = k}.ncard

/-- The functions given by polynomials of degree at most `k` in `z_1, …, z_m`. -/
def polynomials (z : Fin m → X → ℝ) (k : ℕ) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ {f | ∃ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k ∧
    f = fun x => MvPolynomial.eval (fun i => z i x) p}

/-- For a tight pair the numbers of cliques of each size are differences of dimensions. For
the colexicographic order this holds if the graph of `A` has `|A|` cliques. -/
theorem clique_numbers (pair : BinaryPair A B) {x y : Fin m → Space m} (tri : Triangle A B x y)
    (tight : Tight A B y) {G : SimpleGraph (Fin m)} (hG : G = lexGraph A y ∨
      G = graph ColexLess (xi A y) ∧ (cliques G).ncard = A.ncard) :
    cliqueNumber G 0 = finrank ℝ (polynomials (xi A y) 0) ∧
    ∀ k, (cliqueNumber G (k+1) : ℤ) =
      finrank ℝ (polynomials (xi A y) (k+1)) - finrank ℝ (polynomials (xi A y) k) :=
  SignProjection.Front.Translate.clique_numbers pair tri tight hG

#print axioms clique_numbers

def IsolatedVertex (G : SimpleGraph V) (v : V) : Prop := ∀ w, ¬ G.Adj v w

def UniversalVertex (G : SimpleGraph V) (v : V) : Prop := ∀ w, w ≠ v → G.Adj v w

/-- A threshold graph with at least two vertices has an isolated or a universal vertex, and not
both. The alternating sum of the clique numbers decides which. -/
theorem isolated_or_universal [Fintype V] {G : SimpleGraph V} (thr : Threshold G)
    (two : 2 ≤ Fintype.card V) :
    ((∃ v, IsolatedVertex G v) ∨ ∃ v, UniversalVertex G v) ∧
    ¬ ((∃ v, IsolatedVertex G v) ∧ ∃ v, UniversalVertex G v) ∧
    ((∃ v, IsolatedVertex G v) ↔
      ∑ k ∈ Finset.range (Fintype.card V + 1), (-1 : ℤ)^k * cliqueNumber G k < 0) :=
  SignProjection.Front.Translate.isolated_or_universal thr two

#print axioms isolated_or_universal

/-- The graph of some triangle at some point of `A` has an isolated vertex. -/
def Isolated (A B : Set (Space m)) : Prop :=
  ∃ p ∈ A, ∃ x y, Triangle (pointsAt p A) (formsAt p B) x y ∧
    ∃ v, IsolatedVertex (lexGraph (pointsAt p A) y) v

/-! ## A point outside a hyperplane that contains the others -/

/-- An affine function is one at `ρ` and zero at the other points of `A`. -/
def Apex (A : Set (Space m)) (ρ : Space m) : Prop :=
  ρ ∈ A ∧ ∃ φ : Space m →ᵃ[ℝ] ℝ, φ ρ = 1 ∧ ∀ x ∈ A, x ≠ ρ → φ x = 0

/-- If an apex is removed from `A`, the affine dimension is lower by one, and the remaining
set has a chain of this length. -/
theorem without_apex {A B : Set (Space (m+1))} (pair : BinaryPair A B)
    (chain : ∃ S : Fin (m+2) → Set (Space (m+1)), Chain A B S) {ρ : Space (m+1)}
    (apex : Apex A ρ) :
    finrank ℝ (vectorSpan ℝ (A \ {ρ})) = m ∧
    ∃ S : Fin (m+1) → Set (Space (m+1)), Chain (A \ {ρ}) B S :=
  SignProjection.Front.Translate.without_apex pair chain apex

#print axioms without_apex

/-- A fully tight pair that is isolated has an apex. -/
theorem apex (pos : 1 ≤ m) (pair : BinaryPair A B) (full : FullyTight A B)
    (iso : Isolated A B) : ∃ ρ, Apex A ρ :=
  SignProjection.Front.Translate.apex pos pair full iso

#print axioms apex

end FiniteMath.Verification.ProductTightPairs
