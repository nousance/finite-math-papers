module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Review.BinaryProductProof.FrontTablePair

@[expose] public section

/-! # The sign tables of extremal pairs of sets

Two finite sets of vectors in `ℝ^m` with all products zero or one, whose sizes are one of
the maximal pairs `F_m`. If the first set has a chain of `m+1` sections, then the sign table
of the products is the table of the cliques and stable sets of a threshold graph, up to
permutations and sign changes of rows and columns. The empty set counts as a clique and as a
stable set. -/

noncomputable section
namespace FiniteMath.Verification.ProductThresholdTable

open Set

abbrev Space (m : ℕ) := Fin m → ℝ

variable {V : Type} {m : ℕ} {A B : Set (Space m)}

/-- The sets `F_m`. The first is `{(1, 1)}`. The next one consists of the maximal pairs among
`(2a, b+1)` and `(a+1, 2b)` with `(a, b)` in the one before. Pairs of numbers are compared in
both entries. -/
def front : ℕ → Set (ℕ × ℕ)
  | 0 => {(1, 1)}
  | m + 1 => {p | Maximal (fun q : ℕ × ℕ =>
      ∃ a b, (a, b) ∈ front m ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b))) p}

/-- Finite sets that contain the origin, with all products zero or one. -/
def BinaryPair (A B : Set (Space m)) : Prop :=
  A.Finite ∧ B.Finite ∧ 0 ∈ A ∧ 0 ∈ B ∧ ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1

/-- The affine functions `x ↦ x ⬝ y` and `x ↦ 1 - x ⬝ y` with `y` in `B`. -/
def functions (B : Set (Space m)) : Set (Space m → ℝ) :=
  {φ | ∃ y ∈ B, (φ = fun x => x ⬝ᵥ y) ∨ φ = fun x => 1 - x ⬝ᵥ y}

/-- Nonempty sets `A = S 0 ⊃ S 1 ⊃ ⋯ ⊃ S m`, no two of them equal. Each one after the first
is the set of zeros in the one before of one of these functions. The dimension drops in every
step, so `S m` is a single point. -/
def Chain (A B : Set (Space m)) (S : Fin (m+1) → Set (Space m)) : Prop :=
  S 0 = A ∧ (∀ i, (S i).Nonempty) ∧ Function.Injective S ∧
    ∀ i : Fin m, ∃ φ ∈ functions B, S i.succ = {x ∈ S i.castSucc | φ x = 0}

def stableSets (G : SimpleGraph V) : Set (Set V) := {S | G.IsIndepSet S}

def cliques (G : SimpleGraph V) : Set (Set V) := {C | G.IsClique C}

/-- The vertices can be added one at a time, in the order `e`, such that each one is adjacent
to all earlier vertices or to none of them. The set `U` contains the places of the first kind.
Whether it contains the place `0` does not matter. -/
def Threshold [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (e : V ≃ Fin (Fintype.card V)) (U : Set (Fin (Fintype.card V))),
    ∀ v w, e v < e w → (G.Adj v w ↔ e w ∈ U)

/-- The sign table `1 - 2 (x ⬝ y)` is the table `1 - 2 |K ∩ I|` of the cliques `K` and the
stable sets `I` of the graph, up to permutations and sign changes of rows and columns. -/
def TableOf (A B : Set (Space m)) (G : SimpleGraph V) : Prop :=
  ∃ (e : A ≃ cliques G) (f : B ≃ stableSets G) (r : A → ℝ) (c : B → ℝ),
    (∀ x, r x = 1 ∨ r x = -1) ∧ (∀ y, c y = 1 ∨ c y = -1) ∧
    ∀ x y, 1 - 2 * (x.val ⬝ᵥ y.val) = r x * c y * (1 - 2 * ((e x).val ∩ (f y).val).ncard)

/-- The sets are those of the library. -/
theorem front_same : ∀ m, front m = SignProjection.Front.front m
  | 0 => rfl
  | m + 1 => by simp only [front, SignProjection.Front.front, front_same m]

/-- The table of a pair with a chain and with sizes in `F_m`. -/
theorem threshold_table (pair : BinaryPair A B) (chain : ∃ S, Chain A B S)
    (sizes : (A.ncard, B.ncard) ∈ front m) :
    ∃ G : SimpleGraph (Fin m), Threshold G ∧ TableOf A B G := by
  obtain ⟨fA, fB, zA, zB, bin⟩ := pair
  obtain ⟨S, first, ne, inj, step⟩ := chain
  obtain ⟨φ, f⟩ := SignProjection.Front.chain_flag bin first ne inj fun i => by
    obtain ⟨φ, ⟨y, hy, h⟩, e⟩ := step i
    rcases h with rfl | rfl
    · exact ⟨y, hy, .inl e⟩
    · exact ⟨y, hy, .inr e⟩
  exact SignProjection.Front.pair_table fA fB zA zB bin f (front_same m ▸ sizes)

#print axioms threshold_table

end FiniteMath.Verification.ProductThresholdTable
