module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Digits.Defs

@[expose] public section

/-! # The definitions of the statements on three examples

The definitions of the statement file `Review/CubeSectionExamples/Challenge.lean`, with the same names
and the same text. The proof modules and the solution import them from here. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionExamples

open Finset Filter Real Matrix
open scoped Classical

/-- A relation of arity `r ≥ 1`: a set of assignments of `r` variables with values in `ZMod 2`. -/
structure Relation where
  arity : ℕ
  one_le : 1 ≤ arity
  tuples : Set (Fin arity → ZMod 2)

/-- A formula on the variables `0, …, k-1`. Constraint `j` applies the relation `rel j` to the
variables `var j 0, var j 1, …`, which need not be distinct. -/
structure Formula (k : ℕ) where
  size : ℕ
  rel : Fin size → Relation
  var : ∀ j, Fin (rel j).arity → Fin k

/-- The solutions of a formula. -/
def Formula.solutions {k : ℕ} (φ : Formula k) : Finset (Fin k → ZMod 2) :=
  univ.filter fun x => ∀ j, (fun i => x (φ.var j i)) ∈ (φ.rel j).tuples

/-- `N_L(k)`: the counts of the formulas over `L` on `k` variables. -/
def counts (L : Set Relation) (k : ℕ) : Set ℕ :=
  {c | ∃ φ : Formula k, (∀ j, φ.rel j ∈ L) ∧ c = #φ.solutions}

/-- The minor of `R` for `p`: the `z` with `(z (p 0), z (p 1), …) ∈ R`. In `CA` the map `p` is
surjective, so that the minor identifies coordinates of `R`. -/
def minor (R : Relation) {s : ℕ} (p : Fin R.arity → Fin s) : Set (Fin s → ZMod 2) :=
  {z | z ∘ p ∈ R.tuples}

/-- The restriction `Q|_β` to the values `β` on the coordinates in `B`: the assignments `y` of the
free coordinates, those outside `B`, such that `Q` contains the tuple with `β` on `B` and `y`
elsewhere. -/
def restrict {s : ℕ} (Q : Set (Fin s → ZMod 2)) (B : Finset (Fin s)) (β : B → ZMod 2) :
    Set ({i // i ∉ B} → ZMod 2) :=
  {y | (fun i => if h : i ∈ B then β ⟨i, h⟩ else y ⟨i, h⟩) ∈ Q}

/-- Affine over `𝔽₂`: the set of solutions of a system of linear equations over `ZMod 2`. An
inconsistent system gives the empty set, the empty system the full one. -/
def IsAffine {Y : Type} [Fintype Y] (A : Set (Y → ZMod 2)) : Prop :=
  ∃ (m : ℕ) (M : Matrix (Fin m) Y (ZMod 2)) (c : Fin m → ZMod 2), A = {y | M *ᵥ y = c}

/-- (CA), conditional affineness: for every minor of a relation of `L` and every set `B` of its
coordinates that leaves at least two of them free, if the restriction to some values on `B` is
full, then the restriction to any values on `B` is affine. -/
def CA (L : Set Relation) : Prop :=
  ∀ R ∈ L, ∀ (s : ℕ) (p : Fin R.arity → Fin s), Function.Surjective p →
    ∀ B : Finset (Fin s), 2 ≤ s - #B →
      (∃ β, restrict (minor R p) B β = Set.univ) →
      ∀ β', IsAffine (restrict (minor R p) B β')

/-- `Γ(k)`: numbers of independent sets, the empty set included, of graphs on `k` vertices. -/
def graphs (k : ℕ) : Set ℕ :=
  {q | ∃ G : SimpleGraph (Fin k), q = {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard}

/-- The clauses with three literals: `{0,1}^3` without one assignment `ξ`. -/
def clauses3 : Set Relation :=
  {R | R.arity = 3 ∧ ∃ ξ, R.tuples = {ξ}ᶜ}

/-- An operation of arity `m` on `{0,1}`. -/
abbrev Operation (m : ℕ) := (Fin m → ZMod 2) → ZMod 2

/-- `f` preserves `R`: applied coordinatewise to any `m` elements `t 0, …, t (m-1)` of `R`, it gives
an element of `R`. -/
def Preserves {m : ℕ} (f : Operation m) (R : Relation) : Prop :=
  ∀ t : Fin m → Fin R.arity → ZMod 2, (∀ i, t i ∈ R.tuples) → (fun j => f fun i => t i j) ∈ R.tuples

/-- `Pol(L)`: the operations that preserve every relation of `L`. -/
def Pol (L : Set Relation) : ∀ m, Set (Operation m) :=
  fun _ => {f | ∀ R ∈ L, Preserves f R}

/-- The projections. -/
def projections : ∀ m, Set (Operation m) :=
  fun m => {f | ∃ i : Fin m, f = fun x => x i}

/-- The clause `x ∨ y`. -/
def or2 : Relation := ⟨2, by norm_num, {x | x 0 = 1 ∨ x 1 = 1}⟩

/-- The clause `x ∨ y ∨ z`. -/
def or3 : Relation := ⟨3, by norm_num, {x | x 0 = 1 ∨ x 1 = 1 ∨ x 2 = 1}⟩

/-- `P₃`: the relation `x + y + z = 0` over `𝔽₂`. -/
def parity3 : Relation := ⟨3, by norm_num, {x | x 0 + x 1 + x 2 = 0}⟩

/-- `𝓜`: the relations on `{0,1}^r`, for all `r ≥ 1`, given by one equation
`a₁ x₁ + ⋯ + a_r x_r ≡ b` modulo three with `a_i ∈ {1,2}` and `b ∈ {0,1,2}`. -/
def modular : Set Relation :=
  {R | ∃ (a : Fin R.arity → ZMod 3) (b : ZMod 3), (∀ i, a i ≠ 0) ∧
    R.tuples = {x | ∑ i, a i * ((x i).val : ZMod 3) = b}}

end FiniteMath.Verification.CubeSectionExamples
