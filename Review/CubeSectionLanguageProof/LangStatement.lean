module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-! # The definitions of the statements on constraint languages

The definitions of the statement file `Review/CubeSectionLanguages/Challenge.lean`, with the same names
and the same text. The proof modules and the solution import them from here. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages

open Finset Filter Real Matrix
open scoped Classical Topology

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

/-- The densities `c / 2^k` of the counts of `L`, on any number `k` of variables. -/
def densities (L : Set Relation) : Set ℝ :=
  {y | ∃ k, ∃ c ∈ counts L k, y = c / 2^k}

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

/-- `a` is a sum of at most `T` powers of two, repetitions allowed. -/
def IsPowerSum (T a : ℕ) : Prop :=
  ∃ E : List ℕ, E.length ≤ T ∧ a = (E.map (2 ^ ·)).sum

/-- `t = ⌊log_{4/3} (1/α)⌋`. -/
def steps (α : ℝ) : ℕ := ⌊logb (4/3) (1/α)⌋₊

/-- The tests: the relations `{x | c₀ + c₁ x₁ + ⋯ + c_r x_r ∈ {0,1}}` with real coefficients. -/
def tests : Set Relation :=
  {R | ∃ (c₀ : ℝ) (c : Fin R.arity → ℝ),
    R.tuples = {x | c₀ + ∑ i, c i * (x i).val = 0 ∨ c₀ + ∑ i, c i * (x i).val = 1}}

/-- `𝒦₂`: the clauses with one or two literals, `{0,1}^r` without one assignment `ξ`, `r ≤ 2`. -/
def clauses2 : Set Relation :=
  {R | R.arity ≤ 2 ∧ ∃ ξ, R.tuples = {ξ}ᶜ}

/-- `S_k`: sizes of sections by linear `k`-planes, in every ambient dimension. -/
def linearSizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    Module.finrank ℝ V = k ∧ q = {x : Fin n → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

/-- `Γ(k)`: numbers of independent sets, the empty set included, of graphs on `k` vertices. -/
def graphs (k : ℕ) : Set ℕ :=
  {q | ∃ G : SimpleGraph (Fin k), q = {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard}

/-- The clause `¬x ∨ ¬y`. -/
def nand2 : Relation := ⟨2, by norm_num, {![1, 1]}ᶜ⟩

/-- The formula on `k` variables with the clause `¬x_u ∨ ¬x_v` for each pair `(u, v) = e j` of a list. -/
def edgeFormula {k m : ℕ} (e : Fin m → Fin k × Fin k) : Formula k :=
  ⟨m, fun _ => nand2, fun j => ![(e j).1, (e j).2]⟩

/-- `𝒮`: the densities `a / 2^k` with `k ≥ 1` and `a ∈ S_k`, together with zero. -/
def sectionDensities : Set ℝ :=
  {y | ∃ k, 1 ≤ k ∧ ∃ a ∈ linearSizes k, y = a / 2^k} ∪ {0}

/-- `𝒢`: the independence densities `a / 2^k` of graphs on `k` vertices, `a ∈ Γ(k)`. -/
def graphDensities : Set ℝ :=
  {y | ∃ k, ∃ a ∈ graphs k, y = a / 2^k}

end FiniteMath.Verification.CubeSectionLanguages
