module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-! # Counts of formulas over a constraint language

A relation of arity `r` is a set of assignments of `r` variables with values `0` and `1`, here the
elements of `ZMod 2`. A formula over a language `L` on `k` variables applies relations of `L` to
some of the variables, which may repeat, and its count is its number of solutions. For languages
of bounded arity the theorems say that the densities of the counts are well-ordered, and that the
counts above each density are sums of boundedly many powers of two, or polynomially many, exactly
under the condition (CA) of conditional affineness. -/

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

/-- Lemma 11.1, first sentence: systems of tests give the sizes of sections and zero, and clauses with
one or two literals lie between graphs and tests. -/
theorem as_formulas (k : ℕ) (hk : 1 ≤ k) :
    counts tests k = linearSizes k ∪ {0} ∧
    graphs k ⊆ counts clauses2 k ∧ counts clauses2 k ⊆ counts tests k := by
  sorry

/-- Lemma 11.1, second sentence: the number of independent sets of a graph is the count of the formula
with the clause `¬x_u ∨ ¬x_v` for each edge `uv`. The list `e` contains every edge, in one of its two
directions or in both, and nothing else. -/
theorem graph_formula {k m : ℕ} (G : SimpleGraph (Fin k)) (e : Fin m → Fin k × Fin k)
    (he : ∀ u v, G.Adj u v ↔ ∃ j, e j = (u, v) ∨ e j = (v, u)) :
    {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard = #(edgeFormula e).solutions := by
  sorry

/-- The remarks before Theorem 1.5: `𝒮` is the set of densities of the tests, and the densities of `𝒦₂`
lie between `𝒢 ∪ {0}` and `𝒮`. -/
theorem language_densities :
    densities tests = sectionDensities ∧
    graphDensities ∪ {0} ⊆ densities clauses2 ∧ densities clauses2 ⊆ sectionDensities := by
  sorry

/-- Lemma 11.2: under (CA), a restriction of a minor of a relation of `L` that is not full contains at
most `3/4` of the assignments of its free coordinates, of which there are `s - #B`. -/
theorem ratio (L : Set Relation) (hL : CA L) {R : Relation} (hR : R ∈ L) {s : ℕ}
    (p : Fin R.arity → Fin s) (hp : Function.Surjective p) (B : Finset (Fin s)) (β : B → ZMod 2)
    (h : restrict (minor R p) B β ≠ Set.univ) :
    ((restrict (minor R p) B β).ncard : ℝ) ≤ 3/4 * 2^(s - #B) := by
  sorry

/-- Theorem 11.3: under (CA), if the relations that are not affine have arity at most `r`, a formula
with at least `α 2^k` solutions has at most `r t` controls, and for every assignment `γ` the number of
solutions that agree with `γ` on the controls is zero or a power of two. -/
theorem power_sums (L : Set Relation) (hL : CA L) (r : ℕ)
    (hr : ∀ R ∈ L, ¬ IsAffine R.tuples → R.arity ≤ r) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    {k : ℕ} (φ : Formula k) (hφ : ∀ j, φ.rel j ∈ L) (hc : α * 2^k ≤ #φ.solutions) :
    ∃ E : Finset (Fin k), #E ≤ r * steps α ∧ ∀ γ : Fin k → ZMod 2,
      #{x ∈ φ.solutions | ∀ i ∈ E, x i = γ i} = 0 ∨
      ∃ e : ℕ, #{x ∈ φ.solutions | ∀ i ∈ E, x i = γ i} = 2^e := by
  sorry

/-- Theorem 11.3, the counts: each count at least `α 2^k` is a sum of at most `2^(r t)` powers of two. -/
theorem power_sums_counts (L : Set Relation) (hL : CA L) (r : ℕ)
    (hr : ∀ R ∈ L, ¬ IsAffine R.tuples → R.arity ≤ r) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (k : ℕ) :
    ∀ c ∈ counts L k, α * 2^k ≤ c → IsPowerSum (2^(r * steps α)) c := by
  sorry

/-- Lemma 11.4: a set of assignments of `s ≥ 2` variables that is not affine, although it becomes affine
when any one coordinate is fixed to any value, has exactly three elements. -/
theorem three_points {s : ℕ} (hs : 2 ≤ s) (Q : Set (Fin s → ZMod 2)) (hQ : ¬ IsAffine Q)
    (h : ∀ (i : Fin s) (β : ({i} : Finset (Fin s)) → ZMod 2), IsAffine (restrict Q {i} β)) :
    Q.ncard = 3 := by
  sorry

/-- Theorem 11.5: without (CA), for some `b ≥ 1` the counts on `k + b` variables in `[2^k, 2^(k+b)]`
outgrow every power of `k`. If the arity is at most `r`, then `b ≤ r - 2`. -/
theorem necessary (L : Set Relation) (h : ¬ CA L) :
    ∃ b, 1 ≤ b ∧ (∀ r, (∀ R ∈ L, R.arity ≤ r) → b ≤ r - 2) ∧
      ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧
        ∀ᶠ k in atTop, c * k^D ≤ (counts L (k+b) ∩ Set.Icc (2^k) (2^(k+b))).ncard := by
  sorry

/-- Theorem 1.4, first item: for arity at most `r` the densities contain no infinite increasing
sequence, and `|N_L(k)| = o(2^k)`. -/
theorem sorting_one (L : Set Relation) (r : ℕ) (hr : ∀ R ∈ L, R.arity ≤ r) :
    (¬ ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ n, f n ∈ densities L) ∧
    Tendsto (fun k : ℕ => ((counts L k).ncard : ℝ) / 2^k) atTop (𝓝 0) := by
  sorry

/-- Theorem 1.4, second item: for arity at most `r`, (CA) holds exactly when every count at least
`α 2^k` is a sum of at most `2^(r t)` powers of two, and exactly when the counts at least `α 2^k`
are polynomially many in `k`, for every `α`. -/
theorem sorting_two (L : Set Relation) (r : ℕ) (hr : ∀ R ∈ L, R.arity ≤ r) :
    (CA L ↔ ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ k, ∀ a ∈ counts L k, α * 2^k ≤ a →
      IsPowerSum (2^(r * steps α)) a) ∧
    (CA L ↔ ∀ α : ℝ, 0 < α → ∃ C e : ℕ, ∀ k,
      {a ∈ counts L k | α * 2^k ≤ a}.ncard ≤ C * (k+1)^e) := by
  sorry

/-- Theorem 1.4, third item: if (CA) fails for arity at most `r`, then `r ≥ 3`, and for some
`1 ≤ b ≤ r - 2` the counts on `k + b` variables in `[2^k, 2^(k+b)]` outgrow every power of `k`. -/
theorem sorting_three (L : Set Relation) (r : ℕ) (hr : ∀ R ∈ L, R.arity ≤ r) (h : ¬ CA L) :
    3 ≤ r ∧ ∃ b, 1 ≤ b ∧ b ≤ r - 2 ∧ ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, c * k^D ≤ (counts L (k+b) ∩ Set.Icc (2^k) (2^(k+b))).ncard := by
  sorry

end FiniteMath.Verification.CubeSectionLanguages
