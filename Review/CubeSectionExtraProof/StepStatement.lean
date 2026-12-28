module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! # Steps in the comparison of dense sections and graphs

A section of the cube by a `k`-plane is replaced by a space `U` of dimension `k + 1` and its sign
vectors. A subspace `W` of `U` on which many coordinates agree up to sign splits the sign vectors
into classes modulo `W`. The theorems give the number of sign vectors in each class, the sizes of
sections when `W` has codimension one, and the classes when it has codimension two. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionSteps

open Finset Module
open scoped Classical

variable {n : ℕ}

def IsSign (x : ℝ) : Prop := x = 1 ∨ x = -1

/-- Sizes of sections of cubes by affine `k`-planes `o + V`, in every ambient dimension. -/
def sizes (k : ℕ) : Set ℕ :=
  {a | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (o : Fin n → ℝ),
    finrank ℝ V = k ∧ a = {x : Fin n → ℝ | x - o ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

/-- The sign vectors of `U`. -/
def signs (U : Submodule ℝ (Fin n → ℝ)) : Set U := {u | ∀ i, IsSign (u.1 i)}

/-- The quotient `U / W` for a subspace `W` of `U`. -/
abbrev Quo (U W : Submodule ℝ (Fin n → ℝ)) : Type := U ⧸ W.submoduleOf U

/-- The projection of `U` to `U / W`. -/
abbrev toQuo (U W : Submodule ℝ (Fin n → ℝ)) : U →ₗ[ℝ] Quo U W := (W.submoduleOf U).mkQ

/-- The coordinates `i` and `j` are tied: on `W` they agree up to the sign `e`. In the paper the
signs of coordinates are changed so that `e = 1`. -/
def Tied (W : Submodule ℝ (Fin n → ℝ)) (i j : Fin n) (e : ℝ) : Prop :=
  IsSign e ∧ ∀ w ∈ W, w i = e * w j

/-- `l` is the difference of the tied coordinates `i` and `j`, as a linear form on `U / W`. -/
def Difference (U W : Submodule ℝ (Fin n → ℝ)) (i j : Fin n) (e : ℝ) (l : Dual ℝ (Quo U W)) : Prop :=
  Tied W i j e ∧ ∀ u : U, l (toQuo U W u) = u.1 i - e * u.1 j

/-- The set `Λ` of all differences of tied coordinates. -/
def differences (U W : Submodule ℝ (Fin n → ℝ)) : Set (Dual ℝ (Quo U W)) :=
  {l | ∃ i j e, Difference U W i j e l}

/-- The set `Δ` of the images of the sign vectors of `U` in `U / W`. -/
def images (U W : Submodule ℝ (Fin n → ℝ)) : Set (Quo U W) := toQuo U W '' signs U

/-- The number `N(d)` of sign vectors of `U` with image `d`. -/
def number (U W : Submodule ℝ (Fin n → ℝ)) (d : Quo U W) : ℕ :=
  {u ∈ signs U | toQuo U W u = d}.ncard

/-- The set of all coordinates tied to `i` is forced at `d`: the difference of some two of them
does not vanish at `d`. -/
def Forced (U W : Submodule ℝ (Fin n → ℝ)) (d : Quo U W) (i : Fin n) : Prop :=
  ∃ j k e f g l, Tied W j i f ∧ Tied W k i g ∧ Difference U W j k e l ∧ l d ≠ 0

/-- A coordinate as a linear form on `W`. -/
def coordinate (W : Submodule ℝ (Fin n → ℝ)) (i : Fin n) : Dual ℝ W :=
  (LinearMap.proj i).domRestrict W

/-- The free case. The set `T` has one coordinate from each set of tied coordinates, and these
coordinates form a basis of the linear forms on `W`. -/
structure Free (W : Submodule ℝ (Fin n → ℝ)) (T : Finset (Fin n)) : Prop where
  represents : ∀ i, ∃ j ∈ T, ∃ e, Tied W i j e
  card : #T = finrank ℝ W
  independent : LinearIndependent ℝ fun j : T => coordinate W j

/-- The balanced case. The set `T` has one coordinate from each set of tied coordinates and one
element more than the dimension. Up to signs four of them have sum zero, and the others are
independent once one of these four is left out. -/
structure Balanced (W : Submodule ℝ (Fin n → ℝ)) (T : Finset (Fin n)) (z : Fin 4 → Fin n) : Prop where
  represents : ∀ i, ∃ j ∈ T, ∃ e, Tied W i j e
  card : #T = finrank ℝ W + 1
  mem : ∀ r, z r ∈ T
  distinct : Function.Injective z
  relation : ∃ e : Fin 4 → ℝ, (∀ r, IsSign (e r)) ∧ ∀ w ∈ W, ∑ r, e r * w (z r) = 0
  independent : ∀ r, LinearIndependent ℝ fun j : T.erase (z r) => coordinate W j

/-- `W` consists of all vectors of `U` at which the differences of tied coordinates vanish. -/
def CutOut (U W : Submodule ℝ (Fin n → ℝ)) : Prop :=
  W ≤ U ∧ ∀ u ∈ U, (∀ i j e, Tied W i j e → u i = e * u j) → u ∈ W

/-- The class of `d`, given by the differences that do not vanish there. -/
def classOf (U W : Submodule ℝ (Fin n → ℝ)) (d : Quo U W) : Set (Dual ℝ (Quo U W)) :=
  {l ∈ differences U W | l d ≠ 0}

/-- A basis `x, y` of the linear forms on `U / W` and three points that describe `Δ` and `Λ`. -/
structure Directions (U W : Submodule ℝ (Fin n → ℝ)) (x y : Dual ℝ (Quo U W))
    (d₁ d₂ d₃ : Quo U W) : Prop where
  independent : LinearIndependent ℝ ![x, y]
  span : Submodule.span ℝ {x, y} = ⊤
  images_eq : images U W = {0, d₁, -d₁, d₂, -d₂, d₃, -d₃}
  first : x d₁ = 2 ∧ y d₁ = 0
  second : x d₂ = 0 ∧ y d₂ = 2
  third : x d₃ = 2 ∧ y d₃ = 2
  differences_sub : differences U W ⊆ {0, x, -x, y, -y, x - y, -(x - y)}

/-- The number of independent sets of a graph, the empty set included. -/
def independentSets {V : Type} (G : SimpleGraph V) : ℕ :=
  {S : Finset V | G.IsIndepSet (S : Set V)}.ncard

/-- All numbers of independent sets of graphs on `k` vertices. -/
def graphs (k : ℕ) : Set ℕ := {a | ∃ G : SimpleGraph (Fin k), a = independentSets G}

/-- The star with centre `0` and leaves `1, …, F - 1`, and `k - F` isolated vertices. -/
def star (k F : ℕ) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel fun i j => i.val = 0 ∧ j.val < F

/-- An edge `{0, 1}`, a vertex `2` and `k - 3` further vertices. The first `k - 3 - e` of these are
adjacent to `2`, and `2` is adjacent to both of `0` and `1` or to neither. -/
def edgeGraph (k e : ℕ) (both : Bool) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel fun i j => i.val = 0 ∧ j.val = 1 ∨
    i.val = 2 ∧ (3 ≤ j.val ∧ j.val < k - e ∨ j.val < 2 ∧ both = true)

/-- The list `2^(k-1) + 2^(k-F)` with `1 ≤ F ≤ k`. -/
def freeList (k : ℕ) : Finset ℕ := (Icc 1 k).image fun F => 2^(k-1) + 2^(k-F)

/-- The list `3 * 2^(k-3) + R * 2^(k-3-F)` with `0 ≤ F ≤ k - 3` and `R ∈ {1, 2, 3, 4, 6}`. -/
def balancedList (k : ℕ) : Finset ℕ :=
  (Icc 0 (k-3) ×ˢ {1, 2, 3, 4, 6}).image fun p => 3 * 2^(k-3) + p.2 * 2^(k-3-p.1)

end FiniteMath.Verification.CubeSectionSteps
end
