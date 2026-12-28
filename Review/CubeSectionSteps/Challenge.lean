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

/-! ## Sections and sign vectors -/

/-- A section with `a` points and dimension `k` gives a space of dimension `k + 1` with `2a` sign
vectors. -/
theorem section_signs {k a : ℕ} (h : a ∈ sizes k) :
    ∃ (n : ℕ) (U : Submodule ℝ (Fin n → ℝ)), finrank ℝ U = k + 1 ∧ (signs U).ncard = 2 * a := by
  sorry

/-- Above five eighths there are only the free and the balanced case, with `p₀ = 1` and
`p₀ = 3/4`. -/
theorem core (W : Submodule ℝ (Fin n → ℝ)) (h : 5 * 2^finrank ℝ W < 8 * (signs W).ncard) :
    ((signs W).ncard = 2^finrank ℝ W ∧ ∃ T, Free W T) ∨
    (4 * (signs W).ncard = 3 * 2^finrank ℝ W ∧ ∃ T z, Balanced W T z) := by
  sorry

/-- The equation for `2a`, and the symmetry of `N`. -/
theorem fibres {U W : Submodule ℝ (Fin n → ℝ)} (h : W ≤ U) :
    (signs U).ncard = (signs W).ncard + ∑ᶠ d ∈ images U W \ {0}, number U W d ∧
    ∀ d, number U W (-d) = number U W d := by
  sorry

/-! ## The number of sign vectors with a given image -/

/-- In the free case `N(d) = 2^(m-F)`, where `F` of the `m` sets of tied coordinates are forced. -/
theorem fibre_size_free {U W : Submodule ℝ (Fin n → ℝ)} (h : W ≤ U) {T : Finset (Fin n)}
    (hT : Free W T) {d : Quo U W} (hd : d ∈ images U W) :
    #{i ∈ T | Forced U W d i} ≤ finrank ℝ W ∧
    number U W d = 2^(finrank ℝ W - #{i ∈ T | Forced U W d i}) := by
  sorry

/-- In the balanced case `N(d) = R * 2^(m-3-F)` with `R ∈ {1, 2, 3, 4, 6}`, where `F` of the
`m - 3` sets other than those of the four coordinates `z` are forced. -/
theorem fibre_size_balanced {U W : Submodule ℝ (Fin n → ℝ)} (h : W ≤ U) {T : Finset (Fin n)}
    {z : Fin 4 → Fin n} (hT : Balanced W T z) {d : Quo U W} (hd : d ∈ images U W) :
    3 ≤ finrank ℝ W ∧ #(T \ univ.image z) = finrank ℝ W - 3 ∧
    #{i ∈ T \ univ.image z | Forced U W d i} ≤ finrank ℝ W - 3 ∧
    ∃ R ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
      number U W d = R * 2^(finrank ℝ W - 3 - #{i ∈ T \ univ.image z | Forced U W d i}) := by
  sorry

/-! ## Codimension one: the lists of sizes above one quarter -/

/-- Up to sign there is at most one nonzero image. -/
theorem one_direction {U W : Submodule ℝ (Fin n → ℝ)} (h : CutOut U W)
    (hd : finrank ℝ U = finrank ℝ W + 1) : ∃ d, images U W ⊆ {0, d, -d} := by
  sorry

/-- The size is `p₀ * 2^(k-1)` or belongs to one of the two lists. -/
theorem linear_list {k a : ℕ} {U W : Submodule ℝ (Fin n → ℝ)} (h : CutOut U W)
    (hU : finrank ℝ U = k + 1) (hW : finrank ℝ W = k) (ha : (signs U).ncard = 2 * a)
    (dense : 5 * 2^k < 8 * (signs W).ncard) :
    ((∃ T, Free W T) ∧ 1 ≤ k ∧ (a = 2^(k-1) ∨ a ∈ freeList k)) ∨
    ((∃ T z, Balanced W T z) ∧ 3 ≤ k ∧ (a = 3 * 2^(k-3) ∨ a ∈ balancedList k)) := by
  sorry

/-- For `α > 5/16` all but boundedly many sizes belong to the lists, and the second list needs
`α ≤ 3/8`. -/
theorem linear_sizes {α : ℝ} (h : 5/16 < α) : ∃ C, ∀ k ≥ 3, ∃ E : Finset ℕ, #E ≤ C ∧
    ∀ a ∈ sizes k, α * 2^k ≤ a → a ∈ E ∨ a ∈ freeList k ∨ (α ≤ 3/8 ∧ a ∈ balancedList k) := by
  sorry

/-- The first list consists of the counts of stars with isolated vertices. -/
theorem star_count {k F : ℕ} (h₁ : 1 ≤ F) (h₂ : F ≤ k) :
    independentSets (star k F) = 2^(k-1) + 2^(k-F) := by
  sorry

/-- The second list consists of the numbers `3 * 2^(k-3) + 2^e` and `3 * 2^(k-3) + 3 * 2^e` with
`e ≤ k - 3` and at most three others. -/
theorem balanced_forms {k : ℕ} (hk : 3 ≤ k) :
    (∀ a ∈ balancedList k, ∃ e, a = 3 * 2^(k-3) + 2^e ∨ a = 3 * 2^(k-3) + 3 * 2^e) ∧
    (∀ e ≤ k - 3, 3 * 2^(k-3) + 2^e ∈ balancedList k ∧ 3 * 2^(k-3) + 3 * 2^e ∈ balancedList k) ∧
    #{a ∈ balancedList k | ¬∃ e ≤ k - 3, a = 3 * 2^(k-3) + 2^e ∨ a = 3 * 2^(k-3) + 3 * 2^e} ≤ 3 := by
  sorry

/-- Those with `e ≤ k - 3` are counts of graphs with one edge next to a star. -/
theorem edge_count {k e : ℕ} (hk : 3 ≤ k) (he : e ≤ k - 3) :
    independentSets (edgeGraph k e false) = 3 * 2^(k-3) + 3 * 2^e ∧
    independentSets (edgeGraph k e true) = 3 * 2^(k-3) + 2^e := by
  sorry

/-- The first list has `k` elements, the second has `2k - 1`, and at most three are common. All are
at least `α * 2^k` in the respective ranges of `α`. -/
theorem list_counts {k : ℕ} (hk : 3 ≤ k) :
    #(freeList k) = k ∧ #(balancedList k) = 2 * k - 1 ∧ #(freeList k ∩ balancedList k) ≤ 3 ∧
    (∀ α : ℝ, α ≤ 1/2 → ∀ a ∈ freeList k, α * 2^k ≤ a) ∧
    (∀ α : ℝ, α ≤ 3/8 → ∀ a ∈ balancedList k, α * 2^k ≤ a) ∧
    (freeList k : Set ℕ) ⊆ graphs k ∧ ((balancedList k : Set ℕ) \ graphs k).ncard ≤ 3 := by
  sorry

/-! ## Codimension two: three directions -/

/-- For `α > 1/8` all but `O(k²)` sizes have a space `W` of codimension two with `p₀ ≥ 4α`, three
nonzero classes, and `Δ` and `Λ` as described by `Directions`. This holds for every space `U` that
has twice as many sign vectors. For `α > 1/4` the exceptions contain all sizes. -/
theorem three {α : ℝ} (lo : 1/8 < α) : ∃ C, ∀ k ≥ 1, ∃ E : Finset ℕ,
    #E ≤ C * k^2 ∧ ∀ a ∈ sizes k, α * 2^k ≤ a → a ∉ E →
    ∀ (n : ℕ) (U : Submodule ℝ (Fin n → ℝ)), finrank ℝ U = k + 1 → (signs U).ncard = 2 * a →
    ∃ W, CutOut U W ∧ finrank ℝ W + 1 = k ∧ 4 * α * 2^(k-1) ≤ (signs W).ncard ∧
      {c ∈ classOf U W '' images U W | c.Nonempty}.ncard = 3 ∧
      ∃ x y d₁ d₂ d₃, Directions U W x y d₁ d₂ d₃ := by
  sorry

/-- A set that is forced at one of the three points is forced at another. So each of the three
numbers of forced sets is at most the sum of the other two. -/
theorem triangle {U W : Submodule ℝ (Fin n → ℝ)} {x y : Dual ℝ (Quo U W)} {d₁ d₂ d₃ : Quo U W}
    (h : Directions U W x y d₁ d₂ d₃) (T : Finset (Fin n)) :
    #{i ∈ T | Forced U W d₁ i} ≤ #{i ∈ T | Forced U W d₂ i} + #{i ∈ T | Forced U W d₃ i} ∧
    #{i ∈ T | Forced U W d₂ i} ≤ #{i ∈ T | Forced U W d₁ i} + #{i ∈ T | Forced U W d₃ i} ∧
    #{i ∈ T | Forced U W d₃ i} ≤ #{i ∈ T | Forced U W d₁ i} + #{i ∈ T | Forced U W d₂ i} := by
  sorry

/-- The sizes with three directions and `p₀ > 5/8`, in the free and in the balanced case. -/
theorem cubic_list {k a : ℕ} {U W : Submodule ℝ (Fin n → ℝ)} (h : CutOut U W)
    (hW : finrank ℝ W + 1 = k) (ha : (signs U).ncard = 2 * a)
    (dense : 5 * 2^(k-1) < 8 * (signs W).ncard)
    {x y : Dual ℝ (Quo U W)} {d₁ d₂ d₃ : Quo U W} (hd : Directions U W x y d₁ d₂ d₃) :
    (∃ T, Free W T ∧ 2 ≤ k ∧ a = 2^(k-2) + 2^(k-1-#{i ∈ T | Forced U W d₁ i}) +
      2^(k-1-#{i ∈ T | Forced U W d₂ i}) + 2^(k-1-#{i ∈ T | Forced U W d₃ i})) ∨
    (∃ T z, Balanced W T z ∧ 4 ≤ k ∧ ∃ R₁ ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
      ∃ R₂ ∈ ({1, 2, 3, 4, 6} : Finset ℕ), ∃ R₃ ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
      a = 3 * 2^(k-4) + R₁ * 2^(k-4-#{i ∈ T \ univ.image z | Forced U W d₁ i}) +
        R₂ * 2^(k-4-#{i ∈ T \ univ.image z | Forced U W d₂ i}) +
        R₃ * 2^(k-4-#{i ∈ T \ univ.image z | Forced U W d₃ i})) := by
  sorry

end FiniteMath.Verification.CubeSectionSteps
end
