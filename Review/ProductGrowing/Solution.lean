module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BinaryProductProof.GrowPivots

@[expose] public section

/-! # Growing the set of observed rows

The completion of a set of points in the projective sign cube, the recurrence that adds one
point at a time, the recurrence that adds one column at a time, and the count of basic
zero-one matrices as a sum over orbits of completions. Everything holds at every rank `r`. -/

noncomputable section
namespace FiniteMath.Verification.ProductGrowing

open Finset
open scoped Classical Nat

abbrev Space (r : ℕ) := Fin r → ℝ

def IsSign (x : ℝ) : Prop := x = 1 ∨ x = -1

variable {r : ℕ}

/-- `U`: the projective cube, as the sign vectors with last coordinate one. -/
def cube (r : ℕ) : Finset (Space r) :=
  Fintype.piFinset fun i => if i.val+1 = r then {1} else {1, -1}

abbrev span (P : Finset (Space r)) : Submodule ℝ (Space r) := Submodule.span ℝ (P : Set (Space r))

/-- `Q(P)`: the linear forms on a subspace `V` with sign values throughout `P`. A form and its
negative both belong to the set. The paper takes `V = span P`. -/
def Q (V : Submodule ℝ (Space r)) (P : Finset (Space r)) : Set (V →ₗ[ℝ] ℝ) :=
  {f | ∀ x : V, (x : Space r) ∈ P → IsSign (f x)}

/-- `D(P)`: the points of the cube in the span of `P` where all of `Q(P)` has sign values. -/
def completion (P : Finset (Space r)) : Finset (Space r) :=
  (cube r).filter fun x => ∃ h : x ∈ span P, ∀ f ∈ Q (span P) P, IsSign (f ⟨x, h⟩)

/-- `P ⊆ D(P)` and `Q(D(P)) = Q(P)`, so closing twice has no effect. -/
theorem completion_properties {P : Finset (Space r)} (hP : P ⊆ cube r) :
    P ⊆ completion P ∧ span (completion P) = span P ∧
      Q (span P) (completion P) = Q (span P) P ∧ completion (completion P) = completion P := by
  exact SignProjection.Grow.completion_properties hP

#print axioms completion_properties

/-- One more row. `P` may be replaced by its completion. Inside the span only the forms that
accept `x` remain. Outside the span `x` is the only new point. -/
theorem one_more_row {P : Finset (Space r)} (hP : P ⊆ cube r) {x : Space r} (hx : x ∈ cube r) :
    completion (insert x P) = completion (insert x (completion P)) ∧
    (∀ h : x ∈ span P, completion (insert x P) = (cube r).filter fun y =>
      ∃ h' : y ∈ span P, ∀ f ∈ Q (span P) P, IsSign (f ⟨x, h⟩) → IsSign (f ⟨y, h'⟩)) ∧
    (x ∉ span P → completion (insert x P) = insert x (completion P)) := by
  exact SignProjection.Grow.one_more_row hP hx

#print axioms one_more_row

/-! ## Orbits -/

/-- A signed coordinate permutation. -/
def move (σ : Equiv.Perm (Fin r)) (ε : Fin r → ℝ) (x : Space r) : Space r := fun i => ε i * x (σ i)

/-- A signed coordinate permutation takes the pairs `{x, -x}` with `x ∈ D` to those with `x ∈ E`. -/
def SameOrbit (D E : Finset (Space r)) : Prop :=
  ∃ σ ε, (∀ i, IsSign (ε i)) ∧
    ∀ y, (y ∈ E ∨ -y ∈ E) ↔ ∃ x ∈ D, y = move σ ε x ∨ y = -move σ ε x

/-- One completion from each orbit. -/
def Representatives (R : Finset (Finset (Space r))) : Prop :=
  (∀ D ∈ R, D ⊆ cube r ∧ completion D = D) ∧
    ∀ D ⊆ cube r, completion D = D → ∃! E, E ∈ R ∧ SameOrbit D E

theorem representatives_exist (r : ℕ) : ∃ R : Finset (Finset (Space r)), Representatives R := by
  exact SignProjection.Grow.representatives_exist r

#print axioms representatives_exist

/-- `L_a(D)`: the sets of `a` points whose completion is in the orbit of `D`. -/
def L (a : ℕ) (D : Finset (Space r)) : ℕ :=
  #{P ∈ (cube r).powersetCard a | SameOrbit (completion P) D}

/-- `m(E,D)`: the points outside `E` that extend it into the orbit of `D`. -/
def m (E D : Finset (Space r)) : ℕ := #{x ∈ cube r \ E | SameOrbit (completion (insert x E)) D}

variable {R : Finset (Finset (Space r))}

/-- The start: `2^(r-1)` choices of one point. -/
theorem singletons (hr : 1 ≤ r) (hR : Representatives R) {D : Finset (Space r)} (hD : D ∈ R) :
    L 1 D = if #D = 1 then 2^(r-1) else 0 := by
  exact SignProjection.Grow.singletons hr hR hD

#print axioms singletons

/-- The recurrence for `L_a(D)`. It also holds for `a = 1`, with the empty set in `R`. -/
theorem growth (hR : Representatives R) {D : Finset (Space r)} (hD : D ∈ R) {a : ℕ} (ha : 1 ≤ a) :
    (a * L a D : ℤ) = (#D - a + 1) * L (a-1) D + ∑ E ∈ R with #E < #D, m E D * L (a-1) E := by
  exact SignProjection.Grow.growth hR hD ha

#print axioms growth

/-! ## Ordering the columns -/

/-- The first nonzero coefficient is positive. This selects one form from `f` and `-f`. -/
def Normal (f : Space r) : Prop := ∃ i, 0 < f i ∧ ∀ j < i, f j = 0

/-- `Q(P)` for a spanning set `P`, up to reversal. -/
def tests (P : Finset (Space r)) : Set (Space r) := {f | Normal f ∧ ∀ x ∈ P, IsSign (f ⬝ᵥ x)}

def Spans (P : Finset (Space r)) : Prop := span P = ⊤

/-- The coordinate forms with index in `K`. -/
def axes (K : Finset (Fin r)) : Finset (Space r) := K.image fun i => Pi.single i 1

/-- The entries of a list that increase the rank, reading from the left. -/
def pivots {b : ℕ} (C : Fin b → Space r) : Finset (Space r) :=
  (univ.filter fun y => C y ∉ Submodule.span ℝ (C '' {z | z < y})).image C

/-- `A(K,t)`: the lists of distinct tests with pivots `K` and `t` dependent steps. -/
def A (T : Set (Space r)) (K : Finset (Fin r)) (t : ℕ) : ℕ :=
  {C : Fin (#K+t) → Space r | Function.Injective C ∧ (∀ y, C y ∈ T) ∧ pivots C = axes K}.ncard

/-- `e(K)`: the tests supported on `K`, other than its axes. -/
def e (T : Set (Space r)) (K : Finset (Fin r)) : ℕ :=
  {f | f ∈ T ∧ (∀ i ∉ K, f i = 0) ∧ f ∉ axes K}.ncard

/-- The recurrence for `A(K,t)`, with its start and its range. -/
theorem ordering {P : Finset (Space r)} (hP : P ⊆ cube r) (sp : Spans P) :
    A (tests P) ∅ 0 = 1 ∧ (∀ K t, e (tests P) K < t → A (tests P) K t = 0) ∧
    (∀ K, K.Nonempty → A (tests P) K 0 = ∑ j ∈ K, A (tests P) (K.erase j) 0) ∧
    ∀ K t, 1 ≤ t → (A (tests P) K t : ℤ) =
      ∑ j ∈ K, (A (tests P) (K.erase j) t : ℤ) + (e (tests P) K - t + 1) * A (tests P) K (t-1) := by
  exact SignProjection.Grow.ordering hP sp

#print axioms ordering

/-! ## The count of basic matrices -/

/-- A zero-one matrix with distinct nonzero rows and distinct nonzero columns. -/
def Basic {i j : ℕ} (M : Matrix (Fin i) (Fin j) ℝ) : Prop :=
  (∀ x y, M x y = 0 ∨ M x y = 1) ∧ Function.Injective M.row ∧ Function.Injective M.col ∧
    (∀ x, M.row x ≠ 0) ∧ ∀ y, M.col y ≠ 0

/-- The number of zero-one vectors in the column span, zero included. -/
def capacity {i j : ℕ} (M : Matrix (Fin i) (Fin j) ℝ) : ℕ :=
  {v : Fin i → ℝ | (∀ x, v x = 0 ∨ v x = 1) ∧ v ∈ Submodule.span ℝ (Set.range M.col)}.ncard

/-- `J_d(a,b,q)` for `a, b ≥ 1`: the basic matrices with `a - 1` rows, `b - 1` columns,
rank `d` and capacity `q`. -/
def J (d a b q : ℕ) : ℕ :=
  {M : Matrix (Fin (a-1)) (Fin (b-1)) ℝ | Basic M ∧ M.rank = d ∧ capacity M = q}.ncard

/-- The formula `pivots`, with `b = r+t`, `d = r-1` and `G = 2^(r-1) r!`. For `b < r` the
count vanishes. -/
theorem pivot_formula (hr : 1 ≤ r) (hR : Representatives R) {a : ℕ} (ha : 1 ≤ a) (q : ℕ) :
    (∀ t, (J (r-1) a (r+t) q : ℚ) = (a ! : ℚ) / (2^(r-1) * r !) *
      ∑ D ∈ R with Spans D ∧ (tests D).ncard = q, (L a D * A (tests D) univ t : ℚ)) ∧
    ∀ b, 1 ≤ b → b < r → J (r-1) a b q = 0 := by
  exact SignProjection.Grow.pivot_formula hr hR ha q

#print axioms pivot_formula

end FiniteMath.Verification.ProductGrowing
