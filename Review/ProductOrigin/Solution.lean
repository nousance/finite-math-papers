module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Review.BinaryProductProof.OriginCount

@[expose] public section

/-! # The two choices of origin

Pairs of spanning sets with scalar products zero and one, at equality in the bound of
level `k`, up to linear equivalence. There are two classes at each positive level, four at
level one in dimension four, and one at level zero. -/

noncomputable section
namespace FiniteMath.Verification.ProductOrigin

open Set

abbrev Space (d : ℕ) := Fin d → ℝ

variable {d k : ℕ}

/-- Two spanning sets with scalar products zero and one. -/
def Pair (A B : Set (Space d)) : Prop :=
  Submodule.span ℝ A = ⊤ ∧ Submodule.span ℝ B = ⊤ ∧ ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1

/-- The size test for two numbers, doubled. Level zero needs no test. -/
def Eligible (d k v w : ℕ) : Prop :=
  k ≤ d ∧ (k = 0 ∨ (2^k*(d-k+2) < 2*v ∧ 2^k*(d-k+2) < 2*w))

/-- The pairs that attain the bound of level `k`. -/
def Extremal (d k : ℕ) (A B : Set (Space d)) : Prop :=
  Pair A B ∧ Eligible d k A.ncard B.ncard ∧ A.ncard * B.ncard = (2^(d-k)+k)*2^k*(d-k+1)

/-- An invertible map on one side and its inverse transpose on the other. The two sides
may be exchanged. -/
def Equivalent (A B A' B' : Set (Space d)) : Prop :=
  ∃ T S : Space d ≃ₗ[ℝ] Space d, (∀ x y, T x ⬝ᵥ S y = x ⬝ᵥ y) ∧
    ((T '' A = A' ∧ S '' B = B') ∨ (T '' A = B' ∧ S '' B = A'))

/-- The equivalence classes of the extremal pairs. -/
def classes (d k : ℕ) : Set (Set (Set (Space d) × Set (Space d))) :=
  {C | ∃ A B, Extremal d k A B ∧ C = {P | Equivalent A B P.1 P.2}}

/-- A word is the origin: the zero-one words in the first `m` coordinates, and the unit
vectors of the other coordinates. -/
def wordPoints {d : ℕ} (m : ℕ) : Set (Space d) :=
  {x | (∀ i, i.val < m → x i = 0 ∨ x i = 1) ∧ ∀ i, m ≤ i.val → x i = 0} ∪
    {x | ∃ i : Fin d, m ≤ i.val ∧ x = Pi.single i 1}

/-- The zero-one words with at most one entry one in the first `m` coordinates. -/
def wordTests {d : ℕ} (m : ℕ) : Set (Space d) :=
  {y | (∀ i, y i = 0 ∨ y i = 1) ∧
    ∀ i j, i.val < m → j.val < m → y i = 1 → y j = 1 → i = j}

/-- An isolated unit is the origin: zero, the sign words in the first `s` coordinates that
begin with one, and the unit vectors of the other coordinates. -/
def unitPoints {d : ℕ} (s : ℕ) : Set (Space d) :=
  {0} ∪ {x | (∀ i, i.val = 0 → x i = 1) ∧ (∀ i, i.val < s → x i = 1 ∨ x i = -1) ∧
      ∀ i, s ≤ i.val → x i = 0} ∪
    {x | ∃ i : Fin d, s ≤ i.val ∧ x = Pi.single i 1}

/-- In the first `s` coordinates `(e₁ - α eᵢ)/2` with `α = ±1`, then any zero-one word. -/
def unitTests {d : ℕ} (s : ℕ) : Set (Space d) :=
  {y | (∃ (i : Fin d) (α : ℝ), i.val < s ∧ (α = 1 ∨ α = -1) ∧
      ∀ l, l.val < s → y l = ((if l.val = 0 then 1 else 0) - if l = i then α else 0) / 2) ∧
    ∀ l, s ≤ l.val → y l = 0 ∨ y l = 1}

/-- The bound at every level. At level zero it holds for all pairs. -/
theorem bound {A B : Set (Space d)} (h : Pair A B) (test : Eligible d k A.ncard B.ncard) :
    A.ncard * B.ncard ≤ (2^(d-k)+k)*2^k*(d-k+1) := by
  have h' : SignProjection.Origin.Pair A B := h
  exact h'.bound test

#print axioms bound

/-- At a positive level every extremal pair has one of two forms. In dimension four at level
one there are two more forms, with the parameters of level two. -/
theorem list (pos : 1 ≤ k) {A B : Set (Space d)} (h : Extremal d k A B) :
    Equivalent A B (wordPoints (d-k)) (wordTests (d-k)) ∨
    Equivalent A B (unitPoints (d-k+1)) (unitTests (d-k+1)) ∨
    (d = 4 ∧ k = 1 ∧ (Equivalent A B (wordPoints 2) (wordTests 2) ∨
      Equivalent A B (unitPoints 3) (unitTests 3))) := by
  have e : SignProjection.Origin.Extremal d k A B := h
  have pos' : 1 ≤ d := pos.trans e.2.1.1
  rcases e.list pos' with h | ⟨-, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

#print axioms list

/-- At level zero there is only the cube with the unit vectors and the origin. -/
theorem list_zero {A B : Set (Space d)} (h : Extremal d 0 A B) :
    Equivalent A B (wordPoints d) (wordTests d) := by
  have e : SignProjection.Origin.Extremal d 0 A B := h
  exact e.list_zero

#print axioms list_zero

/-- The listed pairs attain the bound. -/
theorem attain :
    Extremal d 0 (wordPoints d) (wordTests d) ∧
    (1 ≤ k → k ≤ d → (d-k+2)*2^k ≤ 2^(d-k+1) →
      Extremal d k (wordPoints (d-k)) (wordTests (d-k)) ∧
      Extremal d k (unitPoints (d-k+1)) (unitTests (d-k+1))) ∧
    Extremal 4 1 (wordPoints 2) (wordTests 2) ∧ Extremal 4 1 (unitPoints 3) (unitTests 3) := by
  exact ⟨SignProjection.Origin.zero_extremal d, fun pos le test =>
    ⟨SignProjection.Origin.word_extremal pos le test, SignProjection.Origin.unit_extremal pos le test⟩,
    SignProjection.Origin.exceptional_word, SignProjection.Origin.exceptional_unit⟩

#print axioms attain

/-- The bound is attained at a positive level only under this condition. -/
theorem attained (pos : 1 ≤ k) (le : k ≤ d) :
    (∃ A B : Set (Space d), Extremal d k A B) ↔ (d-k+2)*2^k ≤ 2^(d-k+1) := by
  exact SignProjection.Origin.attained pos le

#print axioms attained

/-- The number of classes. -/
theorem count (le : k ≤ d) (test : k = 0 ∨ (d-k+2)*2^k ≤ 2^(d-k+1)) :
    (classes d k).ncard = if k = 0 then 1 else if d = 4 ∧ k = 1 then 4 else 2 := by
  exact SignProjection.Origin.count le test

#print axioms count

end FiniteMath.Verification.ProductOrigin
