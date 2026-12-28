module

public import FiniteMath.LostPrinciple.Free

@[expose] public section

/-!
# How much must a report show to determine a law with few atoms?

A law on a compact metric space K is a probability measure. A report of size n shows
of a law exactly the integrals of the functions in `A n`, where `A 0 ⊆ A 1 ⊆ …` are
finite-dimensional spaces of continuous real functions on K that multiply like
polynomials of degree at most n.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Review.LostPrinciple

variable {K : Type*} [TopologicalSpace K]

/-- The spaces `A n` grow with n, contain the constants, have finite dimension,
and a product of members of `A i` and `A j` lies in `A (i+j)`. -/
structure IsReport (A : ℕ → Submodule ℝ C(K, ℝ)) : Prop where
  finite (n : ℕ) : FiniteDimensional ℝ (A n)
  mono : Monotone A
  one : 1 ∈ A 0
  mul (i j : ℕ) (f g : C(K, ℝ)) : f ∈ A i → g ∈ A j → f * g ∈ A (i + j)

/-- The members of `A d` separate the points of K. -/
def separates (A : ℕ → Submodule ℝ C(K, ℝ)) (d : ℕ) : Prop :=
  ∀ x y : K, x ≠ y → ∃ f ∈ A d, f x ≠ f y

/-- On the points of C, every member of every `A n` is a polynomial of degree at most
n/β in one and the same member f of `A β`. -/
def inLine (A : ℕ → Submodule ℝ C(K, ℝ)) (β : ℕ) (C : Set K) : Prop :=
  ∃ f ∈ A β, ∀ n : ℕ, ∀ g ∈ A n, ∃ q : Polynomial ℝ,
    q.natDegree ≤ n / β ∧ ∀ x ∈ C, g x = q.eval (f x)

variable [MeasurableSpace K]

/-- The two laws give the same report of size n. -/
def agree (A : ℕ → Submodule ℝ C(K, ℝ)) (n : ℕ) (μ ν : Measure K) : Prop :=
  ∀ f ∈ A n, ∫ x, f x ∂μ = ∫ x, f x ∂ν

/-- The law is carried by at most h points. -/
def atMost (h : ℕ) (μ : Measure K) : Prop :=
  ∃ s : Finset K, s.card ≤ h ∧ ∀ᵐ x ∂μ, x ∈ s

/-- Reports of size n tell any two laws with at most h atoms apart. -/
def tellsBounded (A : ℕ → Submodule ℝ C(K, ℝ)) (h n : ℕ) : Prop :=
  ∀ μ ν : Measure K, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    atMost h μ → atMost h ν → agree A n μ ν → μ = ν

/-- Reports of size n tell every law with at most h atoms apart from every other law. -/
def tellsAny (A : ℕ → Submodule ℝ C(K, ℝ)) (h n : ℕ) : Prop :=
  ∀ μ ν : Measure K, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    atMost h μ → agree A n μ ν → μ = ν

/-- The space spanned by the monomials in `g 0, …, g (r-1)` of weight at most n,
where `g i` has weight `d i`. -/
def monomials {r : ℕ} (g : Fin r → C(K, ℝ)) (d : Fin r → ℕ) (n : ℕ) : Submodule ℝ C(K, ℝ) :=
  Submodule.span ℝ {f | ∃ a : Fin r → ℕ, ∑ i, a i * d i ≤ n ∧ f = ∏ i, g i ^ a i}

end FiniteMath.Review.LostPrinciple

namespace FiniteMath.Review.LostPrinciple

/-- The library has its own copy of the structure `IsReport`. -/
theorem toReport {K : Type*} [TopologicalSpace K] {A : ℕ → Submodule ℝ C(K, ℝ)} (hA : IsReport A) :
    _root_.LostPrinciple.Report A :=
  ⟨hA.finite, hA.mono, hA.one, hA.mul⟩

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

set_option linter.unusedVariables false in
/-- Let β ≥ 1 be the least d such that `A d` separates points.
Then sizes β(2h−1) and 2βh are enough. -/
theorem enough {A : ℕ → Submodule ℝ C(K, ℝ)} (hA : IsReport A) {β : ℕ} (hβ : 0 < β)
    (least : IsLeast {d | separates A d} β) (h : ℕ) (hh : 0 < h) (n : ℕ) :
    (β * (2*h-1) ≤ n → tellsBounded A h n) ∧ (2*β*h ≤ n → tellsAny A h n) := by
  have hA' := toReport hA
  exact ⟨_root_.LostPrinciple.bounded_enough hA' least.1, _root_.LostPrinciple.any_enough hA' least.1⟩

/-- The size β(2h−1) is the least possible one exactly when K contains 2h points in line. -/
theorem bounded_sharp_iff {A : ℕ → Submodule ℝ C(K, ℝ)} (hA : IsReport A) {β : ℕ} (hβ : 0 < β)
    (least : IsLeast {d | separates A d} β) (h : ℕ) (hh : 0 < h) :
    (∀ n, tellsBounded A h n ↔ β * (2*h-1) ≤ n) ↔
      ∃ C : Finset K, C.card = 2*h ∧ inLine A β C :=
  _root_.LostPrinciple.bounded_sharp (toReport hA) hβ least.1 hh

/-- If K contains 2h+1 points in line, the size 2βh is the least possible one. -/
theorem any_sharp {A : ℕ → Submodule ℝ C(K, ℝ)} (hA : IsReport A) {β : ℕ} (hβ : 0 < β)
    (least : IsLeast {d | separates A d} β) (h : ℕ) (hh : 0 < h)
    (line : ∃ C : Finset K, C.card = 2*h+1 ∧ inLine A β C) (n : ℕ) :
    tellsAny A h n ↔ 2*β*h ≤ n :=
  _root_.LostPrinciple.any_sharp (toReport hA) hβ least.1 hh line n

/-- Let the functions `g i` separate points together, and let D be the largest weight.
If the image of K under g contains a segment along which only coordinates of weight D
change, then D is the least degree that separates points, and the sizes are D(2h−1)
and 2Dh. Some weight equals D, because u and v differ. -/
theorem free_segment {r : ℕ} (g : Fin r → C(K, ℝ)) (d : Fin r → ℕ) (D : ℕ)
    (pos : ∀ i, 1 ≤ d i) (max : ∀ i, d i ≤ D)
    (inj : ∀ x y : K, (∀ i, g i x = g i y) → x = y)
    (u v : Fin r → ℝ) (huv : u ≠ v) (fixed : ∀ i, d i < D → u i = v i)
    (seg : ∀ t ∈ segment ℝ u v, ∃ x : K, ∀ i, g i x = t i)
    (h : ℕ) (hh : 0 < h) (n : ℕ) :
    IsLeast {k | separates (monomials g d) k} D ∧
    (tellsBounded (monomials g d) h n ↔ D * (2*h-1) ≤ n) ∧
    (tellsAny (monomials g d) h n ↔ 2*D*h ≤ n) :=
  ⟨_root_.LostPrinciple.least_separating g d D pos max inj u v huv fixed seg,
    _root_.LostPrinciple.free_segment g d D pos max inj u v huv fixed seg h hh n⟩

/-- This holds in particular if the image of K under g has an interior point. -/
theorem free_interior {r : ℕ} (g : Fin r → C(K, ℝ)) (d : Fin r → ℕ) (D : ℕ)
    (pos : ∀ i, 1 ≤ d i) (max : ∀ i, d i ≤ D) (attained : ∃ i, d i = D)
    (inj : ∀ x y : K, (∀ i, g i x = g i y) → x = y)
    (inner : (interior (Set.range fun (x : K) (i : Fin r) => g i x)).Nonempty)
    (h : ℕ) (hh : 0 < h) (n : ℕ) :
    IsLeast {k | separates (monomials g d) k} D ∧
    (tellsBounded (monomials g d) h n ↔ D * (2*h-1) ≤ n) ∧
    (tellsAny (monomials g d) h n ↔ 2*D*h ≤ n) :=
  _root_.LostPrinciple.free_interior g d D pos max attained inj inner h hh n

end FiniteMath.Review.LostPrinciple
