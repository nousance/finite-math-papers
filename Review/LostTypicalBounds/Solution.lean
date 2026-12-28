module

public import Review.LostTypicalProof.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Complex.Basic

@[expose] public section

/-!
# Bounds for the group size of a mixture of h random types

The slots are the elements of a finite type. Reports show the counts of the slots only up
to a group G of permutations of the slots. A type is a vector of slot probabilities up to
the renamings in G, and a mixture is a Borel probability law on the types. Here all labels
are lost: G consists of all permutations of the b = r+1 slots, with r ≥ 1.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Verification.LostTypicalBounds

variable {ι : Type*} [Fintype ι]

/-- The vectors of slot probabilities. -/
def Simplex (ι : Type*) [Fintype ι] : Type _ :=
  {p : ι → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

instance : TopologicalSpace (Simplex ι) :=
  inferInstanceAs (TopologicalSpace {p : ι → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})

instance : MeasurableSpace (Simplex ι) := borel _

/-- Two vectors agree after a renaming of the slots in G. -/
def renamed (G : Subgroup (Equiv.Perm ι)) : Setoid (Simplex ι) where
  r p q := ∃ σ ∈ G, ∀ i, p.1 (σ i) = q.1 i
  iseqv :=
    { refl := fun _ => ⟨1, G.one_mem, fun _ => rfl⟩
      symm := fun ⟨σ, hσ, h⟩ => ⟨σ⁻¹, G.inv_mem hσ, fun i => by rw [← h]; simp⟩
      trans := fun ⟨σ, hσ, h⟩ ⟨τ, hτ, k⟩ =>
        ⟨σ * τ, G.mul_mem hσ hτ, fun i => by rw [Equiv.Perm.mul_apply, h, k]⟩ }

/-- The types: vectors of slot probabilities up to the renamings in G,
with the quotient topology and its Borel sets. -/
def Types (G : Subgroup (Equiv.Perm ι)) : Type _ := Quotient (renamed G)

instance (G : Subgroup (Equiv.Perm ι)) : TopologicalSpace (Types G) :=
  inferInstanceAs (TopologicalSpace (Quotient (renamed G)))
instance (G : Subgroup (Equiv.Perm ι)) : MeasurableSpace (Types G) := borel _

/-- The type of a vector. -/
def typeOf (G : Subgroup (Equiv.Perm ι)) (p : Simplex ι) : Types G := Quotient.mk (renamed G) p

/-- How many of the trials x landed in slot i. -/
def count {n : ℕ} (x : Fin n → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => x j = i).card

/-- Two results of the trials give the same report when their counts agree
after a renaming of the slots in G. -/
def alike (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x y : Fin n → ι) : Prop :=
  ∃ σ ∈ G, ∀ i, count x (σ i) = count y i

omit [Fintype ι] in
theorem count_rename {n : ℕ} (σ : Equiv.Perm ι) (x : Fin n → ι) (i : ι) :
    count (fun j => σ (x j)) (σ i) = count x i := by
  simp [count]

omit [Fintype ι] in
theorem alike_rename (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x y : Fin n → ι) {σ : Equiv.Perm ι}
    (hσ : σ ∈ G) : alike G x (fun j => σ (y j)) ↔ alike G x y := by
  constructor
  · rintro ⟨τ, hc, hn⟩
    exact ⟨τ * σ, G.mul_mem hc hσ, fun i => by rw [Equiv.Perm.mul_apply, hn, count_rename]⟩
  · rintro ⟨τ, hc, hn⟩
    refine ⟨τ * σ⁻¹, G.mul_mem hc (G.inv_mem hσ), fun i => ?_⟩
    rw [Equiv.Perm.mul_apply, hn, ← count_rename σ]
    simp

/-- Renaming the slots permutes the results with the report of x. -/
theorem sum_alike (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x : Fin n → ι) {σ : Equiv.Perm ι}
    (hσ : σ ∈ G) (f : (Fin n → ι) → ℝ) :
    ∑ y : Fin n → ι with alike G x y, f (fun j => σ (y j)) =
      ∑ y : Fin n → ι with alike G x y, f y := by
  refine Finset.sum_nbij' (fun y j => σ (y j)) (fun y j => σ⁻¹ (y j)) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simpa [alike_rename G x y hσ] using hy
  · intro y hy
    have := alike_rename G x y (G.inv_mem hσ)
    simpa [← this] using hy
  · intro y _
    simp
  · intro y _
    simp
  · intro y _
    rfl

/-- Probability of the report of x for a group with the type of the vector p: the total
probability of all results of the trials with that report. It is the same for all vectors
of the type. -/
def chance (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x : Fin n → ι) : Types G → ℝ :=
  Quotient.lift (fun p : Simplex ι => ∑ y : Fin n → ι with alike G x y, ∏ j, p.1 (y j)) (by
    rintro p q ⟨σ, hσ, h⟩
    simp only [← h]
    exact (sum_alike G x hσ fun y => ∏ j, p.1 (y j)).symm)

/-- Probability of the report of x for a group from the mixture μ. -/
def report (G : Subgroup (Equiv.Perm ι)) (μ : Measure (Types G)) {n : ℕ} (x : Fin n → ι) : ℝ :=
  ∫ t, chance G x t ∂μ

/-- The law on the vectors of slot probabilities has a density: some slot can be left out so that
the law of the other coordinates is absolutely continuous with respect to volume. -/
def hasDensity (P : Measure (Simplex ι)) : Prop :=
  ∃ i₀ : ι, (P.map fun p (i : {i : ι // i ≠ i₀}) => p.1 i) ≪ volume

/-- The mixture that gives weight w i to the type of the vector p i. -/
def mixture (G : Subgroup (Equiv.Perm ι)) {h : ℕ} (p : Fin h → Simplex ι) (w : Fin h → ℝ) :
    Measure (Types G) :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (typeOf G (p i))

/-- Groups of size n tell the mixture μ apart from every other law on the types: a law with
the same probability of every report of size n is μ. -/
def identifies (G : Subgroup (Equiv.Perm ι)) (n : ℕ) (μ : Measure (Types G)) : Prop :=
  ∀ ν : Measure (Types G), IsProbabilityMeasure ν →
    (∀ x : Fin n → ι, report G ν x = report G μ x) → ν = μ

/-- The least group size that tells μ apart from every other law, infinite if there is none. -/
def size (G : Subgroup (Equiv.Perm ι)) (μ : Measure (Types G)) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : identifies G n μ), (n : ℕ∞)

/-- N(n): how many vectors (k₂, ..., k_b) of nonnegative integers have
2k₂ + 3k₃ + ... + b k_b ≤ n, where b = r+1. -/
def monomials (r n : ℕ) : ℕ := Nat.card {k : Fin r → ℕ // ∑ i : Fin r, ((i:ℕ)+2) * k i ≤ n}

/-- A polynomial in e₂, ..., e_b has weight at most n, where e_j has weight j. The variable with
index i is e_(i+2). -/
def weighs {r : ℕ} {𝕜 : Type*} [Field 𝕜] (n : ℕ) (Q : MvPolynomial (Fin r) 𝕜) : Prop :=
  ∀ m ∈ Q.support, ∑ i, m i * ((i:ℕ)+2) ≤ n

/-- No polynomial of weight at most n with coefficients in 𝕜 except zero vanishes together with
its first derivatives at all the points z j. -/
def rigid {r h : ℕ} {𝕜 : Type*} [Field 𝕜] (n : ℕ) (z : Fin h → Fin r → 𝕜) : Prop :=
  ∀ Q : MvPolynomial (Fin r) 𝕜, weighs n Q → (∀ j, MvPolynomial.eval (z j) Q = 0) →
    (∀ j i, MvPolynomial.eval (z j) (MvPolynomial.pderiv i Q) = 0) → Q = 0

/-- Part 2: almost surely the least size is at most max(4h, 2b), whatever the positive weights. -/
theorem at_most {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) (P : Measure (Simplex (Fin (r+1))))
    [IsProbabilityMeasure P] (hP : hasDensity P) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size ⊤ (mixture ⊤ p w) ≤ ((max (4*h) (2*(r+1)) : ℕ) : ℕ∞) :=
  LostTypical.part_two (prob := ‹IsProbabilityMeasure P›) hP hr hh

/-- Part 3: almost surely the least size is at least 2b. -/
theorem at_least {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) (P : Measure (Simplex (Fin (r+1))))
    [IsProbabilityMeasure P] (hP : hasDensity P) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ((2*(r+1) : ℕ) : ℕ∞) ≤ size ⊤ (mixture ⊤ p w) :=
  LostTypical.part_three (prob := ‹IsProbabilityMeasure P›) hP hr hh

/-- Part 4: if N(n-2) ≤ h, then almost surely the least size exceeds n. For n < 2 the number
n-2 is read as 0, which only makes the condition stronger, and N(0) = 1 ≤ h holds. -/
theorem more_than {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) (n : ℕ) (hn : monomials r (n-2) ≤ h)
    (P : Measure (Simplex (Fin (r+1)))) [IsProbabilityMeasure P] (hP : hasDensity P) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      (n : ℕ∞) < size ⊤ (mixture ⊤ p w) :=
  LostTypical.part_four_count (prob := ‹IsProbabilityMeasure P›) hP hr hh hn

/-- Part 4, sharper form: one choice of h points, real or complex, suffices at which no
polynomial of weight at most n except zero vanishes with its first derivatives. For complex
points the polynomials have complex coefficients. -/
theorem more_than_if {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) (n : ℕ)
    (H : (∃ z : Fin h → Fin r → ℝ, rigid n z) ∨ ∃ z : Fin h → Fin r → ℂ, rigid n z)
    (P : Measure (Simplex (Fin (r+1)))) [IsProbabilityMeasure P] (hP : hasDensity P) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      (n : ℕ∞) < size ⊤ (mixture ⊤ p w) :=
  LostTypical.part_four (prob := ‹IsProbabilityMeasure P›) hP hr H

end FiniteMath.Verification.LostTypicalBounds
