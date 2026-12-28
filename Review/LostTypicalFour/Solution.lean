module

public import Review.LostTypicalProof.Positive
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

@[expose] public section

/-!
# The group size for four random types of three slots

The slots are the elements of a finite type. Reports show the counts of the slots only up
to a group G of permutations of the slots. A type is a vector of slot probabilities up to
the renamings in G, and a mixture is a Borel probability law on the types. Here all labels
are lost: G consists of all permutations of three slots.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Verification.LostTypicalFour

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

/-- The density is positive: moreover volume on the range of these coordinates is absolutely
continuous with respect to their law. -/
def positiveDensity (P : Measure (Simplex ι)) : Prop :=
  ∃ i₀ : ι, (P.map fun p (i : {i : ι // i ≠ i₀}) => p.1 i) ≪ volume ∧
    volume.restrict (Set.range fun (p : Simplex ι) (i : {i : ι // i ≠ i₀}) => p.1 i) ≪
      P.map fun p (i : {i : ι // i ≠ i₀}) => p.1 i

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

/-- For four types drawn independently from a law with a density the least size is 10 or 12
almost surely, whatever the positive weights. -/
theorem ten_or_twelve (P : Measure (Simplex (Fin 3))) [IsProbabilityMeasure P]
    (hP : hasDensity P) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin 4 => P), ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size ⊤ (mixture ⊤ p w) = 10 ∨ size ⊤ (mixture ⊤ p w) = 12 :=
  LostTypical.four_sizes (prob := ‹IsProbabilityMeasure P›) hP

/-- If the density is positive, then with positive probability the least size is 10, for all
positive weights at once. -/
theorem ten_occurs (P : Measure (Simplex (Fin 3))) [IsProbabilityMeasure P]
    (hP : positiveDensity P) :
    0 < Measure.pi (fun _ : Fin 4 => P) {p | ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size ⊤ (mixture ⊤ p w) = 10} :=
  LostTypical.ten_positive (prob := ‹IsProbabilityMeasure P›) hP

/-- If the density is positive, then with positive probability the least size is 12, for all
positive weights at once. -/
theorem twelve_occurs (P : Measure (Simplex (Fin 3))) [IsProbabilityMeasure P]
    (hP : positiveDensity P) :
    0 < Measure.pi (fun _ : Fin 4 => P) {p | ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size ⊤ (mixture ⊤ p w) = 12} :=
  LostTypical.twelve_positive (prob := ‹IsProbabilityMeasure P›) hP

end FiniteMath.Verification.LostTypicalFour
