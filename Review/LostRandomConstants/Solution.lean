module

public import Review.LostBothProof.Last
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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ENatENNReal

@[expose] public section

/-!
# How large the groups must be for a mixture of many random types

The slots are the elements of a finite type. Reports show the counts of the slots only up
to a group G of permutations of the slots. A type is a vector of slot probabilities up to
the renamings in G, and a mixture is a Borel probability law on the types. The types are drawn
independently from a law with a positive density and get arbitrary positive weights. The least
size of the groups that tell this mixture apart from every other law lies between two explicit
bounds, up to a factor near 1, and comes near each of them with positive probability.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Verification.LostRandomConstants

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

/-- The lower end (m! |G| h)^(1/(m-1)), where k = |G|. -/
def lowEnd (m k h : ℕ) : ℝ := ((m.factorial : ℝ) * k * h) ^ (1 / ((m:ℝ) - 1))

/-- The upper end 2((m-1)! |G| h)^(1/(m-1)), where k = |G|. -/
def highEnd (m k h : ℕ) : ℝ := 2 * (((m-1).factorial : ℝ) * k * h) ^ (1 / ((m:ℝ) - 1))

variable {m : ℕ}

/-- For h large, depending on G and ε only, the least size is almost surely at least (1-ε) times the
lower end, for all positive weights at once. -/
theorem lower_sure (hm : 2 ≤ m) (G : Subgroup (Equiv.Perm (Fin m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ h ≥ H, ∀ (P : Measure (Simplex (Fin m))) [IsProbabilityMeasure P], positiveDensity P →
      ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
        ENNReal.ofReal ((1-ε) * lowEnd m (Nat.card G) h) ≤ (size G (mixture G p w) : ENNReal) :=
  LostBoth.lower_sure hm G hε

/-- For h large the least size is almost surely at most (1+ε) times the upper end. -/
theorem upper_sure (hm : 2 ≤ m) (G : Subgroup (Equiv.Perm (Fin m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ h ≥ H, ∀ (P : Measure (Simplex (Fin m))) [IsProbabilityMeasure P], positiveDensity P →
      ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
        (size G (mixture G p w) : ENNReal) ≤ ENNReal.ofReal ((1+ε) * highEnd m (Nat.card G) h) :=
  LostBoth.upper_sure hm G hε

/-- For h large the least size is at most (1+ε) times the lower end with positive probability. -/
theorem lower_near (hm : 2 ≤ m) (G : Subgroup (Equiv.Perm (Fin m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ h ≥ H, ∀ (P : Measure (Simplex (Fin m))) [IsProbabilityMeasure P], positiveDensity P →
      0 < Measure.pi (fun _ : Fin h => P) {p | ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
        (size G (mixture G p w) : ENNReal) ≤ ENNReal.ofReal ((1+ε) * lowEnd m (Nat.card G) h)} :=
  LostBoth.lower_near hm G hε

/-- For h large the least size is at least (1-ε) times the upper end with positive probability. -/
theorem upper_near (hm : 2 ≤ m) (G : Subgroup (Equiv.Perm (Fin m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ h ≥ H, ∀ (P : Measure (Simplex (Fin m))) [IsProbabilityMeasure P], positiveDensity P →
      0 < Measure.pi (fun _ : Fin h => P) {p | ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
        ENNReal.ofReal ((1-ε) * highEnd m (Nat.card G) h) ≤ (size G (mixture G p w) : ENNReal)} :=
  LostBoth.upper_near hm G hε

end FiniteMath.Verification.LostRandomConstants
