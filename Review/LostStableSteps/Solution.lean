module

public import Review.LostSharpProof.Steps
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

/-!
# Integrals of polynomials in the coordinates, and Kergin interpolation

The slots are the elements of a finite type. Reports show the counts of the slots only up
to a group G of permutations of the slots. A type is a vector of slot probabilities up to
the renamings in G, and a mixture is a Borel probability law on the types.
-/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace FiniteMath.Verification.LostStableSteps

variable {ι : Type*} [Fintype ι]

/-- The vectors of slot probabilities. -/
def Simplex (ι : Type*) [Fintype ι] : Type _ :=
  {p : ι → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

instance : TopologicalSpace (Simplex ι) :=
  inferInstanceAs (TopologicalSpace {p : ι → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})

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

/-- Results of the trials up to renaming. The classes are the reports. -/
def reports (G : Subgroup (Equiv.Perm ι)) (n : ℕ) : Setoid (Fin n → ι) where
  r := alike G
  iseqv :=
    { refl := fun _ => ⟨1, G.one_mem, fun _ => rfl⟩
      symm := fun ⟨σ, hσ, h⟩ => ⟨σ⁻¹, G.inv_mem hσ, fun i => by rw [← h]; simp⟩
      trans := fun ⟨σ, hσ, h⟩ ⟨τ, hτ, k⟩ =>
        ⟨σ * τ, G.mul_mem hσ hτ, fun i => by rw [Equiv.Perm.mul_apply, h, k]⟩ }

/-- Total variation distance between the report laws of two mixtures at group size n: half the
sum of the differences of the probabilities over all reports. `r.out` is any result of the
trials with the report r. -/
def variation (G : Subgroup (Equiv.Perm ι)) (n : ℕ) (μ ν : Measure (Types G)) : ℝ :=
  (1/2) * ∑ r : Quotient (reports G n), |report G μ r.out - report G ν r.out|

variable {κ : Type*}

/-- The number of slots in the largest block, when `c i` names the block of slot i. -/
def largest (c : ι → κ) : ℕ :=
  Finset.univ.sup fun i => (Finset.univ.filter fun j => c j = c i).card

/-- All renamings of slots inside blocks. -/
def renamings (c : ι → κ) : Subgroup (Equiv.Perm ι) where
  carrier := {σ | ∀ i, c (σ i) = c i}
  mul_mem' := by
    intro a b ha hb i
    rw [Equiv.Perm.mul_apply, ha, hb]
  one_mem' := fun _ => rfl
  inv_mem' := by
    intro a ha i
    have := ha (a⁻¹ i)
    simpa using this.symm

/-- The elementary symmetric polynomial of degree j in the entries of p in B. -/
def esymm (B : Finset ι) (j : ℕ) (p : ι → ℝ) : ℝ := ∑ t ∈ B.powersetCard j, ∏ i ∈ t, p i

/-- The coordinates: a block k and a degree from 1 to the number of slots of the block, here
numbered from 0. -/
def Coord (c : ι → κ) : Type _ := Σ k : κ, Fin (Finset.univ.filter fun i => c i = k).card

/-- Renaming the slots inside blocks does not change the coordinates. -/
theorem esymm_rename (c : ι → κ) (k : κ) (j : ℕ) {σ : Equiv.Perm ι} (hσ : ∀ i, c (σ i) = c i)
    (p : ι → ℝ) : esymm (Finset.univ.filter fun i => c i = k) j (fun i => p (σ i)) =
      esymm (Finset.univ.filter fun i => c i = k) j p := by
  have e : (Finset.univ.filter fun i => c i = k).map σ.toEmbedding =
      Finset.univ.filter fun i => c i = k := by
    ext i
    have h := hσ (σ.symm i)
    rw [Equiv.apply_symm_apply] at h
    simp [Finset.mem_map_equiv, h]
  unfold esymm
  conv_rhs => rw [← e, Finset.powersetCard_map]
  simp [Finset.sum_map]

/-- The map E: the elementary symmetric polynomials of all blocks, as functions of the type. -/
def coords (c : ι → κ) : Types (renamings c) → Coord c → ℝ :=
  Quotient.lift (fun p x => esymm (Finset.univ.filter fun i => c i = x.1) (x.2+1) p.1) (by
    rintro p q ⟨σ, hσ, h⟩
    funext x
    have : q.1 = fun i => p.1 (σ i) := funext fun i => (h i).symm
    rw [this]
    exact (esymm_rename c x.1 _ hσ p.1).symm)

/-- Let f be a polynomial of degree at most k in the coordinates whose coefficients, except the
constant one, are at most A in absolute value, and let n ≥ bk. If the report laws at size n have
total variation distance at most ε, the integrals of f(E(p)) differ by at most C A ε. The
constant C depends only on the number m of slots and on k. -/
theorem integrals (m k : ℕ) (hm : 2 ≤ m) : ∃ C : ℝ, ∀ (c : Fin m → Fin m) (n : ℕ),
    largest c * k ≤ n → ∀ (f : MvPolynomial (Coord c) ℝ) (A : ℝ), f.totalDegree ≤ k →
      (∀ s ≠ 0, |f.coeff s| ≤ A) →
      ∀ (μ ν : Measure (Types (renamings c))) (ε : ℝ),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν → variation _ n μ ν ≤ ε →
      |∫ t, MvPolynomial.eval (coords c t) f ∂μ - ∫ t, MvPolynomial.eval (coords c t) f ∂ν| ≤
        C * A * ε :=
  LostSharp.integrals m k hm

/-- Let k ≥ 2, let z₁, …, z_k be points of [0,1]^m, with repetitions allowed, let φ be a
1-Lipschitz function on ℝ^m and 0 < δ ≤ 1. There is a polynomial P of degree at most k−1 whose
coefficients, except the constant one, are at most C δ^(2−k), with
|φ(y) − P(y)| ≤ δ + C δ^(1−k) ∏ⱼ |y − zⱼ| on [0,1]^m. The constant C depends only on m and k. -/
theorem interpolation (m k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, ∀ (φ : EuclideanSpace ℝ (Fin m) → ℝ), (∀ x y, |φ x - φ y| ≤ dist x y) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin k → EuclideanSpace ℝ (Fin m),
      (∀ j i, z j i ∈ Set.Icc (0:ℝ) 1) →
      ∃ P : MvPolynomial (Fin m) ℝ, P.totalDegree ≤ k-1 ∧
        (∀ s ≠ 0, |P.coeff s| ≤ C * δ^(2-(k:ℤ))) ∧
        ∀ y : EuclideanSpace ℝ (Fin m), (∀ i, y i ∈ Set.Icc (0:ℝ) 1) →
          |φ y - MvPolynomial.eval y P| ≤ δ + C * δ^(1-(k:ℤ)) * ∏ j, dist y (z j) :=
  LostSharp.interpolation m k hk

end FiniteMath.Verification.LostStableSteps
