module

public import Review.LostStableProof.Final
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
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

/-!
# Reports whose probabilities are known approximately

The slots are the elements of a finite type. Reports show the counts of the slots only up
to a group G of permutations of the slots. A type is a vector of slot probabilities up to
the renamings in G, and a mixture is a Borel probability law on the types.
-/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace FiniteMath.Verification.LostStable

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

/-- Distance of two types: the least value of maxᵢ |pᵢ − qᵢ| over all vectors p, q of the two
types. -/
def typeDist (G : Subgroup (Equiv.Perm ι)) (s t : Types G) : ℝ :=
  sInf {r | ∃ p q : Simplex ι, typeOf G p = s ∧ typeOf G q = t ∧ r = dist p.1 q.1}

/-- The Wasserstein distance: the least mean distance of types over all couplings. -/
def wasserstein (G : Subgroup (Equiv.Perm ι)) (μ ν : Measure (Types G)) : ℝ≥0∞ :=
  ⨅ (π : Measure (Types G × Types G)) (_ : π.map Prod.fst = μ ∧ π.map Prod.snd = ν),
    ∫⁻ z, ENNReal.ofReal (typeDist G z.1 z.2) ∂π

/-- The mixture is carried by at most h types. -/
def atMost {G : Subgroup (Equiv.Perm ι)} (h : ℕ) (μ : Measure (Types G)) : Prop :=
  ∃ s : Finset (Types G), s.card ≤ h ∧ ∀ᵐ t ∂μ, t ∈ s

variable {κ : Type*}

/-- The slots in the block of slot i, when `c i` names the block of slot i. -/
def block (c : ι → κ) (i : ι) : Finset ι := Finset.univ.filter fun j => c j = c i

/-- The number of slots in the largest block. -/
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

/-- If the elementary symmetric polynomials of all blocks differ by at most η, the types
have distance at most 4bη^(1/b), where b is the size of the largest block. -/
theorem roots (c : ι → κ) (p q : Simplex ι) (η : ℝ) (hη : 0 ≤ η)
    (close : ∀ i j, 1 ≤ j → j ≤ (block c i).card →
      |esymm (block c i) j p.1 - esymm (block c i) j q.1| ≤ η) :
    typeDist (renamings c) (typeOf _ p) (typeOf _ q) ≤ 4 * largest c * η^(1/(largest c : ℝ)) :=
  LostTypes.roots c p q η hη close

/-- Let μ and ν have at most h types, and let n ≥ b(2h−1). If the report laws at size n have
total variation distance at most ε, the mixtures have Wasserstein distance at most
C ε^(1/(b(2h−1))). The constant C depends only on the number m of slots and on h. The m slots
are numbered, and `c i` is the number of the block of slot i. -/
theorem stable_bounded (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) :
    ∃ C : ℝ, ∀ (c : Fin m → Fin m) (n : ℕ), largest c * (2*h-1) ≤ n →
      ∀ (μ ν : Measure (Types (renamings c))) (ε : ℝ),
        IsProbabilityMeasure μ → IsProbabilityMeasure ν → atMost h μ → atMost h ν →
        variation _ n μ ν ≤ ε →
        wasserstein _ μ ν ≤ ENNReal.ofReal (C * ε^(1/((largest c * (2*h-1) : ℕ) : ℝ))) :=
  LostTypes.stable_one m h hm hh

/-- Let μ have at most h types and let ν be any mixture, with finitely many types or not, and
let n ≥ 2bh. If the report laws at size n have total variation distance at most ε, the mixtures
have Wasserstein distance at most C ε^(1/(2bh)). The constant C depends only on m and h. -/
theorem stable_any (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) :
    ∃ C : ℝ, ∀ (c : Fin m → Fin m) (n : ℕ), largest c * (2*h) ≤ n →
      ∀ (μ ν : Measure (Types (renamings c))) (ε : ℝ),
        IsProbabilityMeasure μ → IsProbabilityMeasure ν → atMost h μ →
        variation _ n μ ν ≤ ε →
        wasserstein _ μ ν ≤ ENNReal.ofReal (C * ε^(1/((largest c * (2*h) : ℕ) : ℝ))) :=
  LostTypes.stable_any m h hm hh

end FiniteMath.Verification.LostStable
