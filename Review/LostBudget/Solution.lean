module

public import Review.LostBudgetProof.LogUpper
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

/-!
# How well a mixture can be estimated from T trials, in groups of equal size or of any preassigned sizes

The slots are the elements of a finite type. Reports show the counts of the slots only up
to a group G of permutations of the slots. A type is a vector of slot probabilities up to
the renamings in G, and a mixture is a Borel probability law on the types.
-/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace FiniteMath.Verification.LostBudget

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

/-- The least worst expected error for N groups with n trials each. An estimator T assigns a law on
types to every list of N reports. The groups are independent, so a list has the product of the
probabilities of its reports. The worst case is over all mixtures of at most h types, and the
error is the Wasserstein distance to the true mixture. `r.out` is any result of the trials with
the report r. -/
def risk (G : Subgroup (Equiv.Perm ι)) (h n N : ℕ) : ℝ≥0∞ :=
  ⨅ (T : (Fin N → Quotient (reports G n)) → Measure (Types G))
    (_ : ∀ d, IsProbabilityMeasure (T d)),
    ⨆ (μ : Measure (Types G)) (_ : IsProbabilityMeasure μ ∧ atMost h μ),
      ∑ d : Fin N → Quotient (reports G n),
        ENNReal.ofReal (∏ j, report G μ (d j).out) * wasserstein G (T d) μ

/-- The least worst expected error for groups of the sizes l 0, …, l (k-1). An estimator T assigns a
law on types to every list of reports, one for each group. The groups are independent, so a list has
the product of the probabilities of its reports. The worst case is over all mixtures of at most h
types, and the error is the Wasserstein distance to the true mixture. `r.out` is any result of the
trials with the report r. -/
def riskList (G : Subgroup (Equiv.Perm ι)) (h : ℕ) {k : ℕ} (l : Fin k → ℕ) : ℝ≥0∞ :=
  ⨅ (T : (∀ i, Quotient (reports G (l i))) → Measure (Types G))
    (_ : ∀ d, IsProbabilityMeasure (T d)),
    ⨆ (μ : Measure (Types G)) (_ : IsProbabilityMeasure μ ∧ atMost h μ),
      ∑ d : ∀ i, Quotient (reports G (l i)),
        ENNReal.ofReal (∏ i, report G μ (d i).out) * wasserstein G (T d) μ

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

/-- The least risk when T trials are spent on groups of one common size: the infimum over all sizes
n ≥ 1 and numbers N ≥ 1 of groups with nN ≤ T. -/
def riskEqual (G : Subgroup (Equiv.Perm ι)) (h T : ℕ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (N : ℕ) (_ : 1 ≤ n ∧ 1 ≤ N ∧ n*N ≤ T), risk G h n N

/-- The least risk over all lists of positive group sizes with sum at most T. -/
def riskAny (G : Subgroup (Equiv.Perm ι)) (h T : ℕ) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (l : Fin k → ℕ) (_ : (∀ i, 1 ≤ l i) ∧ ∑ i, l i ≤ T), riskList G h l

/-- T^(-1/2) for h = 1 and T^(-L/(4L-2)) for h ≥ 2, where L = b(2h-1). -/
def rateEqual (b h T : ℕ) : ℝ :=
  if h = 1 then (T:ℝ)^(-(1/2:ℝ))
  else (T:ℝ)^(-(((b*(2*h-1) : ℕ):ℝ)/(4*((b*(2*h-1) : ℕ):ℝ)-2)))

/-- T^(-1/2) for h = 1 and for h = 2 with all labels kept (b = 1), and √(log(2T)/T) otherwise. -/
def rateAny (b h T : ℕ) : ℝ :=
  if h = 1 ∨ b = 1 ∧ h = 2 then (T:ℝ)^(-(1/2:ℝ)) else √(Real.log (2*T)/T)

/-- For every budget T ≥ 1 the least risk with groups of equal size is between two positive constant
multiples of the rate. The constants depend only on the number m of slots and on h. -/
theorem equal_sizes (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) : ∃ a C : ℝ, 0 < a ∧ ∀ (c : Fin m → Fin m)
    (T : ℕ), 1 ≤ T →
      ENNReal.ofReal (a * rateEqual (largest c) h T) ≤ riskEqual (renamings c) h T ∧
      riskEqual (renamings c) h T ≤ ENNReal.ofReal (C * rateEqual (largest c) h T) :=
  _root_.LostBudget.equal_sizes m h hm hh

/-- For every budget T ≥ 1 the least risk with groups of any preassigned sizes is between two positive
constant multiples of the rate. The constants depend only on the number m of slots and on h. -/
theorem any_sizes (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) : ∃ a C : ℝ, 0 < a ∧ ∀ (c : Fin m → Fin m)
    (T : ℕ), 1 ≤ T →
      ENNReal.ofReal (a * rateAny (largest c) h T) ≤ riskAny (renamings c) h T ∧
      riskAny (renamings c) h T ≤ ENNReal.ofReal (C * rateAny (largest c) h T) :=
  _root_.LostBudget.any_sizes m h hm hh

end FiniteMath.Verification.LostBudget
