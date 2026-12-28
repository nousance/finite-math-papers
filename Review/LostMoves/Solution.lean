module

public import Review.LostMoveProof.Final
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
# From the discrepancy of split counts to couplings: short moves and separated sets

The slots are the elements of a finite type. Reports show the counts of the slots only up
to a group G of permutations of the slots. A type is a vector of slot probabilities up to
the renamings in G, and a mixture is a Borel probability law on the types.
-/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace FiniteMath.Verification.LostMoves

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

/-- The mixture is carried by at most h types. -/
def atMost {G : Subgroup (Equiv.Perm ι)} (h : ℕ) (μ : Measure (Types G)) : Prop :=
  ∃ s : Finset (Types G), s.card ≤ h ∧ ∀ᵐ t ∂μ, t ∈ s

/-- Split the n trials x into j batches of ⌊n/j⌋ consecutive trials and discard the unused ones.
This is the number of trials of batch i in slot s. -/
def table {n : ℕ} (j : ℕ) (x : Fin n → ι) (i : Fin j) (s : ι) : ℕ :=
  (Finset.univ.filter fun t : Fin n => t.val / (n/j) = i.val ∧ x t = s).card

/-- Given a report r, label its counts by a random renaming in G, order the trials at random and
split them into j batches. All results of the trials with the report r are then equally likely.
This is the conditional probability that every count of the split table reaches its threshold
in a. -/
def reached (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (r : Quotient (reports G n)) (j : ℕ)
    (a : Fin j → ι → Fin (n+1)) : ℝ :=
  ((Finset.univ.filter fun x : Fin n → ι =>
      alike G r.out x ∧ ∀ i s, (a i s : ℕ) ≤ table j x i s).card : ℝ) /
    (Finset.univ.filter fun x : Fin n → ι => alike G r.out x).card

/-- The discrepancy D_n of two distributions p, q on the reports: the largest value of
2^(-j) |P_j(p)(H) − P_j(q)(H)| over the numbers 1 ≤ j ≤ n of batches, here written j+1, and over
the events H given by a threshold for each count. Thresholds above n are never reached and
are left out. -/
def discrepancy (G : Subgroup (Equiv.Perm ι)) (n : ℕ) (p q : Quotient (reports G n) → ℝ) : ℝ :=
  ⨆ j : Fin n, (1/2:ℝ)^(j.val+1) * ⨆ a : Fin (j.val+1) → ι → Fin (n+1),
    |∑ r, p r * reached G r (j.val+1) a - ∑ r, q r * reached G r (j.val+1) a|

/-- The discrepancy of the report laws of two mixtures at size n. -/
def distance (G : Subgroup (Equiv.Perm ι)) (n : ℕ) (μ ν : Measure (Types G)) : ℝ :=
  discrepancy G n (fun r => report G μ r.out) (fun r => report G ν r.out)

/-- There is a coupling in which moves longer than n^(-1/2) carry mass at most `long` and all other
moves together cost at most `cheap`. -/
def goodCoupling {G : Subgroup (Equiv.Perm ι)} (n : ℕ) (μ ν : Measure (Types G)) (long cheap : ℝ) : Prop :=
  ∃ π : Measure (Types G × Types G), (π.map Prod.fst = μ ∧ π.map Prod.snd = ν) ∧
    ∫⁻ z, (if 1/√n < typeDist G z.1 z.2 then 1 else 0) ∂π ≤ ENNReal.ofReal long ∧
    ∫⁻ z, (if typeDist G z.1 z.2 ≤ 1/√n then ENNReal.ofReal (typeDist G z.1 z.2) else 0) ∂π ≤
      ENNReal.ofReal cheap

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

/-- Let n ≥ b(2h-1), let μ and ν have at most h types each and let D be the discrepancy of their
report laws. If two sets A, B of types carry both mixtures and are separated by at least
c₀ n^(-1/2), the masses of A under μ and ν differ by at most C D, where C depends only on m, h
and c₀. -/
theorem separated (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) (c₀ : ℝ) (c0 : 0 < c₀) :
    ∃ C : ℝ, ∀ (c : Fin m → Fin m) (n : ℕ), largest c * (2*h-1) ≤ n →
    ∀ (μ ν : Measure (Types (renamings c))), IsProbabilityMeasure μ →
      IsProbabilityMeasure ν → atMost h μ → atMost h ν →
      ∀ A B : Set (Types (renamings c)), (∀ᵐ x ∂μ, x ∈ A ∪ B) → (∀ᵐ x ∂ν, x ∈ A ∪ B) →
      (∀ a ∈ A, ∀ x ∈ B, c₀ * (1/√n) ≤ typeDist _ a x) →
      |μ.real A - ν.real A| ≤ C * distance _ n μ ν :=
  LostMove.separated m h hm hh c₀ c0

/-- In the same situation there is a coupling in which moves longer than n^(-1/2) carry mass at
most C D and all other moves together cost at most C n^(-1/2) D^(1/(b(2h-1))). If one of the two
mixtures has at most k < h types, the exponent can be replaced by 1/(2bk). Here C depends
only on m and h. -/
theorem moves (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) :
    ∃ C : ℝ, ∀ (c : Fin m → Fin m) (n : ℕ), largest c * (2*h-1) ≤ n →
    ∀ (μ ν : Measure (Types (renamings c))), IsProbabilityMeasure μ →
      IsProbabilityMeasure ν → atMost h μ → atMost h ν →
      goodCoupling n μ ν (C * distance _ n μ ν)
        (C * (1/√n * distance _ n μ ν^(1/((largest c * (2*h-1) : ℕ):ℝ)))) ∧
      ∀ k, 1 ≤ k → k < h → atMost k μ ∨ atMost k ν →
        goodCoupling n μ ν (C * distance _ n μ ν)
          (C * (1/√n * distance _ n μ ν^(1/((largest c * (2*k) : ℕ):ℝ)))) :=
  LostMove.moves m h hm hh

end FiniteMath.Verification.LostMoves
