module

public import FiniteMath.LostCycle.Sharp

@[expose] public section

/-!
# Group sizes for mixtures when the starting point of a cycle is lost

The m slots form a cycle and are numbered by the integers modulo m. A group draws one
vector p of slot probabilities at random and makes n independent trials. The report
gives the counts of the slots in their order around the cycle, but not at which slot
the numbering starts. So counts that differ by a cyclic shift give the same report.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Review.LostCycle

variable {m : ℕ} [NeZero m]

/-- The vectors of slot probabilities. -/
def simplex (m : ℕ) [NeZero m] : Set (ZMod m → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- How many of the trials x landed in slot i. -/
def count {n : ℕ} (x : Fin n → ZMod m) (i : ZMod m) : ℕ :=
  (Finset.univ.filter fun j => x j = i).card

/-- Two results of the trials give the same report when their counts agree
after a cyclic shift. -/
def alike {n : ℕ} (x y : Fin n → ZMod m) : Prop :=
  ∃ a : ZMod m, ∀ i, count x (i + a) = count y i

/-- Probability of the report of x when slot i has probability p i:
the total probability of all results of the trials with that report. -/
def chance {n : ℕ} (x : Fin n → ZMod m) (p : ZMod m → ℝ) : ℝ :=
  ∑ y : Fin n → ZMod m with alike x y, ∏ j, p (y j)

/-- Two vectors of slot probabilities are the same type when they agree
after a cyclic shift. -/
def sameType (p q : ZMod m → ℝ) : Prop :=
  ∃ a : ZMod m, ∀ i, p (i + a) = q i

/-- A mixture is a probability law on the vectors of slot probabilities. -/
def isMixture (μ : Measure (ZMod m → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ p ∂μ, p ∈ simplex m

/-- The mixture is carried by at most h types. -/
def atMost (h : ℕ) (μ : Measure (ZMod m → ℝ)) : Prop :=
  ∃ s : Finset (ZMod m → ℝ), s.card ≤ h ∧ ∀ᵐ p ∂μ, ∃ q ∈ s, sameType q p

/-- Probability of the report of x for a group from the mixture. -/
def report (μ : Measure (ZMod m → ℝ)) {n : ℕ} (x : Fin n → ZMod m) : ℝ :=
  ∫ p, chance x p ∂μ

/-- Two mixtures are equal as laws on types: they give the same probability
to every measurable set that contains with a vector all its cyclic shifts. -/
def sameMixture (μ ν : Measure (ZMod m → ℝ)) : Prop :=
  ∀ A : Set (ZMod m → ℝ), MeasurableSet A →
    (∀ p q, sameType p q → p ∈ A → q ∈ A) → μ A = ν A

/-- For m ≥ 4 slots, groups of size n tell any two mixtures with at most h types
apart exactly when n ≥ mh. -/
theorem bounded_threshold (hm : 4 ≤ m) (n h : ℕ) (hh : 0 < h) :
    (∀ μ ν : Measure (ZMod m → ℝ), isMixture μ → isMixture ν → atMost h μ → atMost h ν →
      (∀ x : Fin n → ZMod m, report μ x = report ν x) → sameMixture μ ν) ↔
    m * h ≤ n :=
  _root_.LostCycle.bounded_iff hm n h hh

/-- For m ≥ 4 slots, the same size is needed and enough to tell a mixture with at
most h types apart from every other mixture, finite or not. -/
theorem any_competitor_threshold (hm : 4 ≤ m) (n h : ℕ) (hh : 0 < h) :
    (∀ μ ν : Measure (ZMod m → ℝ), isMixture μ → isMixture ν → atMost h μ →
      (∀ x : Fin n → ZMod m, report μ x = report ν x) → sameMixture μ ν) ↔
    m * h ≤ n :=
  _root_.LostCycle.any_iff hm n h hh

/-- For every number m of slots, size h·max(4, m) is enough against every other mixture.
For m = 3 this gives 4h. -/
theorem any_competitor_enough (n h : ℕ) (hn : max 4 m * h ≤ n) :
    ∀ μ ν : Measure (ZMod m → ℝ), isMixture μ → isMixture ν → atMost h μ →
      (∀ x : Fin n → ZMod m, report μ x = report ν x) → sameMixture μ ν :=
  fun _ _ hμ hν aμ e => _root_.LostCycle.any_upper hn hμ hν aμ e

/-- For m ≥ 3 slots, size mh is needed already for two mixtures with at most h types.
For m = 3 this gives 3h. -/
theorem size_needed (hm : 3 ≤ m) (n h : ℕ) (hh : 0 < h)
    (tell : ∀ μ ν : Measure (ZMod m → ℝ), isMixture μ → isMixture ν → atMost h μ → atMost h ν →
      (∀ x : Fin n → ZMod m, report μ x = report ν x) → sameMixture μ ν) :
    m * h ≤ n :=
  _root_.LostCycle.size_needed hm n h hh tell

/-- For m ≥ 3 slots and n < mh there are two mixtures of h types each, all with weight
1/h, no type in common, and the same report law for every group size up to n. -/
theorem collision (hm : 3 ≤ m) (n h : ℕ) (hn : n < m * h) :
    ∃ p q : Fin h → ZMod m → ℝ,
      (∀ i, p i ∈ simplex m) ∧ (∀ i, q i ∈ simplex m) ∧
      (∀ i j, sameType (p i) (p j) → i = j) ∧ (∀ i j, sameType (q i) (q j) → i = j) ∧
      (∀ i j, ¬ sameType (p i) (q j)) ∧
      ∀ k ≤ n, ∀ x : Fin k → ZMod m,
        ∑ i, 1 / (h : ℝ) * chance x (p i) = ∑ i, 1 / (h : ℝ) * chance x (q i) :=
  _root_.LostCycle.collision hm n h hn

end FiniteMath.Review.LostCycle
