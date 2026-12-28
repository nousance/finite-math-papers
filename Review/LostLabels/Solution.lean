module

public import FiniteMath.LostLabels.Sharp

@[expose] public section

/-!
# Group sizes for mixtures whose slot labels are lost inside blocks

The slots are the elements of a finite type, and `c i` names the block of slot `i`.
A group draws one vector p of slot probabilities at random and makes n independent
trials. The report gives the counts of the slots of every block without saying
which slot of the block had which count.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Review.LostLabels

variable {ι κ : Type*} [Fintype ι]

/-- The vectors of slot probabilities. -/
def simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- The number of slots in the largest block. -/
def largest (c : ι → κ) : ℕ :=
  Finset.univ.sup fun i => (Finset.univ.filter fun j => c j = c i).card

/-- How many of the trials x landed in slot i. -/
def count {n : ℕ} (x : Fin n → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => x j = i).card

/-- Two results of the trials give the same report when their counts agree
after the slots are renamed inside blocks. -/
def alike (c : ι → κ) {n : ℕ} (x y : Fin n → ι) : Prop :=
  ∃ σ : Equiv.Perm ι, (∀ i, c (σ i) = c i) ∧ ∀ i, count x (σ i) = count y i

/-- Probability of the report of x when slot i has probability p i:
the total probability of all results of the trials with that report. -/
def chance (c : ι → κ) {n : ℕ} (x : Fin n → ι) (p : ι → ℝ) : ℝ :=
  ∑ y : Fin n → ι with alike c x y, ∏ j, p (y j)

/-- Two vectors of slot probabilities are the same type when they agree
after the slots are renamed inside blocks. -/
def sameType (c : ι → κ) (p q : ι → ℝ) : Prop :=
  ∃ σ : Equiv.Perm ι, (∀ i, c (σ i) = c i) ∧ ∀ i, p (σ i) = q i

/-- A mixture is a probability law on the vectors of slot probabilities. -/
def isMixture (μ : Measure (ι → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ p ∂μ, p ∈ simplex ι

/-- The mixture is carried by at most h types. -/
def atMost (c : ι → κ) (h : ℕ) (μ : Measure (ι → ℝ)) : Prop :=
  ∃ s : Finset (ι → ℝ), s.card ≤ h ∧ ∀ᵐ p ∂μ, ∃ q ∈ s, sameType c q p

/-- Probability of the report of x for a group from the mixture. -/
def report (c : ι → κ) (μ : Measure (ι → ℝ)) {n : ℕ} (x : Fin n → ι) : ℝ :=
  ∫ p, chance c x p ∂μ

/-- Two mixtures are equal as laws on types: they give the same probability
to every measurable set that contains with a vector all vectors of its type. -/
def sameMixture (c : ι → κ) (μ ν : Measure (ι → ℝ)) : Prop :=
  ∀ A : Set (ι → ℝ), MeasurableSet A →
    (∀ p q, sameType c p q → p ∈ A → q ∈ A) → μ A = ν A

/-- Groups of size n tell any two mixtures with at most h types apart
exactly when n ≥ b(2h−1), where b is the size of the largest block. -/
theorem bounded_threshold (c : ι → κ) (hι : 2 ≤ Fintype.card ι) (n h : ℕ) (hh : 0 < h) :
    (∀ μ ν : Measure (ι → ℝ), isMixture μ → isMixture ν → atMost c h μ → atMost c h ν →
      (∀ x : Fin n → ι, report c μ x = report c ν x) → sameMixture c μ ν) ↔
    largest c * (2*h-1) ≤ n :=
  _root_.LostLabels.bounded_iff c hι n h hh

/-- Groups of size n tell a mixture with at most h types apart from every
other mixture, finite or not, exactly when n ≥ 2bh. -/
theorem any_competitor_threshold (c : ι → κ) (hι : 2 ≤ Fintype.card ι) (n h : ℕ) (hh : 0 < h) :
    (∀ μ ν : Measure (ι → ℝ), isMixture μ → isMixture ν → atMost c h μ →
      (∀ x : Fin n → ι, report c μ x = report c ν x) → sameMixture c μ ν) ↔
    largest c * (2*h) ≤ n :=
  _root_.LostLabels.any_iff c hι n h hh

/-- Below either size there are two finite mixtures with positive weights, no
type in common and the same report law for every group size up to n. One has h
types. The other has l = h types for n < b(2h−1), or l = h+1 types for n < 2bh. -/
theorem collision (c : ι → κ) (hι : 2 ≤ Fintype.card ι) (n h l : ℕ) (hh : 0 < h)
    (hl : l = h ∨ l = h+1) (hn : n < largest c * (h+l-1)) :
    ∃ (p : Fin l → ι → ℝ) (q : Fin h → ι → ℝ) (v : Fin l → ℝ) (w : Fin h → ℝ),
      (∀ i, p i ∈ simplex ι) ∧ (∀ i, q i ∈ simplex ι) ∧
      (∀ i j, sameType c (p i) (p j) → i = j) ∧ (∀ i j, sameType c (q i) (q j) → i = j) ∧
      (∀ i j, ¬ sameType c (p i) (q j)) ∧
      (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ ∑ i, v i = 1 ∧ ∑ i, w i = 1 ∧
      ∀ m ≤ n, ∀ x : Fin m → ι,
        ∑ i, v i * chance c x (p i) = ∑ i, w i * chance c x (q i) :=
  _root_.LostLabels.collision c hι n h l hh hl hn

end FiniteMath.Review.LostLabels
