module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Review.BlocksGrowthProof.Main

@[expose] public section

/-!
# A lower bound for the error factor in long groups

The slots are the elements of a finite type. A group draws one vector p of slot
probabilities, its type, at random and makes n independent trials. For a block B of b slots
the report gives the counts of the slots outside B and, inside B, either the counts without
their labels or only their total. We compare two mixtures by the total variation distance
of their reports, with all labels kept and for the worst block. The least factor between
the two distances stays bounded below as the groups grow.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Verification.ChangingBlocksGrowth

variable {ι : Type*} [Fintype ι]

/-! ## Reports -/

/-- The vectors of slot probabilities. -/
def simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- How many of the trials x landed in slot i. -/
def count {n : ℕ} (x : Fin n → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => x j = i).card

/-- A kind of report says for each block B which results of the trials look the same. -/
abbrev Kind (ι : Type*) := Finset ι → (n : ℕ) → (Fin n → ι) → (Fin n → ι) → Prop

/-- Labels lost in B: two results look the same when their counts agree after the
slots of B are renamed. -/
def lost : Kind ι := fun B _ x y =>
  ∃ σ : Equiv.Perm ι, (∀ i ∉ B, σ i = i) ∧ ∀ i, count x (σ i) = count y i

/-- B pooled: two results look the same when their counts outside B agree. -/
def pooled : Kind ι := fun B _ x y => ∀ i ∉ B, count x i = count y i

/-- All labels kept: two results look the same when all counts agree. -/
def kept : Kind ι := fun _ _ x y => ∀ i, count x i = count y i

/-! ## Laws and distances -/

/-- A law is a probability measure on the vectors of slot probabilities. -/
def isLaw (μ : Measure (ι → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ p ∂μ, p ∈ simplex ι

/-- The law is a mixture of at most h types. -/
def atMost (h : ℕ) (μ : Measure (ι → ℝ)) : Prop :=
  ∃ s : Finset (ι → ℝ), s.card ≤ h ∧ ∀ᵐ p ∂μ, p ∈ s

/-- The number F(m, b). The numbers (m+j)/(b-1), rounded down, for j < b-1 are the
parts of m when it is split into b-1 whole numbers as equally as possible, and
F(m, b) is the product of their factorials. -/
def bound (m b : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (b-1), ((m+j)/(b-1)).factorial

/-- The event E can be read off the report: results that look the same are both in E or
both outside. -/
def readable (R : Kind ι) (B : Finset ι) {n : ℕ} (E : Finset (Fin n → ι)) : Prop :=
  ∀ x y, R B n x y → (x ∈ E ↔ y ∈ E)

/-- Probability that the results of the n trials of a group lie in E. -/
def eventChance (μ : Measure (ι → ℝ)) {n : ℕ} (E : Finset (Fin n → ι)) : ℝ :=
  ∫ p, ∑ x ∈ E, ∏ j, p (x j) ∂μ

/-- Total variation distance of the reports of size n under two laws, for the block B: the
largest difference of the probabilities of an event that can be read off the report. -/
def distance (R : Kind ι) (B : Finset ι) (n : ℕ) (μ ν : Measure (ι → ℝ)) : ℝ :=
  ⨆ E : {E : Finset (Fin n → ι) // readable R B E}, |eventChance μ E.1 - eventChance ν E.1|

/-- The largest distance over all blocks of b slots. -/
def worst (R : Kind ι) (b n : ℕ) (μ ν : Measure (ι → ℝ)) : ℝ :=
  ⨆ B : {B : Finset ι // B.card = b}, distance R B.1 n μ ν

/-- Total variation distance with all labels kept. The block plays no role here. -/
def labelled (n : ℕ) (μ ν : Measure (ι → ℝ)) : ℝ := distance kept ∅ n μ ν

/-! ## Result -/

/-- Let C(n) be the least constant C for which the distance with all labels is at most C times
the largest distance over the blocks, for all pairs of mixtures of at most h types. The lower
limit of C(n) is at least 2h/(F(m, b)-2h): for every ε > 0, every constant that is valid at a
large enough size n is at least 2h/(F(m, b)-2h)-ε. -/
theorem constant_floor (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (h : ℕ) (h0 : 1 ≤ h)
    (hh : 2 * h < bound (Fintype.card ι) b) (R : Kind ι) (hR : R = lost ∨ R = pooled)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ C : ℝ,
      (∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
        labelled n μ ν ≤ C * worst R b n μ ν) →
      2 * h / ((bound (Fintype.card ι) b : ℝ) - 2 * h) - ε ≤ C :=
  _root_.ChangingBlocks.constant_floor b hb hm h h0 hh R hR ε hε

end FiniteMath.Verification.ChangingBlocksGrowth
