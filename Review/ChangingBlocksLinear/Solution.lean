module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Review.BlocksLinearProof.Main

@[expose] public section

/-!
# Recovering labelled counts from reports with changing blocks

The slots are the elements of a finite type. A group draws one vector p of slot
probabilities, its type, at random and makes n independent trials. For a block B of b slots
the report gives the counts of the slots outside B and, inside B, either the counts without
their labels or only their total. For arbitrary laws of the type we ask at which sizes n the
reports for all blocks determine the labelled counts of the same size.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Verification.ChangingBlocksLinear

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

/-- Probability of the report of x with block B when slot i has probability p i:
the total probability of all results of the trials that look like x. -/
def chance (R : Kind ι) (B : Finset ι) {n : ℕ} (x : Fin n → ι) (p : ι → ℝ) : ℝ :=
  ∑ y : Fin n → ι with R B n x y, ∏ j, p (y j)

/-- All labels kept: two results look the same when all counts agree. -/
def kept : Kind ι := fun _ _ x y => ∀ i, count x i = count y i

/-! ## Laws and distances -/

/-- A law is a probability measure on the vectors of slot probabilities. -/
def isLaw (μ : Measure (ι → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ p ∂μ, p ∈ simplex ι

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

/-! ## The numbers in the results -/

/-- The number d(m, b). The numbers (m+j)/(b-1), rounded down, for j < b-1 are the nearly
equal parts of m, and d(m, b) is the sum of k(k-1)/2 over these parts k. -/
def degree (m b : ℕ) : ℕ := ∑ j ∈ Finset.range (b-1), ((m+j)/(b-1)).choose 2

/-- For a vector a of counts, the sum over all values j of the binomial coefficients
of the number of slots with count j over b. A count is at most the sum of all counts. -/
def ties (b : ℕ) (a : ι → ℕ) : ℕ :=
  ∑ j ∈ Finset.range (∑ i, a i + 1), (Finset.univ.filter fun i => a i = j).card.choose b

/-- The least value of this sum over the vectors of counts of n trials. -/
def leastTies (ι : Type*) [Fintype ι] (b n : ℕ) : ℕ :=
  ⨅ a : {a : ι → ℕ // ∑ i, a i = n}, ties b a.1

/-! ## Results -/

/-- For arbitrary laws, equal reports of size n for all blocks force equal labelled reports
of size n exactly when n < d(m, b), for lost labels and for pooled blocks. -/
theorem linear_threshold (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (n : ℕ)
    (R : Kind ι) (hR : R = lost ∨ R = pooled) :
    (∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → worst R b n μ ν = 0 → labelled n μ ν = 0) ↔
      n < degree (Fintype.card ι) b :=
  _root_.ChangingBlocks.linear_threshold b hb hm n R hR

/-- For n < d(m, b) the labelled probabilities are fixed linear combinations of the
probabilities of the reports, for lost labels and for pooled blocks. -/
theorem linear_inverse (b : ℕ) (hb : 2 ≤ b) (n : ℕ)
    (hn : n < degree (Fintype.card ι) b) (R : Kind ι) (hR : R = lost ∨ R = pooled) :
    ∃ A : (Fin n → ι) → Finset ι → (Fin n → ι) → ℝ, ∀ x : Fin n → ι, ∀ μ : Measure (ι → ℝ),
      isLaw μ → ∫ p, chance kept ∅ x p ∂μ =
        ∑ B ∈ Finset.univ.powersetCard b, ∑ y : Fin n → ι, A x B y * ∫ p, chance R B y p ∂μ :=
  _root_.ChangingBlocks.linear_inverse b hb n hn R hR

/-- For lost labels and n < d(m, b) the distance of labelled reports is at most the number of
blocks divided by the least number of ties, times the largest distance over the blocks. -/
theorem lost_constant (b : ℕ) (hb : 2 ≤ b) (n : ℕ)
    (hn : n < degree (Fintype.card ι) b) :
    0 < leastTies ι b n ∧ ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν →
      labelled n μ ν ≤ (Fintype.card ι).choose b / leastTies ι b n * worst lost b n μ ν :=
  _root_.ChangingBlocks.lost_constant b hb n hn

/-- For n ≤ m-b trials the number of blocks of the m slots divided by the number of blocks of
m-n slots works, for lost labels and for pooled blocks. -/
theorem few_trials_constant (b n : ℕ) (hm : b ≤ Fintype.card ι) (hn : n ≤ Fintype.card ι - b)
    (R : Kind ι) (hR : R = lost ∨ R = pooled) (μ ν : Measure (ι → ℝ)) (hμ : isLaw μ)
    (hν : isLaw ν) :
    labelled n μ ν ≤ (Fintype.card ι).choose b / (Fintype.card ι - n).choose b *
      worst R b n μ ν :=
  _root_.ChangingBlocks.few_trials_constant b n hm hn R hR μ ν hμ hν

end FiniteMath.Verification.ChangingBlocksLinear
