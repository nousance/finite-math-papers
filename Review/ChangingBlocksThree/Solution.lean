module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Review.BlocksThreeProof.Main

@[expose] public section

/-!
# The exact error factor for three slots, blocks of two and two trials

A group draws one vector p of probabilities of three slots, its type, at random and makes
two independent trials. For a block B of two slots the report gives the count of the slot
outside B and, inside B, either the counts without their labels or only their total. We ask
how much larger the total variation distance of two laws can be with all labels kept than
for the worst block.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Verification.ChangingBlocksThree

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

/-! ## Results -/

/-- Labels lost: the constant C works for all pairs of laws exactly when C is at least 5/3. -/
theorem sharp_lost (C : ℝ) :
    (∀ μ ν : Measure (Fin 3 → ℝ), isLaw μ → isLaw ν →
      labelled 2 μ ν ≤ C * worst lost 2 2 μ ν) ↔ 5/3 ≤ C :=
  _root_.ChangingBlocks.sharp_lost C

/-- Pooled blocks: the constant C works for all pairs of laws exactly when C is at least 5/2. -/
theorem sharp_pooled (C : ℝ) :
    (∀ μ ν : Measure (Fin 3 → ℝ), isLaw μ → isLaw ν →
      labelled 2 μ ν ≤ C * worst pooled 2 2 μ ν) ↔ 5/2 ≤ C :=
  _root_.ChangingBlocks.sharp_pooled C

end FiniteMath.Verification.ChangingBlocksThree
