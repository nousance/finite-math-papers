module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Review.BlocksErrorProof.Main

@[expose] public section

/-!
# How much smaller report distances are when a changing block loses its labels

The slots are the elements of a finite type. A group draws one vector p of slot
probabilities, its type, at random and makes n independent trials. For a block B of b slots
the report gives the counts of the slots outside B and, inside B, either the counts without
their labels or only their total. We compare two laws of types by the total variation
distance of their reports, with all labels kept and for the worst block.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Verification.ChangingBlocksError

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

/-! ## Constants -/

/-- The constant m^r (8r+1)^(7r²) at the first size r. -/
def firstConstant (m r : ℕ) : ℝ := (m:ℝ) ^ r * (8 * (r:ℝ) + 1) ^ (7*r^2)

/-- The factor from size r = 2h-1 to size n for two mixtures. -/
def growthTwo (h n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2*h-1), 2 ^ j * (n.choose j : ℝ) + 2 ^ (2*h-1) * n.choose (2*h-1)

/-- The factor from size r = 2h to size n for a mixture and any law. -/
def growthAny (m h n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2*h), 2 ^ j * (n.choose j : ℝ) + (2 * (m:ℝ)) ^ h * n.choose (2*h)

/-! ## Results -/

/-- Below the bound on the number of types, the distance with all labels is at most a
constant times the largest distance over the blocks. The constant C depends only on the
slots, b, h and n. It serves two mixtures of at most h types from size 2h-1 on and a mixture
of at most h types against any law from size 2h on, for lost labels and for pooled blocks. -/
theorem comparison (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (h : ℕ) (h0 : 1 ≤ h)
    (hh : 2 * h < bound (Fintype.card ι) b) (n : ℕ) :
    ∃ C : ℝ,
      (2*h-1 ≤ n → ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
        labelled n μ ν ≤ C * worst lost b n μ ν ∧ labelled n μ ν ≤ C * worst pooled b n μ ν) ∧
      (2*h ≤ n → ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ →
        labelled n μ ν ≤ C * worst lost b n μ ν ∧ labelled n μ ν ≤ C * worst pooled b n μ ν) :=
  _root_.ChangingBlocks.comparison b hb hm h h0 hh n

/-- Two mixtures of at most h types: the constant at size r = 2h-1, and the passage from
any constant that is valid there to every larger size n. -/
theorem explicit_mixtures (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (h : ℕ) (h0 : 1 ≤ h)
    (hh : 2 * h < bound (Fintype.card ι) b) :
    (∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
      labelled (2*h-1) μ ν ≤ firstConstant (Fintype.card ι) (2*h-1) * worst lost b (2*h-1) μ ν ∧
      labelled (2*h-1) μ ν ≤ firstConstant (Fintype.card ι) (2*h-1) * worst pooled b (2*h-1) μ ν) ∧
    ∀ R : Kind ι, R = lost ∨ R = pooled → ∀ C : ℝ,
      (∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
        labelled (2*h-1) μ ν ≤ C * worst R b (2*h-1) μ ν) →
      ∀ n, 2*h-1 < n → ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
        labelled n μ ν ≤ C * growthTwo h n * worst R b n μ ν :=
  _root_.ChangingBlocks.explicit_mixtures b hb hm h h0 hh

/-- A mixture of at most h types and any law: the constant at size r = 2h, and the passage
from any constant that is valid there to every larger size n. -/
theorem explicit_laws (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (h : ℕ) (h0 : 1 ≤ h)
    (hh : 2 * h < bound (Fintype.card ι) b) :
    (∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ →
      labelled (2*h) μ ν ≤ firstConstant (Fintype.card ι) (2*h) * worst lost b (2*h) μ ν ∧
      labelled (2*h) μ ν ≤ firstConstant (Fintype.card ι) (2*h) * worst pooled b (2*h) μ ν) ∧
    ∀ R : Kind ι, R = lost ∨ R = pooled → ∀ C : ℝ,
      (∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ →
        labelled (2*h) μ ν ≤ C * worst R b (2*h) μ ν) →
      ∀ n, 2*h < n → ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ →
        labelled n μ ν ≤ C * growthAny (Fintype.card ι) h n * worst R b n μ ν :=
  _root_.ChangingBlocks.explicit_laws b hb hm h h0 hh

/-- A bound for groups of every size n against any law, with the power 1/n of the largest
distance over the blocks. So equal incomplete reports of size n force equal labelled reports
of size n. -/
theorem fractional (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (h : ℕ)
    (hh : 2 * h < bound (Fintype.card ι) b) (n : ℕ) (hn : 1 ≤ n) (R : Kind ι)
    (hR : R = lost ∨ R = pooled) (μ ν : Measure (ι → ℝ)) (hμ : isLaw μ) (hν : isLaw ν)
    (aμ : atMost h μ) :
    labelled n μ ν ≤ (Fintype.card ι : ℝ) ^ n / 2 * (8 * (n:ℝ) + 1) ^ (4*n^2) *
      (3 * worst R b n μ ν / 2) ^ ((1:ℝ) / n) ∧
    (worst R b n μ ν = 0 → labelled n μ ν = 0) :=
  _root_.ChangingBlocks.fractional b hb hm h hh n hn R hR μ ν hμ hν aμ

end FiniteMath.Verification.ChangingBlocksError
