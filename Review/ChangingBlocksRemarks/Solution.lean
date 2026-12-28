module

public import Review.BlocksRemarksProof.Values
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

/-!
# Remarks on changing blocks: blocks through one slot, one trial, slots that stay hidden

The slots are the elements of a finite type. A group draws one vector p of slot
probabilities, its type, at random and makes n independent trials. For a block B of b slots
the report gives the counts of the slots outside B and, inside B, either the counts without
their labels or only their total. We compare two laws of types by the total variation
distance of their reports, with all labels kept and for the worst block. For uniform random
blocks we give the probability that two slots are in every block that was drawn.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Verification.ChangingBlocksRemarks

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

/-- The largest distance over the blocks of b slots that contain the slot s. -/
def worstThrough (R : Kind ι) (s : ι) (b n : ℕ) (μ ν : Measure (ι → ℝ)) : ℝ :=
  ⨆ B : {B : Finset ι // B.card = b ∧ s ∈ B}, distance R B.1 n μ ν

/-! ## The number F(m, b) -/

/-- For blocks of two slots the number is m!. -/
theorem bound_two (m : ℕ) : bound m 2 = m.factorial :=
  _root_.ChangingBlocks.Values.bound_two m

/-- The first number of types for which no group size suffices, in small cases. -/
theorem table : bound 3 2 / 2 = 3 ∧ bound 4 2 / 2 = 12 ∧ bound 4 3 / 2 = 2 ∧ bound 5 2 / 2 = 60 ∧
    bound 5 3 / 2 = 6 ∧ bound 5 4 / 2 = 2 ∧ bound 6 3 / 2 = 18 ∧ bound 6 4 / 2 = 4 :=
  _root_.ChangingBlocks.Values.table

/-! ## Blocks through one slot -/

/-- Labels lost: the largest distance over all blocks is at most 2b+1 times the largest distance
over the blocks through one slot. -/
theorem through (s : ι) (b : ℕ) (hb : 1 ≤ b) (n : ℕ) (μ ν : Measure (ι → ℝ)) (hμ : isLaw μ)
    (hν : isLaw ν) : worst lost b n μ ν ≤ (2*b+1) * worstThrough lost s b n μ ν :=
  _root_.ChangingBlocks.Star.through hμ hν s hb n

/-- Labels lost: below the bound on the number of types, the distance with all labels is at most a
constant times the largest distance over the blocks through one slot. The constant C depends only
on the slots, b, h and n. It serves two mixtures of at most h types from size 2h-1 on and a
mixture of at most h types against any law from size 2h on. -/
theorem comparison_through (s : ι) (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (h : ℕ)
    (h0 : 1 ≤ h) (hh : 2 * h < bound (Fintype.card ι) b) (n : ℕ) :
    ∃ C : ℝ,
      (2*h-1 ≤ n → ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
        labelled n μ ν ≤ C * worstThrough lost s b n μ ν) ∧
      (2*h ≤ n → ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ →
        labelled n μ ν ≤ C * worstThrough lost s b n μ ν) :=
  _root_.ChangingBlocks.Star.comparison_through s b hb hm h h0 hh n

/-! ## One type and one trial -/

/-- For one type and one trial the constant C works for all pairs exactly when it is at least
max(1, ⌊m/2⌋/(m-b)), for lost labels and for pooled blocks. -/
theorem one_trial (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (R : Kind ι)
    (hR : R = lost ∨ R = pooled) (C : ℝ) :
    (∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost 1 μ → atMost 1 ν →
      labelled 1 μ ν ≤ C * worst R b 1 μ ν) ↔
        max 1 (((Fintype.card ι / 2 : ℕ):ℝ) / ((Fintype.card ι - b : ℕ):ℝ)) ≤ C :=
  _root_.ChangingBlocks.One.one_trial b hb hm R hR C

/-! ## Uniform random blocks -/

/-- The blocks of b slots. -/
abbrev Blk (ι : Type*) (b : ℕ) := {B : Finset ι // B.card = b}

/-- Every block of b out of m slots has the same probability. -/
def uniform (m b : ℕ) (_ : Blk (Fin m) b) : ℝ := 1 / (m.choose b : ℝ)

/-- A given set S of slots is contained in the block with probability C(b, |S|)/C(m, |S|). -/
theorem covered (m b : ℕ) (hb : b ≤ m) (S : Finset (Fin m)) :
    ∑ B with S ⊆ B.1, uniform m b B = (b.choose S.card : ℝ) / m.choose S.card :=
  _root_.ChangingBlocks.Hidden.covered hb S

/-- Two given slots are both in the block with probability b(b-1)/(m(m-1)). -/
theorem pair (m b : ℕ) (h2 : 2 ≤ b) (hb : b ≤ m) (i j : Fin m) (ij : i ≠ j) :
    ∑ B with i ∈ B.1 ∧ j ∈ B.1, uniform m b B = (b * (b-1) : ℝ) / (m * (m-1)) :=
  _root_.ChangingBlocks.Hidden.pair h2 hb ij

/-- The probability that some two slots are in all of N ≥ 1 independent blocks. -/
theorem some_pair (m b : ℕ) (hb : b ≤ m) (N : ℕ) (hN : 1 ≤ N) :
    ∑ β : Fin N → Blk (Fin m) b with ∃ i j, i ≠ j ∧ ∀ k, i ∈ (β k).1 ∧ j ∈ (β k).1,
        ∏ k, uniform m b (β k) =
      ∑ j ∈ Finset.Icc 2 b, (-1:ℝ)^j * ((j:ℝ)-1) * m.choose j *
        ((b.choose j : ℝ) / m.choose j)^N :=
  _root_.ChangingBlocks.Hidden.some_pair hb hN

end FiniteMath.Verification.ChangingBlocksRemarks
