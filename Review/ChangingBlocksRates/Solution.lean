module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Review.BlocksRatesProof.Main

@[expose] public section

/-!
# The distance of two mixtures from the distance of their reports

The slots are the elements of a finite type. A group draws one vector p of slot
probabilities, its type, at random and makes n independent trials. For a block B of b slots
the report gives the counts of the slots outside B and, inside B, either the counts without
their labels or only their total. If the reports of two mixtures of at most h types have
total variation distance at most ε for every block, the mixtures have Wasserstein distance
at most of order ε^(1/(2h-1)), and at most of order ε^(1/(2h)) if one of them is any law.
Neither exponent can be improved.
-/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace FiniteMath.Verification.ChangingBlocksRates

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

/-- The Wasserstein distance: the least mean distance over all couplings, where the distance of
two vectors is the largest difference of their entries. -/
def wasserstein (μ ν : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ⨅ (π : Measure ((ι → ℝ) × (ι → ℝ))) (_ : π.map Prod.fst = μ ∧ π.map Prod.snd = ν),
    ∫⁻ z, edist z.1 z.2 ∂π

/-! ## Results -/

/-- Let 2h be less than F(m, b). For n ≥ 2h-1 two mixtures of at most h types have Wasserstein
distance at most C ε^(1/(2h-1)), where ε is the largest distance of the reports over the
blocks. The constant C depends only on m, b and h. -/
theorem rates_two (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) (h : ℕ) (h0 : 1 ≤ h)
    (hh : 2 * h < bound m b) : ∃ C : ℝ, ∀ R : Kind (Fin m), R = lost ∨ R = pooled →
      ∀ n, 2*h-1 ≤ n → ∀ μ ν : Measure (Fin m → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
        wasserstein μ ν ≤ ENNReal.ofReal (C * worst R b n μ ν ^ (1/((2*h-1 : ℕ):ℝ))) :=
  _root_.ChangingBlocks.Rates.rates_two m b hb hm h h0 hh

/-- For n ≥ 2h a mixture of at most h types and any law have Wasserstein distance at most
C ε^(1/(2h)). The constant C depends only on m, b and h. -/
theorem rates_any (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) (h : ℕ) (h0 : 1 ≤ h)
    (hh : 2 * h < bound m b) : ∃ C : ℝ, ∀ R : Kind (Fin m), R = lost ∨ R = pooled →
      ∀ n, 2*h ≤ n → ∀ μ ν : Measure (Fin m → ℝ), isLaw μ → isLaw ν → atMost h μ →
        wasserstein μ ν ≤ ENNReal.ofReal (C * worst R b n μ ν ^ (1/((2*h : ℕ):ℝ))) :=
  _root_.ChangingBlocks.Rates.rates_any m b hb hm h h0 hh

/-- For every n both exponents are best possible: for every 0 < ε ≤ 1 there are two mixtures of
at most h types with report distance at most ε and Wasserstein distance at least
c ε^(1/(2h-1)), and a mixture of at most h types and another law with report distance at most
ε and Wasserstein distance at least c ε^(1/(2h)). The constant c > 0 depends only on m, b, h
and n. -/
theorem rates_sharp (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) (h : ℕ) (h0 : 1 ≤ h) (n : ℕ)
    (hn : 1 ≤ n) : ∃ c : ℝ, 0 < c ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (∃ μ ν : Measure (Fin m → ℝ), isLaw μ ∧ isLaw ν ∧ atMost h μ ∧ atMost h ν ∧
          worst R b n μ ν ≤ ε ∧ ENNReal.ofReal (c * ε ^ (1/((2*h-1 : ℕ):ℝ))) ≤ wasserstein μ ν) ∧
        ∃ μ ν : Measure (Fin m → ℝ), isLaw μ ∧ isLaw ν ∧ atMost h μ ∧ atMost (h+1) ν ∧
          worst R b n μ ν ≤ ε ∧ ENNReal.ofReal (c * ε ^ (1/((2*h : ℕ):ℝ))) ≤ wasserstein μ ν :=
  _root_.ChangingBlocks.Rates.rates_sharp m b hb hm h h0 n hn

end FiniteMath.Verification.ChangingBlocksRates
