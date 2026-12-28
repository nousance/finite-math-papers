module

public import Review.BlocksFitProof.Main
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

/-!
# Estimating a mixture from N groups for every block

The slots are the elements of a finite type. A group draws one vector p of slot
probabilities, its type, at random and makes n independent trials. For a block B of b slots
the report gives the counts of the slots outside B and, inside B, either the counts without
their labels or only their total. We observe the reports of N independent groups for every
block of b slots. The least worst mean Wasserstein error over the mixtures of at most h
types has order N^(-1/(2(2h-1))), and one estimator attains it for all h below the
threshold.
-/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace FiniteMath.Verification.ChangingBlocksSampling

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

/-- The Wasserstein distance: the least mean distance over all couplings, where the distance of
two vectors is the largest difference of their entries. -/
def wasserstein (μ ν : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ⨅ (π : Measure ((ι → ℝ) × (ι → ℝ))) (_ : π.map Prod.fst = μ ∧ π.map Prod.snd = ν),
    ∫⁻ z, edist z.1 z.2 ∂π

/-! ## Estimators -/

/-- The results of the trials of N groups for every block of b slots. The groups for the block B
are `d B 0, ..., d B (N-1)`, and `d B j t` is the slot of trial t of group j. -/
abbrev Data (ι : Type*) (b n N : ℕ) := {B : Finset ι // B.card = b} → Fin N → Fin n → ι

/-- Probability of the results d when the groups are independent and draw their types from
the law μ. -/
def dataChance (μ : Measure (ι → ℝ)) {b n N : ℕ} (d : Data ι b n N) : ℝ :=
  ∏ B, ∏ j, ∫ p, ∏ t, p (d B j t) ∂μ

/-- An estimator assigns a law to the data. It may use only the reports: data whose reports look
the same give the same law. -/
def estimator (R : Kind ι) {b n N : ℕ} (T : Data ι b n N → Measure (ι → ℝ)) : Prop :=
  (∀ d, isLaw (T d)) ∧ ∀ d e, (∀ B j, R B.1 n (d B j) (e B j)) → T d = T e

/-- The mean Wasserstein distance of the estimate and the law μ, when the groups come from μ. -/
def error {b n N : ℕ} (T : Data ι b n N → Measure (ι → ℝ)) (μ : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ∑ d, ENNReal.ofReal (dataChance μ d) * wasserstein (T d) μ

/-! ## Results -/

/-- Let 2h be less than F(m, b) and n ≥ 2h-1. For every N ≥ 1 there is an estimator with mean
error at most C N^(-1/(2(2h-1))) for all mixtures of at most h types, and for every estimator
there is such a mixture with mean error at least c N^(-1/(2(2h-1))). The constants C and c > 0
depend only on m, b, h and n. -/
theorem known_number (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) (h : ℕ) (h0 : 1 ≤ h)
    (hh : 2 * h < bound m b) (n : ℕ) (hn : 2*h-1 ≤ n) :
    ∃ C c : ℝ, 0 < c ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ N, 1 ≤ N →
      (∃ T : Data (Fin m) b n N → Measure (Fin m → ℝ), estimator R T ∧
        ∀ μ, isLaw μ → atMost h μ →
          error T μ ≤ ENNReal.ofReal (C * (N:ℝ)^(-(1/((2*(2*h-1) : ℕ):ℝ))))) ∧
      ∀ T : Data (Fin m) b n N → Measure (Fin m → ℝ), estimator R T →
        ∃ μ, isLaw μ ∧ atMost h μ ∧
          ENNReal.ofReal (c * (N:ℝ)^(-(1/((2*(2*h-1) : ℕ):ℝ)))) ≤ error T μ :=
  _root_.ChangingBlocks.Fit.known m b hb hm h h0 hh n hn

/-- One estimator that does not know h: for every N ≥ 1 its mean error is at most
C N^(-1/(4h-2)) for all mixtures of at most h types, for every h from 1 to
min(⌊(n+1)/2⌋, F(m, b)/2 - 1) at the same time. The constant C depends only on m, b
and n. -/
theorem unknown_number (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ N, 1 ≤ N →
      ∃ T : Data (Fin m) b n N → Measure (Fin m → ℝ), estimator R T ∧
        ∀ h, 1 ≤ h → h ≤ min ((n+1)/2) (bound m b / 2 - 1) → ∀ μ, isLaw μ → atMost h μ →
          error T μ ≤ ENNReal.ofReal (C * (N:ℝ)^(-(1/((4*h-2 : ℕ):ℝ)))) :=
  _root_.ChangingBlocks.Fit.unknown m b hb hm n hn

end FiniteMath.Verification.ChangingBlocksSampling
