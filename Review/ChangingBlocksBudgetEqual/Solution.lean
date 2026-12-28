module

public import Review.BlocksBudgetProof.Equal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

/-!
# A budget of T trials spent on groups of one size

The slots are the elements of a finite type. A group draws one vector p of slot
probabilities, its type, at random and makes n independent trials. For a block B of b slots
the report gives the counts of the slots outside B and, inside B, either the counts without
their labels or only their total. All groups have the same size n. At most T trials are
allowed in total. They are spread evenly over the blocks, or each group draws its block at
random. The order of the least worst mean Wasserstein error over the mixtures of at most h
types is T^(-1/2) for h = 1 and T^(-(2h-1)/(8h-6)) for h ≥ 2.
-/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace FiniteMath.Verification.ChangingBlocksBudgetEqual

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

/-- The least worst mean error for N groups of size n for every block, over all mixtures of at
most h types. -/
def risk (R : Kind ι) (b h n N : ℕ) : ℝ≥0∞ :=
  ⨅ (T : Data ι b n N → Measure (ι → ℝ)) (_ : estimator R T),
    ⨆ (μ : Measure (ι → ℝ)) (_ : isLaw μ ∧ atMost h μ), error T μ

/-! ## Random blocks -/

/-- The blocks of b slots. -/
abbrev Blk (ι : Type*) (b : ℕ) := {B : Finset ι // B.card = b}

/-- N groups with their blocks and the results of their trials. -/
abbrev Drawn (ι : Type*) (b n N : ℕ) := Fin N → Blk ι b × (Fin n → ι)

/-- Positive probabilities of the blocks. -/
def weights {b : ℕ} (w : Blk ι b → ℝ) : Prop := (∀ B, 0 < w B) ∧ ∑ B, w B = 1

/-- Probability of the blocks and results d when each group draws its block with the
probabilities w, independently of its type and its trials. -/
def drawnChance {b : ℕ} (w : Blk ι b → ℝ) (μ : Measure (ι → ℝ)) {n N : ℕ} (d : Drawn ι b n N) : ℝ :=
  ∏ j, (w (d j).1 * ∫ p, ∏ t, p ((d j).2 t) ∂μ)

/-- An estimator for random blocks may use only the blocks and the reports. -/
def drawnEstimator (R : Kind ι) {b n N : ℕ} (T : Drawn ι b n N → Measure (ι → ℝ)) : Prop :=
  (∀ d, isLaw (T d)) ∧ ∀ d e, (∀ j, (d j).1 = (e j).1 ∧ R (d j).1.1 n (d j).2 (e j).2) → T d = T e

/-- The mean Wasserstein distance of the estimate and the law μ for random blocks. -/
def drawnError {b : ℕ} (w : Blk ι b → ℝ) {n N : ℕ} (T : Drawn ι b n N → Measure (ι → ℝ))
    (μ : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ∑ d, ENNReal.ofReal (drawnChance w μ d) * wasserstein (T d) μ

/-- The least worst mean error for N groups of size n in total with random blocks. -/
def riskDrawn (R : Kind ι) {b : ℕ} (w : Blk ι b → ℝ) (h n N : ℕ) : ℝ≥0∞ :=
  ⨅ (T : Drawn ι b n N → Measure (ι → ℝ)) (_ : drawnEstimator R T),
    ⨆ (μ : Measure (ι → ℝ)) (_ : isLaw μ ∧ atMost h μ), drawnError w T μ

/-! ## The budget -/

/-- The least risk when every block gets N groups of size n and the number of all trials is at most
T. The design (n, N) may depend on h and T. Designs without any group are allowed, since T
may be smaller than the number of blocks. -/
def riskEqual (R : Kind ι) (b h T : ℕ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (N : ℕ) (_ : (Fintype.card ι).choose b * (n*N) ≤ T), risk R b h n N

/-- The least risk for N groups of size n with random blocks and at most T trials. -/
def riskDrawnEqual (R : Kind ι) {b : ℕ} (w : Blk ι b → ℝ) (h T : ℕ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (N : ℕ) (_ : n*N ≤ T), riskDrawn R w h n N

/-! ## Results -/

/-- T^(-1/2) for h = 1 and T^(-(2h-1)/(8h-6)) for h ≥ 2. -/
def rateEqual (h T : ℕ) : ℝ :=
  if h = 1 then (T:ℝ)^(-(1/2:ℝ)) else (T:ℝ)^(-(((2*h-1 : ℕ):ℝ)/((8*h-6 : ℕ):ℝ)))

/-- Groups spread evenly over the blocks, with 2h < F(m, b): the least risk is between two positive
constant multiples of the rate for every budget T ≥ 1. The constants depend only on m, b
and h. -/
theorem equal_balanced (m b h : ℕ) (hb : 2 ≤ b) (hm : b < m) (h0 : 1 ≤ h) (hh : 2*h < bound m b) :
    ∃ a C : ℝ, 0 < a ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ T : ℕ, 1 ≤ T →
      ENNReal.ofReal (a * rateEqual h T) ≤ riskEqual R b h T ∧
        riskEqual R b h T ≤ ENNReal.ofReal (C * rateEqual h T) :=
  _root_.ChangingBlocks.Budget.equal_balanced m b h hb hm h0 hh

/-- The same for independent random blocks. The constants depend only on m, b, h and the
probabilities w of the blocks. -/
theorem equal_drawn (m b h : ℕ) (hb : 2 ≤ b) (hm : b < m) (h0 : 1 ≤ h) (hh : 2*h < bound m b)
    (w : Blk (Fin m) b → ℝ) (hw : weights w) :
    ∃ a C : ℝ, 0 < a ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ T : ℕ, 1 ≤ T →
      ENNReal.ofReal (a * rateEqual h T) ≤ riskDrawnEqual R w h T ∧
        riskDrawnEqual R w h T ≤ ENNReal.ofReal (C * rateEqual h T) :=
  _root_.ChangingBlocks.Budget.equal_drawn m b h hb hm h0 hh w hw

end FiniteMath.Verification.ChangingBlocksBudgetEqual
