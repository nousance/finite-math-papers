module

public import Review.BlocksDesignProof.Main
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

/-!
# How the error depends on the size and the number of the groups

The slots are the elements of a finite type. A group draws one vector p of slot
probabilities, its type, at random and makes n independent trials. For a block B of b slots
the report gives the counts of the slots outside B and, inside B, either the counts without
their labels or only their total. We compare N groups for every block with N groups in total
whose blocks are drawn at random. The least worst mean Wasserstein error over the mixtures
of at most h types is determined up to constant factors that do not depend on n and N.
-/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace FiniteMath.Verification.ChangingBlocksRisk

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

/-- Probability that the slots i and j are both in the block. -/
def hidden {b : ℕ} (w : Blk ι b → ℝ) (i j : ι) : ℝ := ∑ B with i ∈ B.1 ∧ j ∈ B.1, w B

/-- The largest probability that two different slots are both in the block. -/
def together {b : ℕ} (w : Blk ι b → ℝ) : ℝ := ⨆ p : {p : ι × ι // p.1 ≠ p.2}, hidden w p.1.1 p.1.2

/-! ## Results -/

/-- The order (nN)^(-1/2) for h = 1 and N^(-1/2) + n^(-1/2) N^(-1/(4h-2)) for h ≥ 2. -/
def rate (h n N : ℕ) : ℝ :=
  if h = 1 then ((n:ℝ) * N)^(-(1/2:ℝ))
  else (N:ℝ)^(-(1/2:ℝ)) + (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/((4*h-2 : ℕ):ℝ)))

/-- The same order with the additional term ρ^N for h = 1. -/
def rateDrawn (ρ : ℝ) (h n N : ℕ) : ℝ := if h = 1 then rate h n N + ρ^N else rate h n N

/-- N groups of size n ≥ 2h-1 for every block, with 2h < F(m, b): the least worst mean error is
between two positive constant multiples of the rate. The constants depend only on m, b
and h. -/
theorem order_balanced (m b h : ℕ) (hb : 2 ≤ b) (hm : b < m) (h0 : 1 ≤ h) (hh : 2*h < bound m b) :
    ∃ a C : ℝ, 0 < a ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled →
      ∀ n N : ℕ, 2*h-1 ≤ n → 1 ≤ N →
        ENNReal.ofReal (a * rate h n N) ≤ risk R b h n N ∧
          risk R b h n N ≤ ENNReal.ofReal (C * rate h n N) :=
  _root_.ChangingBlocks.Design.order_balanced m b h hb hm h0 hh

/-- One estimator attains the rate for every admissible h at the same time. The constant C h
depends only on m, b and h. -/
theorem one_balanced (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) : ∃ C : ℕ → ℝ,
    ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ n N : ℕ, 1 ≤ n → 1 ≤ N →
      ∃ T : Data (Fin m) b n N → Measure (Fin m → ℝ), estimator R T ∧
        ∀ h, 1 ≤ h → 2*h < bound m b → 2*h-1 ≤ n → ∀ μ, isLaw μ → atMost h μ →
          error T μ ≤ ENNReal.ofReal (C h * rate h n N) :=
  _root_.ChangingBlocks.Design.one_balanced m b hb hm

/-- N groups in total with independent random blocks: the order is the same for h ≥ 2, and for
h = 1 it has the additional term ρ^N, where ρ is the largest probability that two slots
are hidden together. The constants depend only on m, b, h and the probabilities w of the
blocks. -/
theorem order_drawn (m b h : ℕ) (hb : 2 ≤ b) (hm : b < m) (h0 : 1 ≤ h) (hh : 2*h < bound m b)
    (w : Blk (Fin m) b → ℝ) (hw : weights w) :
    ∃ a C : ℝ, 0 < a ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled →
      ∀ n N : ℕ, 2*h-1 ≤ n → 1 ≤ N →
        ENNReal.ofReal (a * rateDrawn (together w) h n N) ≤ riskDrawn R w h n N ∧
          riskDrawn R w h n N ≤ ENNReal.ofReal (C * rateDrawn (together w) h n N) :=
  _root_.ChangingBlocks.Design.order_drawn m b h hb hm h0 hh w hw

/-- For random blocks too one estimator attains the rate for every admissible h at the same
time. -/
theorem one_drawn (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) (w : Blk (Fin m) b → ℝ) (hw : weights w) :
    ∃ C : ℕ → ℝ, ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ n N : ℕ, 1 ≤ n → 1 ≤ N →
      ∃ T : Drawn (Fin m) b n N → Measure (Fin m → ℝ), drawnEstimator R T ∧
        ∀ h, 1 ≤ h → 2*h < bound m b → 2*h-1 ≤ n → ∀ μ, isLaw μ → atMost h μ →
          drawnError w T μ ≤ ENNReal.ofReal (C h * rateDrawn (together w) h n N) :=
  _root_.ChangingBlocks.Design.one_drawn m b hb hm w hw

end FiniteMath.Verification.ChangingBlocksRisk
