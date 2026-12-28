module

public import Review.BlocksBudgetProof.Ends
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

/-!
# A budget of T trials spent on groups of several sizes

The slots are the elements of a finite type. A group draws one vector p of slot
probabilities, its type, at random and makes a fixed number of independent trials. For a block
B of b slots the report gives the counts of the slots outside B and, inside B, either the counts
without their labels or only their total. The sizes of the groups may differ and are chosen
before sampling. Their sum is at most T. Every block gets groups of the same sizes, or each
group draws its block at random. The order of the least worst mean Wasserstein error over the
mixtures of at most h types is T^(-1/2) for h ≤ 2 and √(log(2T)/T) for h ≥ 3.
-/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace FiniteMath.Verification.ChangingBlocksBudget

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

/-! ## Groups spread evenly over the blocks -/

/-- The blocks of b slots. -/
abbrev Blk (ι : Type*) (b : ℕ) := {B : Finset ι // B.card = b}

/-- The results of the trials when every block of b slots gets k groups with the sizes
`l 0, ..., l (k-1)`. The slot of trial t of group i for the block B is `d B i t`. -/
abbrev Data (ι : Type*) (b : ℕ) {k : ℕ} (l : Fin k → ℕ) := Blk ι b → ∀ i, Fin (l i) → ι

/-- Probability of the results d when the groups are independent and draw their types from
the law μ. -/
def dataChance (μ : Measure (ι → ℝ)) {b k : ℕ} {l : Fin k → ℕ} (d : Data ι b l) : ℝ :=
  ∏ B, ∏ i, ∫ p, ∏ t, p (d B i t) ∂μ

/-- An estimator assigns a law to the data. It may use only the reports: data whose reports look
the same give the same law. -/
def estimator (R : Kind ι) {b k : ℕ} {l : Fin k → ℕ} (T : Data ι b l → Measure (ι → ℝ)) : Prop :=
  (∀ d, isLaw (T d)) ∧ ∀ d e, (∀ B i, R B.1 (l i) (d B i) (e B i)) → T d = T e

/-- The mean Wasserstein distance of the estimate and the law μ, when the groups come from μ. -/
def error {b k : ℕ} {l : Fin k → ℕ} (T : Data ι b l → Measure (ι → ℝ)) (μ : Measure (ι → ℝ)) :
    ℝ≥0∞ :=
  ∑ d, ENNReal.ofReal (dataChance μ d) * wasserstein (T d) μ

/-- The least worst mean error over all mixtures of at most h types when every block gets groups
of the sizes l. -/
def risk (R : Kind ι) (b h : ℕ) {k : ℕ} (l : Fin k → ℕ) : ℝ≥0∞ :=
  ⨅ (T : Data ι b l → Measure (ι → ℝ)) (_ : estimator R T),
    ⨆ (μ : Measure (ι → ℝ)) (_ : isLaw μ ∧ atMost h μ), error T μ

/-- The least risk over all lists of positive sizes with at most T trials in total, when every
block gets groups of these sizes. The list may depend on h and T. The empty list is allowed,
since T may be smaller than the number of blocks. -/
def riskAny (R : Kind ι) (b h T : ℕ) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (l : Fin k → ℕ) (_ : (∀ i, 1 ≤ l i) ∧ (Fintype.card ι).choose b * ∑ i, l i ≤ T),
    risk R b h l

/-! ## Random blocks -/

/-- Groups of the sizes l with their blocks and the results of their trials. -/
abbrev Drawn (ι : Type*) (b : ℕ) {k : ℕ} (l : Fin k → ℕ) := ∀ i, Blk ι b × (Fin (l i) → ι)

/-- Positive probabilities of the blocks. -/
def weights {b : ℕ} (w : Blk ι b → ℝ) : Prop := (∀ B, 0 < w B) ∧ ∑ B, w B = 1

/-- Probability of the blocks and results d when each group draws its block with the
probabilities w, independently of its type and its trials. -/
def drawnChance {b : ℕ} (w : Blk ι b → ℝ) (μ : Measure (ι → ℝ)) {k : ℕ} {l : Fin k → ℕ}
    (d : Drawn ι b l) : ℝ :=
  ∏ i, (w (d i).1 * ∫ p, ∏ t, p ((d i).2 t) ∂μ)

/-- An estimator for random blocks may use only the blocks and the reports. -/
def drawnEstimator (R : Kind ι) {b k : ℕ} {l : Fin k → ℕ} (T : Drawn ι b l → Measure (ι → ℝ)) :
    Prop :=
  (∀ d, isLaw (T d)) ∧
    ∀ d e, (∀ i, (d i).1 = (e i).1 ∧ R (d i).1.1 (l i) (d i).2 (e i).2) → T d = T e

/-- The mean Wasserstein distance of the estimate and the law μ for random blocks. -/
def drawnError {b : ℕ} (w : Blk ι b → ℝ) {k : ℕ} {l : Fin k → ℕ}
    (T : Drawn ι b l → Measure (ι → ℝ)) (μ : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ∑ d, ENNReal.ofReal (drawnChance w μ d) * wasserstein (T d) μ

/-- The least worst mean error for groups of the sizes l with random blocks. -/
def riskDrawn (R : Kind ι) {b : ℕ} (w : Blk ι b → ℝ) (h : ℕ) {k : ℕ} (l : Fin k → ℕ) : ℝ≥0∞ :=
  ⨅ (T : Drawn ι b l → Measure (ι → ℝ)) (_ : drawnEstimator R T),
    ⨆ (μ : Measure (ι → ℝ)) (_ : isLaw μ ∧ atMost h μ), drawnError w T μ

/-- The least risk with random blocks over all lists of positive sizes with sum at most T. The
list may depend on h and T, but not on the blocks. -/
def riskDrawnAny (R : Kind ι) {b : ℕ} (w : Blk ι b → ℝ) (h T : ℕ) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (l : Fin k → ℕ) (_ : (∀ i, 1 ≤ l i) ∧ ∑ i, l i ≤ T), riskDrawn R w h l

/-! ## Results -/

/-- T^(-1/2) for h ≤ 2 and √(log(2T)/T) for h ≥ 3. -/
def rateAny (h T : ℕ) : ℝ := if h ≤ 2 then (T:ℝ)^(-(1/2:ℝ)) else √(Real.log (2*T)/T)

/-- Groups of several sizes spread evenly over the blocks, with 2h < F(m, b): the least risk is
between two positive constant multiples of the rate for every budget T ≥ 1. The constants depend
only on m, b and h. -/
theorem several_balanced (m b h : ℕ) (hb : 2 ≤ b) (hm : b < m) (h0 : 1 ≤ h) (hh : 2*h < bound m b) :
    ∃ a C : ℝ, 0 < a ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ T : ℕ, 1 ≤ T →
      ENNReal.ofReal (a * rateAny h T) ≤ riskAny R b h T ∧
        riskAny R b h T ≤ ENNReal.ofReal (C * rateAny h T) :=
  _root_.ChangingBlocks.Budget.several_balanced m b h hb hm h0 hh

/-- The same for independent random blocks. The constants depend only on m, b, h and the
probabilities w of the blocks. -/
theorem several_drawn (m b h : ℕ) (hb : 2 ≤ b) (hm : b < m) (h0 : 1 ≤ h) (hh : 2*h < bound m b)
    (w : Blk (Fin m) b → ℝ) (hw : weights w) :
    ∃ a C : ℝ, 0 < a ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ T : ℕ, 1 ≤ T →
      ENNReal.ofReal (a * rateAny h T) ≤ riskDrawnAny R w h T ∧
        riskDrawnAny R w h T ≤ ENNReal.ofReal (C * rateAny h T) :=
  _root_.ChangingBlocks.Budget.several_drawn m b h hb hm h0 hh w hw

end FiniteMath.Verification.ChangingBlocksBudget
