module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Review.BlocksTransferProof.Main

@[expose] public section

/-!
# The distance of two mixtures from the distances of their projections

A type is a vector p of probabilities on the slots, the elements of a finite type. For a
block B of b slots the projection of p keeps the entries outside B and the sum of the entries
inside B. Two laws on few types are close if their images under all these projections are
close, with an explicit constant.
-/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace FiniteMath.Verification.ChangingBlocksTransfer

variable {ι : Type*} [Fintype ι]

/-- The vectors of slot probabilities. -/
def simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- A law is a probability measure on the vectors of slot probabilities. -/
def isLaw (μ : Measure (ι → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ p ∂μ, p ∈ simplex ι

/-- The number F(m, b). The numbers (m+j)/(b-1), rounded down, for j < b-1 are the
parts of m when it is split into b-1 whole numbers as equally as possible, and
F(m, b) is the product of their factorials. -/
def bound (m b : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (b-1), ((m+j)/(b-1)).factorial

/-- The Wasserstein distance: the least mean distance over all couplings. For vectors the
distance is the largest difference of their entries. -/
def wasserstein {X : Type*} [MeasurableSpace X] [EDist X] (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × X)) (_ : π.map Prod.fst = μ ∧ π.map Prod.snd = ν), ∫⁻ z, edist z.1 z.2 ∂π

/-- The entries outside B, followed by the sum inside. -/
def project (B : Finset ι) (p : ι → ℝ) : Option {i // i ∉ B} → ℝ
  | some i => p i
  | none => ∑ i ∈ B, p i

/-- If two laws have at most s < F(m, b) points of support between them, their Wasserstein
distance is at most 3 s(s-1) s! (m s)! times the largest one of their projections. -/
theorem finite_transfer (b : ℕ) (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) (s : ℕ)
    (hs : s < bound (Fintype.card ι) b) (μ ν : Measure (ι → ℝ)) (hμ : isLaw μ) (hν : isLaw ν)
    (support : ∃ Z : Finset (ι → ℝ), Z.card ≤ s ∧ (∀ᵐ p ∂μ, p ∈ Z) ∧ ∀ᵐ p ∂ν, p ∈ Z) :
    wasserstein μ ν ≤
      ((3 * s * (s-1) * s.factorial * (Fintype.card ι * s).factorial : ℕ) : ℝ≥0∞) *
        ⨆ B : {B : Finset ι // B.card = b},
          wasserstein (μ.map (project B.1)) (ν.map (project B.1)) := by
  have key : ∀ (B : Finset ι), project B = ChangingBlocks.Transfer.project B := fun B => by
    funext p o
    cases o <;> rfl
  simp only [key]
  exact ChangingBlocks.Transfer.transfer_bound hb hm hs hμ hν support

end FiniteMath.Verification.ChangingBlocksTransfer
