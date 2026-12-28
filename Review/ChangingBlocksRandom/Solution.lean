module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Review.BlocksRandomProof.Main

@[expose] public section

/-!
# Types chosen at random are identified by reports with changing blocks

The slots are the elements of a finite type. A group draws one vector p of slot
probabilities, its type, at random and makes n independent trials. A block B of b slots
is drawn too, independently of the type and of the trials. The report gives B, the counts
of the slots outside B and, inside B, either the counts without their labels or only their
total. Here the types of the mixture are themselves drawn at random, from densities.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Verification.ChangingBlocksRandom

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

/-- The block is drawn at random: w B is the probability of B, and the blocks that
occur are exactly those in O. -/
def isDraw (O : Set (Finset ι)) (w : Finset ι → ℝ) : Prop :=
  (∀ B, 0 ≤ w B) ∧ ∑ B, w B = 1 ∧ ∀ B, 0 < w B ↔ B ∈ O

/-- All blocks of b slots. -/
def allBlocks (ι : Type*) (b : ℕ) : Set (Finset ι) := {B | B.card = b}

/-! ## Laws -/

/-- A law is a probability measure on the vectors of slot probabilities. -/
def isLaw (μ : Measure (ι → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ p ∂μ, p ∈ simplex ι

/-- Probability that a group reports the block B and the counts of x. -/
def report (R : Kind ι) (w : Finset ι → ℝ) (μ : Measure (ι → ℝ)) (B : Finset ι)
    {n : ℕ} (x : Fin n → ι) : ℝ :=
  w B * ∫ p, chance R B x p ∂μ

/-- The two laws give every report of a group of n trials the same probability. -/
def sameReports (R : Kind ι) (w : Finset ι → ℝ) (n : ℕ) (μ ν : Measure (ι → ℝ)) : Prop :=
  ∀ (B : Finset ι) (x : Fin n → ι), report R w μ B x = report R w ν B x

/-- The law has a density on the simplex: whichever slot is left out, the joint law of the other
slot probabilities is absolutely continuous for Lebesgue measure. -/
def hasDensity (ρ : Measure (ι → ℝ)) : Prop :=
  ∀ i₀ : ι, (ρ.map fun p (i : {i // i ≠ i₀}) => p i.1) ≪ volume

/-! ## Result -/

/-- Draw h types independently from laws with densities on the simplex. With probability one,
groups of size 2h tell every mixture of these types apart from every other law, with labels
lost and with pooled blocks. The weights of the mixture may depend on the types. -/
theorem random_types (b h : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (w : Finset ι → ℝ)
    (hw : isDraw (allBlocks ι b) w) (ρ : Fin h → Measure (ι → ℝ)) (hρ : ∀ j, isLaw (ρ j))
    (dens : ∀ j, hasDensity (ρ j)) :
    ∀ᵐ p ∂Measure.pi ρ, ∀ R : Kind ι, R = lost ∨ R = pooled →
      ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → (∀ᵐ q ∂μ, ∃ j, q = p j) →
        sameReports R w (2*h) μ ν → μ = ν :=
  _root_.ChangingBlocks.random_types b h hb hm w hw ρ hρ dens

end FiniteMath.Verification.ChangingBlocksRandom
