module

public import Review.BlocksThroughProof.Main
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Lost labels: random types with blocks through one slot, and connected pairs

The slots are the elements of a finite type. A group draws one vector p of slot
probabilities, its type, at random and makes n independent trials. A block B of slots
is drawn too, independently of the type and of the trials. The report gives B, the
counts of the slots outside B, and the counts inside B without saying which slot had
which count. Only some of the blocks may occur: all blocks of b slots through one slot,
or a set of pairs of slots that connects all slots.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Verification.ChangingBlocksThrough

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

/-- Probability of the report of x with block B when slot i has probability p i:
the total probability of all results of the trials that look like x. -/
def chance (R : Kind ι) (B : Finset ι) {n : ℕ} (x : Fin n → ι) (p : ι → ℝ) : ℝ :=
  ∑ y : Fin n → ι with R B n x y, ∏ j, p (y j)

/-- The block is drawn at random: w B is the probability of B, and the blocks that
occur are exactly those in O. -/
def isDraw (O : Set (Finset ι)) (w : Finset ι → ℝ) : Prop :=
  (∀ B, 0 ≤ w B) ∧ ∑ B, w B = 1 ∧ ∀ B, 0 < w B ↔ B ∈ O

/-- The blocks of b slots that contain the slot i. -/
def blocksThrough (i : ι) (b : ℕ) : Set (Finset ι) := {B | B.card = b ∧ i ∈ B}

/-- O is a set of pairs of slots, and any two slots are joined by a chain of pairs in O. -/
def connectedPairs (O : Set (Finset ι)) : Prop :=
  (∀ B ∈ O, B.card = 2) ∧ ∀ i j, Relation.ReflTransGen (fun a c => ({a, c} : Finset ι) ∈ O) i j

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

/-- The law is a mixture of at most h types. -/
def atMost (h : ℕ) (μ : Measure (ι → ℝ)) : Prop :=
  ∃ s : Finset (ι → ℝ), s.card ≤ h ∧ ∀ᵐ p ∂μ, p ∈ s

/-- Groups of n trials tell any two different mixtures of at most h types apart. -/
def tellMixtures (R : Kind ι) (w : Finset ι → ℝ) (n h : ℕ) : Prop :=
  ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
    sameReports R w n μ ν → μ = ν

/-- Groups of n trials tell every mixture of at most h types apart from every other law. -/
def tellLaws (R : Kind ι) (w : Finset ι → ℝ) (n h : ℕ) : Prop :=
  ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ →
    sameReports R w n μ ν → μ = ν

/-- The law has a density on the simplex: whichever slot is left out, the joint law of the other
slot probabilities is absolutely continuous for Lebesgue measure. -/
def hasDensity (ρ : Measure (ι → ℝ)) : Prop :=
  ∀ i₀ : ι, (ρ.map fun p (i : {i // i ≠ i₀}) => p i.1) ≪ volume

/-! ## Results -/

/-- Draw h types independently from laws with densities on the simplex. With probability one,
groups of size 2h tell every mixture of these types apart from every other law, with labels
lost and only the blocks of b slots through one slot. The weights of the mixture may depend on
the types. -/
theorem random_through (s : ι) (b h : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι)
    (w : Finset ι → ℝ) (hw : isDraw (blocksThrough s b) w) (ρ : Fin h → Measure (ι → ℝ))
    (hρ : ∀ j, isLaw (ρ j)) (dens : ∀ j, hasDensity (ρ j)) :
    ∀ᵐ p ∂Measure.pi ρ, ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν →
      (∀ᵐ q ∂μ, ∃ j, q = p j) → sameReports lost w (2*h) μ ν → μ = ν :=
  _root_.ChangingBlocks.Through.random_through s b h hb hm w hw ρ hρ dens

/-- Labels lost in changing pairs, and only the pairs in a connected set occur. Size 2h-1 is
needed and enough for two mixtures of at most h types, and size 2h against every other law.
This holds for 2h < m!, where m is the number of slots. For more types no size is enough. -/
theorem pairs_threshold (hm : 2 < Fintype.card ι) (O : Set (Finset ι)) (hO : connectedPairs O)
    (w : Finset ι → ℝ) (hw : isDraw O w) (n h : ℕ) (hh : 0 < h) :
    (tellMixtures lost w n h ↔ 2*h < (Fintype.card ι).factorial ∧ 2*h-1 ≤ n) ∧
    (tellLaws lost w n h ↔ 2*h < (Fintype.card ι).factorial ∧ 2*h ≤ n) :=
  _root_.ChangingBlocks.Through.pairs_threshold hm O hO.1 hO.2 w hw n h hh

end FiniteMath.Verification.ChangingBlocksThrough
