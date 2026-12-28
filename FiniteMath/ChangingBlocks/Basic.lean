module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

/-!
# Reports whose lost block changes from group to group: definitions

The slots are the elements of a finite type. A group draws one vector p of slot
probabilities, its type, at random and makes n independent trials. A block B of b slots
is drawn too, independently of the type and of the trials. The report gives B and the
counts of the slots outside B. If the labels of B are lost, it also gives the counts
inside B without saying which slot had which count. If B is pooled, it gives only
their total.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace ChangingBlocks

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

/-- The blocks of b slots that contain the slot i. -/
def blocksThrough (i : ι) (b : ℕ) : Set (Finset ι) := {B | B.card = b ∧ i ∈ B}

/-! ## Mixtures -/

/-- A law is a probability measure on the vectors of slot probabilities. -/
def isLaw (μ : Measure (ι → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ p ∂μ, p ∈ simplex ι

/-- The law is a mixture of at most h types. -/
def atMost (h : ℕ) (μ : Measure (ι → ℝ)) : Prop :=
  ∃ s : Finset (ι → ℝ), s.card ≤ h ∧ ∀ᵐ p ∂μ, p ∈ s

/-- Probability that a group reports the block B and the counts of x. -/
def report (R : Kind ι) (w : Finset ι → ℝ) (μ : Measure (ι → ℝ)) (B : Finset ι)
    {n : ℕ} (x : Fin n → ι) : ℝ :=
  w B * ∫ p, chance R B x p ∂μ

/-- The two laws give every report of a group of n trials the same probability. -/
def sameReports (R : Kind ι) (w : Finset ι → ℝ) (n : ℕ) (μ ν : Measure (ι → ℝ)) : Prop :=
  ∀ (B : Finset ι) (x : Fin n → ι), report R w μ B x = report R w ν B x

/-- Groups of n trials tell any two different mixtures of at most h types apart. -/
def tellMixtures (R : Kind ι) (w : Finset ι → ℝ) (n h : ℕ) : Prop :=
  ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
    sameReports R w n μ ν → μ = ν

/-- Groups of n trials tell every mixture of at most h types apart from every other law. -/
def tellLaws (R : Kind ι) (w : Finset ι → ℝ) (n h : ℕ) : Prop :=
  ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ →
    sameReports R w n μ ν → μ = ν

/-! ## The bound -/

/-- The number F(m, b). The numbers (m+j)/(b-1), rounded down, for j < b-1 are the
parts of m when it is split into b-1 whole numbers as equally as possible, and
F(m, b) is the product of their factorials. -/
def bound (m b : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (b-1), ((m+j)/(b-1)).factorial

/-! ## Finite sets of points -/

/-- Every point of Z has, for every block in O, a point of P that agrees with it
outside the block. -/
def meets (O : Set (Finset ι)) (Z P : Finset (ι → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ B ∈ O, ∃ p ∈ P, ∀ i ∉ B, p i = z i

/-- Every point of Z has, for every block in O, another point of Z that agrees with it
outside the block. -/
def paired (O : Set (Finset ι)) (Z : Finset (ι → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ B ∈ O, ∃ y ∈ Z, y ≠ z ∧ ∀ i ∉ B, y i = z i

end ChangingBlocks
