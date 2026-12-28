module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import FiniteMath.ChangingBlocks.Bound
public import FiniteMath.ChangingBlocks.Pairs
public import FiniteMath.ChangingBlocks.Paired
public import FiniteMath.ChangingBlocks.Thresholds

@[expose] public section

/-!
# Group sizes for mixtures when the lost block changes from group to group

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
namespace FiniteMath.Review.ChangingBlocks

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

/-- The numbers in the definition of the bound add up to m and differ by at most one,
and the bound is even. -/
theorem bound_parts (m b : ℕ) (hb : 2 ≤ b) (hm : b ≤ m) :
    ∑ j ∈ Finset.range (b-1), (m+j)/(b-1) = m ∧
    (∀ i < b-1, ∀ j < b-1, (m+i)/(b-1) ≤ (m+j)/(b-1) + 1) ∧
    2 ∣ bound m b :=
  _root_.ChangingBlocks.bound_parts m b hb hm

/-- The bound for pooled blocks through one slot is smaller exactly for 2b < m+2. -/
theorem bound_compare (m b : ℕ) (hb : 2 ≤ b) (hm : b ≤ m) :
    2^(m-b+1) ≤ bound m b ∧ (2^(m-b+1) < bound m b ↔ 2*b < m+2) :=
  _root_.ChangingBlocks.bound_compare m b hb hm

/-! ## Finite sets of points -/

/-- Every point of Z has, for every block in O, a point of P that agrees with it
outside the block. -/
def meets (O : Set (Finset ι)) (Z P : Finset (ι → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ B ∈ O, ∃ p ∈ P, ∀ i ∉ B, p i = z i

/-- Every point of Z has, for every block in O, another point of Z that agrees with it
outside the block. -/
def paired (O : Set (Finset ι)) (Z : Finset (ι → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ B ∈ O, ∃ y ∈ Z, y ≠ z ∧ ∀ i ∉ B, y i = z i

/-- A nonempty paired set of points with equal sums has at least F(m, b) points. A subset
that meets all the classes of points agreeing outside a block has at least F(m, b)/2. -/
theorem paired_card (b : ℕ) (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) (Z P : Finset (ι → ℝ))
    (s : ℝ) (sums : ∀ z ∈ Z, ∑ i, z i = s) (nonempty : Z.Nonempty)
    (pairs : paired (allBlocks ι b) Z) :
    bound (Fintype.card ι) b ≤ Z.card ∧
    (P ⊆ Z → meets (allBlocks ι b) Z P → bound (Fintype.card ι) b ≤ 2 * P.card) :=
  _root_.ChangingBlocks.paired_card b hb hm Z P s sums nonempty pairs

/-- The same for the blocks through one slot, with 2^(m-b+1) in place of F(m, b). -/
theorem paired_card_through (i : ι) (b : ℕ) (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι)
    (Z P : Finset (ι → ℝ)) (s : ℝ) (sums : ∀ z ∈ Z, ∑ i, z i = s) (nonempty : Z.Nonempty)
    (pairs : paired (blocksThrough i b) Z) :
    2^(Fintype.card ι - b + 1) ≤ Z.card ∧
    (P ⊆ Z → meets (blocksThrough i b) Z P → 2^(Fintype.card ι - b + 1) ≤ 2 * P.card) :=
  _root_.ChangingBlocks.paired_card_through i b hb hm Z P s sums nonempty pairs

/-! ## The group sizes -/

/-- Labels lost, and every block of b slots occurs. Size 2h-1 is needed and enough for
two mixtures of at most h types, and size 2h against every other law, as with all labels
kept. This holds for h < F(m, b)/2. From h = F(m, b)/2 on no size is enough. -/
theorem lost_threshold (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (w : Finset ι → ℝ)
    (hw : isDraw (allBlocks ι b) w) (n h : ℕ) (hh : 0 < h) :
    (tellMixtures lost w n h ↔ 2*h < bound (Fintype.card ι) b ∧ 2*h-1 ≤ n) ∧
    (tellLaws lost w n h ↔ 2*h < bound (Fintype.card ι) b ∧ 2*h ≤ n) :=
  _root_.ChangingBlocks.lost_threshold_of b hb hm w hw n h hh (_root_.ChangingBlocks.paired_card b hb hm.le)
    (_root_.ChangingBlocks.invisible_pair b hb hm.le)

/-- The same for pooled blocks. -/
theorem pooled_threshold (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (w : Finset ι → ℝ)
    (hw : isDraw (allBlocks ι b) w) (n h : ℕ) (hh : 0 < h) :
    (tellMixtures pooled w n h ↔ 2*h < bound (Fintype.card ι) b ∧ 2*h-1 ≤ n) ∧
    (tellLaws pooled w n h ↔ 2*h < bound (Fintype.card ι) b ∧ 2*h ≤ n) :=
  _root_.ChangingBlocks.pooled_threshold_of b hb hm w hw n h hh (_root_.ChangingBlocks.paired_card b hb hm.le)
    (_root_.ChangingBlocks.invisible_pair b hb hm.le)

/-- Labels lost, and only the blocks through one slot occur: the same bound. -/
theorem lost_threshold_through (i : ι) (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι)
    (w : Finset ι → ℝ) (hw : isDraw (blocksThrough i b) w) (n h : ℕ) (hh : 0 < h) :
    (tellMixtures lost w n h ↔ 2*h < bound (Fintype.card ι) b ∧ 2*h-1 ≤ n) ∧
    (tellLaws lost w n h ↔ 2*h < bound (Fintype.card ι) b ∧ 2*h ≤ n) :=
  _root_.ChangingBlocks.lost_threshold_through_of i b hb hm w hw n h hh (_root_.ChangingBlocks.paired_card b hb hm.le)
    (_root_.ChangingBlocks.invisible_pair b hb hm.le)

/-- Pooled blocks, and only those through one slot occur: the same with 2^(m-b) in place
of F(m, b)/2. -/
theorem pooled_threshold_through (i : ι) (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι)
    (w : Finset ι → ℝ) (hw : isDraw (blocksThrough i b) w) (n h : ℕ) (hh : 0 < h) :
    (tellMixtures pooled w n h ↔ 2*h < 2^(Fintype.card ι - b + 1) ∧ 2*h-1 ≤ n) ∧
    (tellLaws pooled w n h ↔ 2*h < 2^(Fintype.card ι - b + 1) ∧ 2*h ≤ n) :=
  _root_.ChangingBlocks.pooled_threshold_through_of i b hb hm w hw n h hh
    (_root_.ChangingBlocks.paired_card_through i b hb hm.le) (_root_.ChangingBlocks.invisible_pair_through i b hb hm.le)

/-- At the bound one pair of mixtures works for all group sizes: F(m, b)/2 types on each
side, all different and with equal weights, and the same reports for every n, with the
labels of the block lost or the block pooled. -/
theorem invisible_pair (b : ℕ) (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) :
    ∃ p q : Fin (bound (Fintype.card ι) b / 2) → ι → ℝ,
      (∀ i, p i ∈ simplex ι) ∧ (∀ i, q i ∈ simplex ι) ∧
      p.Injective ∧ q.Injective ∧ (∀ i j, p i ≠ q j) ∧
      ∀ B ∈ allBlocks ι b, ∀ (n : ℕ) (x : Fin n → ι),
        ∑ i, chance lost B x (p i) = ∑ i, chance lost B x (q i) ∧
        ∑ i, chance pooled B x (p i) = ∑ i, chance pooled B x (q i) :=
  _root_.ChangingBlocks.invisible_pair b hb hm

/-- The same for pooled blocks through one slot, with 2^(m-b) types on each side. -/
theorem invisible_pair_through (i : ι) (b : ℕ) (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) :
    ∃ p q : Fin (2^(Fintype.card ι - b)) → ι → ℝ,
      (∀ i, p i ∈ simplex ι) ∧ (∀ i, q i ∈ simplex ι) ∧
      p.Injective ∧ q.Injective ∧ (∀ i j, p i ≠ q j) ∧
      ∀ B ∈ blocksThrough i b, ∀ (n : ℕ) (x : Fin n → ι),
        ∑ i, chance pooled B x (p i) = ∑ i, chance pooled B x (q i) :=
  _root_.ChangingBlocks.invisible_pair_through i b hb hm

end FiniteMath.Review.ChangingBlocks
