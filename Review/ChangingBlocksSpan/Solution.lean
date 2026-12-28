module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Review.BlocksSpanProof.Spans

@[expose] public section

/-!
# The polynomials that reports with changing blocks show

The slots are the elements of a finite type. A group draws one vector p of slot
probabilities, its type, at random and makes n independent trials. A block B of b slots
is drawn too, independently of the type and of the trials. The report gives B, the counts
of the slots outside B and, inside B, either the counts without their labels or only their
total. As functions of the type its probabilities span spaces of polynomials.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Verification.ChangingBlocksSpan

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

/-- All labels kept: two results look the same when all counts agree. -/
def kept : Kind ι := fun _ _ x y => ∀ i, count x i = count y i

/-! ## Laws and distances -/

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

/-! ## Polynomials and points -/

/-- On the simplex the function is a combination of the probabilities of reports. -/
def shown (R : Kind ι) (B : Finset ι) (n : ℕ) (F : (ι → ℝ) → ℝ) : Prop :=
  ∃ c : (Fin n → ι) → ℝ, ∀ p ∈ simplex ι, F p = ∑ x, c x * chance R B x p

/-- A polynomial of degree at most n that is symmetric in B on the simplex. -/
def symmetricOn (B : Finset ι) (n : ℕ) (P : MvPolynomial ι ℝ) : Prop :=
  P.totalDegree ≤ n ∧ ∀ σ : Equiv.Perm ι, (∀ i ∉ B, σ i = i) → ∀ p ∈ simplex ι,
    MvPolynomial.eval (fun i => p (σ i)) P = MvPolynomial.eval p P

/-- The number d(m, b). The numbers (m+j)/(b-1), rounded down, for j < b-1 are the nearly
equal parts of m, and d(m, b) is the sum of k(k-1)/2 over these parts k. -/
def degree (m b : ℕ) : ℕ := ∑ j ∈ Finset.range (b-1), ((m+j)/(b-1)).choose 2

/-- Every point of Z has, for every block in O, another point of Z that agrees with it
outside the block. -/
def paired (O : Set (Finset ι)) (Z : Finset (ι → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ B ∈ O, ∃ y ∈ Z, y ≠ z ∧ ∀ i ∉ B, y i = z i

/-! ## Results -/

/-- All labels kept: the probabilities span the polynomials of degree at most n. -/
theorem kept_span (n : ℕ) (F : (ι → ℝ) → ℝ) :
    shown kept ∅ n F ↔ ∃ P : MvPolynomial ι ℝ, P.totalDegree ≤ n ∧
      ∀ p ∈ simplex ι, F p = MvPolynomial.eval p P :=
  _root_.ChangingBlocks.kept_span n F

/-- Labels of B lost: they span the polynomials of degree at most n that do not change on the
simplex when the slots of B are renamed. -/
theorem lost_span (B : Finset ι) (n : ℕ) (F : (ι → ℝ) → ℝ) :
    shown lost B n F ↔ ∃ P : MvPolynomial ι ℝ, P.totalDegree ≤ n ∧
      (∀ p ∈ simplex ι, F p = MvPolynomial.eval p P) ∧
      ∀ σ : Equiv.Perm ι, (∀ i ∉ B, σ i = i) → ∀ p ∈ simplex ι,
        MvPolynomial.eval (fun i => p (σ i)) P = MvPolynomial.eval p P :=
  _root_.ChangingBlocks.lost_span B n F

/-- B pooled: they span the polynomials of degree at most n in the coordinates outside B. -/
theorem pooled_span (B : Finset ι) (n : ℕ) (F : (ι → ℝ) → ℝ) :
    shown pooled B n F ↔ ∃ P : MvPolynomial {i // i ∉ B} ℝ, P.totalDegree ≤ n ∧
      ∀ p ∈ simplex ι, F p = MvPolynomial.eval (fun i => p i.1) P :=
  _root_.ChangingBlocks.pooled_span B n F

/-- With lost labels two laws have the same reports exactly when they give the same integral to
every sum over the blocks of polynomials that are symmetric in the block. -/
theorem same_reports_iff (b n : ℕ) (w : Finset ι → ℝ) {μ ν : Measure (ι → ℝ)}
    (hw : isDraw (allBlocks ι b) w) (hμ : isLaw μ) (hν : isLaw ν) :
    sameReports lost w n μ ν ↔ ∀ Q : Finset ι → MvPolynomial ι ℝ,
      (∀ B, B.card = b → symmetricOn B n (Q B)) →
      ∫ p, ∑ B ∈ Finset.univ.powersetCard b, MvPolynomial.eval p (Q B) ∂μ =
        ∫ p, ∑ B ∈ Finset.univ.powersetCard b, MvPolynomial.eval p (Q B) ∂ν :=
  _root_.ChangingBlocks.same_reports_iff b n w hw hμ hν

/-- These sums are all polynomials of degree at most n, as functions on the simplex, exactly
when n < d(m, b). -/
theorem sums_all (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (n : ℕ) :
    (∀ P : MvPolynomial ι ℝ, P.totalDegree ≤ n → ∃ Q : Finset ι → MvPolynomial ι ℝ,
      (∀ B, B.card = b → symmetricOn B n (Q B)) ∧
      ∀ p ∈ simplex ι, MvPolynomial.eval p P =
        ∑ B ∈ Finset.univ.powersetCard b, MvPolynomial.eval p (Q B)) ↔
      n < degree (Fintype.card ι) b :=
  _root_.ChangingBlocks.sums_all b hb hm n

/-- If every point of a nonempty finite set with constant sum has for every block another point
that agrees with it outside the block, some coordinate takes at least m/(b-1) values. -/
theorem values (b : ℕ) (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) (Z : Finset (ι → ℝ)) (s : ℝ)
    (sums : ∀ z ∈ Z, ∑ i, z i = s) (nonempty : Z.Nonempty) (pairs : paired (allBlocks ι b) Z) :
    ∃ i, Fintype.card ι ≤ (Z.image fun z => z i).card * (b-1) :=
  _root_.ChangingBlocks.values b hb hm Z s sums nonempty pairs

end FiniteMath.Verification.ChangingBlocksSpan
