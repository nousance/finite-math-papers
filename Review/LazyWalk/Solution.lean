module

public import FiniteMath.ExactWalk.RealWalkExample

@[expose] public section

/-!
# Comparing fair signs with a lazy walk

For a rational matrix of rank k, compare the probability that independent
fair signs hit a given target with the probability that independent lazy
steps hit zero. The comparison factor is a base raised to the power k.
We give the exact least base on the closed interval from zero to 1/32.
For a positive parameter in this interval the equality cases are exactly
independent signed pairs, possibly with additional zero columns, at zero.
-/

noncomputable section
namespace FiniteMath.Review.LazyWalk

open Filter
open scoped Classical BigOperators Topology

/-- A fair bit takes the two residues modulo two with equal probability. -/
abbrev Bit := ZMod 2

/-- A lazy step either stays put or carries one of the two bits. -/
abbrev Step := Option Bit

/-- The two bit values encode the signs −1 and +1. -/
def sign (x : Bit) : ℤ := 2 * (x.val : ℤ) - 1

/-- The displacement is zero for a stay and the encoded sign otherwise. -/
def jump : Step → ℤ
  | none => 0
  | some x => sign x

/-- Each of the two nonzero displacements has mass p, so the total
probability of moving is 2p. -/
def weight (p : ℝ) : Step → ℝ
  | none => 1 - 2 * p
  | some _ => p

variable {I N : Type} [Fintype I]

/-- Probability that A applied to independent fair signs equals b.
The denominator counts all sign assignments on the column index set I. -/
def signMass (A : Matrix N I ℚ) (b : N → ℚ) : ℝ :=
  (∑ x : I → Bit, if A.mulVec (fun i => (sign (x i) : ℚ)) = b then (1 : ℝ) else 0) /
    2 ^ Fintype.card I

/-- Probability that A applied to independent lazy steps equals zero.
The product of the single-step weights gives the mass of each assignment. -/
def lazyMass (p : ℝ) (A : Matrix N I ℚ) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) *
    (if A.mulVec (fun i => (jump (y i) : ℚ)) = 0 then 1 else 0)

/-- A nonnegative base γ works for all finite rational matrices of
rank at least k₀ and every rational target. The exponent is the rank of A. -/
def Admits (p γ : ℝ) (k₀ : ℕ) : Prop :=
  0 ≤ γ ∧ ∀ {I N : Type} [Fintype I] [Fintype N] (A : Matrix N I ℚ) (b : N → ℚ),
    k₀ ≤ A.rank → signMass A b ≤ γ ^ A.rank * lazyMass p A

/-- Infimum of all admissible bases. Attainment on the stated interval
is one of the claims below. -/
def optimal (p : ℝ) (k₀ : ℕ) : ℝ := sInf {γ : ℝ | Admits p γ k₀}

/-- After deleting zero columns there are exactly k disjoint pairs, k the
rank. In each pair the columns agree up to sign. Choosing one column per
pair gives a linearly independent family. -/
def Paired (A : Matrix N I ℚ) : Prop :=
  ∃ e : Fin A.rank × Bool ↪ I,
    LinearIndependent ℚ (fun i => A.col (e (i, false))) ∧
    (∀ i, A.col (e (i, true)) = A.col (e (i, false)) ∨
      A.col (e (i, true)) = -A.col (e (i, false))) ∧
    ∀ j, j ∉ Set.range e → A.col j = 0

/-- Mean product of signs at distinct columns i,j conditional on the
affine hit. The compared assertion assumes positive hit probability. -/
def conditionalProduct (A : Matrix N I ℚ) (b : N → ℚ) (i j : I) : ℝ :=
  (∑ x : I → Bit, if A.mulVec (fun l => (sign (x l) : ℚ)) = b
    then (sign (x i) : ℝ) * sign (x j) else 0) /
  (∑ x : I → Bit, if A.mulVec (fun l => (sign (x l) : ℚ)) = b then 1 else 0)

variable {p : ℝ}

/-- The sharp inequality holds simultaneously for all finite dimensions. -/
theorem exact_comparison [Fintype N] (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (A : Matrix N I ℚ) (b : N → ℚ) :
    (2 * (1 - 4*p + 6*p^2)) ^ A.rank * signMass A b ≤ lazyMass p A := by
  exact _root_.LazyWalk.Exact.comparison hp hle A b

/-- The displayed base is the least admissible one for every minimum rank. -/
theorem sharp_base (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (k₀ : ℕ) :
    IsLeast {γ : ℝ | Admits p γ k₀} (1 / (2 * (1 - 4*p + 6*p^2))) := by
  rw [← _root_.LazyWalk.Exact.sharp hp hle k₀]
  exact _root_.LazyWalk.optimal_isLeast hp hle k₀

/-- For positive p, equality at even one parameter forces a complete pairing
and a zero target. At p = 0 a single nonzero column can also attain equality. -/
theorem equality_iff [Fintype N] (hp : 0 < p) (hle : p ≤ 1 / 32)
    (A : Matrix N I ℚ) (b : N → ℚ) :
    (2 * (1 - 4*p + 6*p^2)) ^ A.rank * signMass A b = lazyMass p A ↔
      b = 0 ∧ Paired A := by
  exact _root_.LazyWalk.Exact.comparison_eq_iff hp hle A b

/-- The structural estimate used to identify a pair to merge. -/
theorem forced_pair [Fintype N] (hp : 0 < p) (hle : p ≤ 1 / 32)
    (A : Matrix N I ℚ) (b : N → ℚ) (hr : 0 < A.rank) (hm : 0 < signMass A b)
    (hrev : lazyMass p A ≤ (2 * (1 - 4*p + 6*p^2)) ^ A.rank * signMass A b) :
    ∃ i j, i ≠ j ∧ 14 / 100 < |conditionalProduct A b i j| := by
  exact _root_.LazyWalk.Exact.large_pair hp hle b A hr hm hrev

/-- A single comparison bound for every finite rational matrix and target. -/
theorem relative_concentration [Fintype N] (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (A : Matrix N I ℚ) (b : N → ℚ) :
    signMass A b ≤ (1 / (2 * (1 - 2*p)^2)) ^ A.rank * lazyMass p A := by
  exact (_root_.LazyWalk.upper_admits hp hle 0).2 A b (Nat.zero_le _)

/-- The optimal base is admissible and is at most every admissible base. -/
theorem optimal_isLeast (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (k₀ : ℕ) :
    IsLeast {γ : ℝ | Admits p γ k₀} (optimal p k₀) := by
  exact _root_.LazyWalk.optimal_isLeast hp hle k₀

/-- Two-sided bounds independent of the chosen minimum rank. -/
theorem optimal_bounds (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (k₀ : ℕ) :
    1 / (2 * (1 - 4*p + 6*p^2)) ≤ optimal p k₀ ∧
    optimal p k₀ ≤ 1 / (2 * (1 - 2*p)^2) := by
  exact _root_.LazyWalk.optimal_bounds hp hle k₀

/-- A uniform quadratic bound on the error in the first-order formula. -/
theorem optimal_error (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (k₀ : ℕ) :
    0 ≤ optimal p k₀ - (1/2 + 2*p) ∧ optimal p k₀ - (1/2 + 2*p) ≤ 8*p^2 := by
  exact _root_.LazyWalk.optimal_error hp hle k₀

/-- The right difference quotient tends to two for any rank cutoff,
including cutoffs tending to infinity as p tends to zero. -/
theorem optimal_slope (cutoff : ℝ → ℕ) :
    Tendsto (fun p => (optimal p (cutoff p) - 1 / 2) / p) (𝓝[>] 0) (𝓝 2) := by
  exact _root_.LazyWalk.optimal_slope cutoff

section Vectors

variable {V : Type*} [AddCommGroup V]

/-- The walks only use integer multiples of the given vectors. -/
def vectorSignMass (a : I → V) (b : V) : ℝ :=
  (∑ x : I → Bit, if (∑ i, sign (x i) • a i) = b then (1 : ℝ) else 0) /
    2 ^ Fintype.card I

/-- Each vector contributes its positive or negative value with mass p each. -/
def vectorLazyMass (p : ℝ) (a : I → V) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) *
    (if (∑ i, jump (y i) • a i) = 0 then 1 else 0)

/-- The representatives of the disjoint signed pairs are independent over K.
Every vector outside these pairs is zero. The empty pairing is allowed. -/
def SignedPairs (K : Type*) [Field K] [Module K V] (a : I → V) : Prop :=
  ∃ (d : ℕ) (e : Fin d × Bool ↪ I),
    LinearIndependent K (fun i => a (e (i, false))) ∧
    (∀ i, a (e (i, true)) = a (e (i, false)) ∨ a (e (i, true)) = -a (e (i, false))) ∧
    ∀ j, j ∉ Set.range e → a j = 0

variable [Module ℚ V]

/-- Only the span of the finite family counts toward the exponent.
The target may lie outside that span. -/
theorem vector_comparison (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (a : I → V) (b : V) :
    (2 * (1 - 4*p + 6*p^2)) ^ Module.finrank ℚ (Submodule.span ℚ (Set.range a)) *
      vectorSignMass a b ≤ vectorLazyMass p a := by
  exact _root_.LazyWalk.Exact.vector_comparison hp hle a b

/-- Equality in the rational dimension uses rational independence. -/
theorem vector_equality_iff (hp : 0 < p) (hle : p ≤ 1 / 32) (a : I → V) (b : V) :
    (2 * (1 - 4*p + 6*p^2)) ^ Module.finrank ℚ (Submodule.span ℚ (Set.range a)) *
      vectorSignMass a b = vectorLazyMass p a ↔ b = 0 ∧ SignedPairs ℚ a := by
  exact _root_.LazyWalk.Exact.vector_comparison_eq_iff hp hle a b

variable (K : Type*) [Field K] [Algebra ℚ K] [Module K V] [IsScalarTower ℚ K V]

/-- The same comparison uses the span over any compatible extension field. -/
theorem field_comparison (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (a : I → V) (b : V) :
    (2 * (1 - 4*p + 6*p^2)) ^ Module.finrank K (Submodule.span K (Set.range a)) *
      vectorSignMass a b ≤ vectorLazyMass p a := by
  exact _root_.LazyWalk.Exact.field_comparison K hp hle a b

/-- The relevant field for independence is the one used to count dimensions. -/
theorem field_equality_iff (hp : 0 < p) (hle : p ≤ 1 / 32) (a : I → V) (b : V) :
    (2 * (1 - 4*p + 6*p^2)) ^ Module.finrank K (Submodule.span K (Set.range a)) *
      vectorSignMass a b = vectorLazyMass p a ↔ b = 0 ∧ SignedPairs K a := by
  exact _root_.LazyWalk.Exact.field_comparison_eq_iff K hp hle a b

end Vectors

section RealMatrices

variable {M : Type*}

/-- Sign hit probability in real matrix notation. -/
def realSignMass (A : Matrix M I ℝ) (b : M → ℝ) : ℝ :=
  (∑ x : I → Bit, if A.mulVec (fun i => (sign (x i) : ℝ)) = b then (1 : ℝ) else 0) /
    2 ^ Fintype.card I

/-- Lazy return probability in real matrix notation. -/
def realLazyMass (p : ℝ) (A : Matrix M I ℝ) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) *
    (if A.mulVec (fun i => (jump (y i) : ℝ)) = 0 then 1 else 0)

/-- The comparison with ordinary real rank. -/
theorem real_comparison (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (A : Matrix M I ℝ) (b : M → ℝ) :
    (2 * (1 - 4*p + 6*p^2)) ^ A.rank * realSignMass A b ≤ realLazyMass p A := by
  exact _root_.LazyWalk.Exact.real_comparison hp hle A b

/-- Equality for real rank requires real independence of the representatives. -/
theorem real_equality_iff (hp : 0 < p) (hle : p ≤ 1 / 32)
    (A : Matrix M I ℝ) (b : M → ℝ) :
    (2 * (1 - 4*p + 6*p^2)) ^ A.rank * realSignMass A b = realLazyMass p A ↔
      b = 0 ∧ SignedPairs ℝ A.col := by
  exact _root_.LazyWalk.Exact.real_comparison_eq_iff hp hle A b

/-- A strict rank drop makes the ordinary real bound strict at every target,
including when p is zero. -/
theorem strict_of_rank_drop (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (A : Matrix M I ℝ) (b : M → ℝ)
    (hr : A.rank < Module.finrank ℚ (Submodule.span ℚ (Set.range A.col))) :
    (2 * (1 - 4*p + 6*p^2)) ^ A.rank * realSignMass A b < realLazyMass p A := by
  exact _root_.LazyWalk.Exact.real_comparison_strict_of_rank_lt hp hle A b hr

/-- A single row with two copies each of 1 and t. -/
def twoCopies (t : ℝ) : Matrix Unit (Fin 2 × Bool) ℝ :=
  Matrix.of fun _ i => if i.1 = 0 then 1 else t

/-- For irrational t, the same four columns attain the rational bound
and give strict inequality for the real bound. -/
theorem two_copies_gap {t : ℝ} (ht : ∀ q : ℚ, (q : ℝ) ≠ t)
    (hp : 0 < p) (hle : p ≤ 1 / 32) :
    let A := twoCopies t
    A.rank = 1 ∧ Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) = 2 ∧
    (2 * (1 - 4*p + 6*p^2)) ^ 2 * realSignMass A 0 = realLazyMass p A ∧
    (2 * (1 - 4*p + 6*p^2)) * realSignMass A 0 < realLazyMass p A := by
  exact _root_.LazyWalk.Exact.twoCopies_gap ht hp hle

end RealMatrices

end FiniteMath.Review.LazyWalk
