module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Partition.Finpartition
public import Review.WalkNextProof.ZeroOdds

@[expose] public section

/-!
# A sharp bound with different step probabilities

A is a rational matrix with n columns and rank k, and b a real target. The lazy step on
column i moves with probability p i in each direction. M is the probability that A applied
to independent fair signs equals b, and Z the probability that A applied to independent
lazy steps equals zero. Put a = n − k.

A block of coordinates costs the probability that its lazy steps agree. The constant K_*
is the least product of costs over the partitions of all coordinates into a nonempty
blocks. The bound 2^k M K_* ≤ Z is sharp for every length, rank and list of probabilities.
-/

noncomputable section
namespace FiniteMath.Verification.WalkVariable

open scoped Classical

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

/-- Each of the two nonzero displacements has probability p. -/
def weight (p : ℝ) : Step → ℝ
  | none => 1 - 2 * p
  | some _ => p

variable {I N : Type} [Fintype I]

/-- The real vector x solves A x = b. The matrix is rational and the target real. -/
def Solves (A : Matrix N I ℚ) (b : N → ℝ) (x : I → ℝ) : Prop :=
  ∀ j, ∑ i, (A j i : ℝ) * x i = b j

/-- The sign vector named by a word of bits. -/
def signs (x : I → Bit) : I → ℝ := fun i => (sign (x i) : ℝ)

/-- M: probability that independent fair signs solve A x = b. -/
def signMass (A : Matrix N I ℚ) (b : N → ℝ) : ℝ :=
  (∑ x : I → Bit, if Solves A b (signs x) then (1 : ℝ) else 0) / 2 ^ Fintype.card I

/-- Z: probability that A applied to independent lazy steps equals zero, where the step
on column i has probabilities p i, 1 − 2 p i, p i at −1, 0, 1. -/
def lazyMass (p : I → ℝ) (A : Matrix N I ℚ) : ℝ :=
  ∑ y : I → Step, (∏ i, weight (p i) (y i)) *
    (if Solves A 0 (fun i => (jump (y i) : ℝ)) then 1 else 0)

/-- K(B), the probability that the steps in B agree. -/
def cost (p : I → ℝ) (B : Finset I) : ℝ := ∏ i ∈ B, (1 - 2 * p i) + 2 * ∏ i ∈ B, p i

/-- The product of the costs of the blocks of a partition. -/
def total (p : I → ℝ) (P : Finpartition (Finset.univ : Finset I)) : ℝ :=
  ∏ B ∈ P.parts, cost p B

/-- K_*: the least product of costs over the partitions of all coordinates into a nonempty
blocks. For a = 0 it is the probability that all steps stay put. -/
def least (p : I → ℝ) (a : ℕ) : ℝ :=
  if a = 0 then ∏ i, (1 - 2 * p i)
  else sInf {K : ℝ | ∃ P : Finpartition (Finset.univ : Finset I), P.parts.card = a ∧ total p P = K}

/-- The partition P attains K_*. -/
def Minimising (p : I → ℝ) (a : ℕ) (P : Finpartition (Finset.univ : Finset I)) : Prop :=
  P.parts.card = a ∧ total p P = least p a

/-- The sign named by a truth value. -/
def unit (e : Bool) : ℝ := if e then 1 else -1

/-- The kernel of A over the reals is given by signed copies on P: the vectors whose
coordinates agree inside each block after multiplication by the signs e. -/
def KernelCopies (A : Matrix N I ℚ) (P : Finpartition (Finset.univ : Finset I)) (e : I → Bool) :
    Prop :=
  ∀ x : I → ℝ, Solves A 0 x ↔ ∀ B ∈ P.parts, ∀ i ∈ B, ∀ j ∈ B, unit (e i) * x i = unit (e j) * x j

/-- The least product is attained, for every number of blocks from 1 to n. -/
theorem least_attained (p : I → ℝ) (a : ℕ) (ha : 0 < a) (hn : a ≤ Fintype.card I) :
    (∃ P, Minimising p a P) ∧
    ∀ P : Finpartition (Finset.univ : Finset I), P.parts.card = a → least p a ≤ total p P := by
  have h := WalkNext.least_isLeast p ha hn
  obtain ⟨⟨P, hP⟩, h2⟩ := h
  exact ⟨⟨P, hP⟩, fun P hP => h2 ⟨P, hP, rfl⟩⟩

/-- The bound for independent steps with different probabilities. -/
theorem variable_bound [Fintype N] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hle : ∀ i, p i ≤ 1/32)
    (A : Matrix N I ℚ) (b : N → ℝ) :
    2 ^ A.rank * signMass A b * least p (Fintype.card I - A.rank) ≤ lazyMass p A := by
  exact WalkNext.variable_bound hp hle A b

/-- The bound is attained, with a target that can be hit, for every length n, every rank
k ≤ n and every list of probabilities. -/
theorem variable_sharp (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hle : ∀ i, p i ≤ 1/32)
    (k : ℕ) (hk : k ≤ Fintype.card I) :
    ∃ (A : Matrix (Fin k) I ℚ) (b : Fin k → ℝ), A.rank = k ∧ 0 < signMass A b ∧
      2 ^ k * signMass A b * least p (Fintype.card I - k) = lazyMass p A := by
  exact WalkNext.variable_sharp hp hle k hk

/-- For positive probabilities and rank below n, equality holds exactly at target zero with
kernel given by signed copies on a minimising partition. -/
theorem variable_equality [Fintype N] (p : I → ℝ) (hp : ∀ i, 0 < p i) (hle : ∀ i, p i ≤ 1/32)
    (A : Matrix N I ℚ) (b : N → ℝ) (ha : A.rank < Fintype.card I) :
    2 ^ A.rank * signMass A b * least p (Fintype.card I - A.rank) = lazyMass p A ↔
      b = 0 ∧ ∃ P e, Minimising p (Fintype.card I - A.rank) P ∧ KernelCopies A P e := by
  exact WalkNext.variable_equality hp hle A b ha

/-- For rank n, equality means that a sign vector attains the target. -/
theorem full_rank_equality [Fintype N] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hle : ∀ i, p i ≤ 1/32)
    (A : Matrix N I ℚ) (b : N → ℝ) (ha : A.rank = Fintype.card I) :
    2 ^ A.rank * signMass A b * least p (Fintype.card I - A.rank) = lazyMass p A ↔
      ∃ x : I → Bit, Solves A b (signs x) := by
  exact WalkNext.full_rank_equality hp hle A b ha

/-! ### Equal probabilities -/

/-- The sizes of the blocks are as equal as possible: two of them differ by at most one. -/
def Balanced (P : Finpartition (Finset.univ : Finset I)) : Prop :=
  ∀ B ∈ P.parts, ∀ C ∈ P.parts, B.card ≤ C.card + 1

/-- For equal probabilities the least product has blocks of the two sizes n/a and n/a + 1,
the latter n mod a times. For p > 0 these are the only sizes of a minimising partition. -/
theorem equal_probabilities (p : ℝ) (hp : 0 ≤ p) (hle : p ≤ 1/32) (a : ℕ) (ha : 0 < a)
    (hn : a ≤ Fintype.card I) :
    least (fun _ : I => p) a =
      ((1 - 2*p) ^ (Fintype.card I / a) + 2 * p ^ (Fintype.card I / a)) ^
          (a - Fintype.card I % a) *
        ((1 - 2*p) ^ (Fintype.card I / a + 1) + 2 * p ^ (Fintype.card I / a + 1)) ^
          (Fintype.card I % a) ∧
    (∀ P : Finpartition (Finset.univ : Finset I), P.parts.card = a → Balanced P →
      Minimising (fun _ => p) a P) ∧
    (0 < p → ∀ P : Finpartition (Finset.univ : Finset I),
      Minimising (fun _ => p) a P → Balanced P) := by
  exact ⟨WalkNext.equal_least hp hle ha hn,
    fun P hP hb => ⟨hP, (WalkNext.balanced_minimising hp hle ha P hP).1 hb⟩,
    fun h P hP => (WalkNext.balanced_minimising hp hle ha P hP.1).2 h hP.2⟩

/-- α, the probability that two equal lazy steps cancel. -/
def pairMass (p : ℝ) : ℝ := 1 - 4*p + 6*p^2

/-- In length n ≥ 2k with n > k the constant is α^k. -/
theorem long_length (p : ℝ) (hp : 0 ≤ p) (hle : p ≤ 1/32) (k : ℕ)
    (hk : k < Fintype.card I) (hn : 2 * k ≤ Fintype.card I) :
    least (fun _ : I => p) (Fintype.card I - k) = pairMass p ^ k := by
  exact WalkNext.long_length hp hle hk hn

/-- In length n < 2k the constant is larger than α^k. This includes n = k. -/
theorem short_length (p : ℝ) (hp : 0 < p) (hle : p ≤ 1/32) (k : ℕ)
    (hk : k ≤ Fintype.card I) (hn : Fintype.card I < 2 * k) :
    pairMass p ^ k < least (fun _ : I => p) (Fintype.card I - k) := by
  exact WalkNext.short_length hp hle hk hn

/-! ### Equality with zero step probabilities -/

/-- Equality forces maximal fair mass even if some step probabilities vanish. -/
theorem maximal_fair_of_equality [Fintype N] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hle : ∀ i, p i ≤ 1/32)
    (A : Matrix N I ℚ) (b : N → ℝ)
    (he : 2 ^ A.rank * signMass A b * least p (Fintype.card I - A.rank) = lazyMass p A) :
    2 ^ A.rank * signMass A b = 1 := by
  exact WalkNext.maximal_fair_of_equality hp hle A b he

/-- In positive nullity the fiber either consists of free signed blocks on a minimizing
partition or also has pins. In the latter case each free block contains a zero probability. -/
theorem variable_equality_nonneg [Fintype N] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hle : ∀ i, p i ≤ 1/32)
    (A : Matrix N I ℚ) (b : N → ℝ) (ha : A.rank < Fintype.card I) :
    2 ^ A.rank * signMass A b * least p (Fintype.card I - A.rank) = lazyMass p A ↔
      (b = 0 ∧ ∃ P e, Minimising p (Fintype.card I - A.rank) P ∧ KernelCopies A P e) ∨
      ∃ (f : I → Option (Fin (Fintype.card I - A.rank))) (e : I → Bool),
        (∀ x, Solves A b x ↔
          (∀ i, f i = none → x i = unit (e i)) ∧
          (∀ i j, f i = f j → f i ≠ none → unit (e i) * x i = unit (e j) * x j)) ∧
        (∃ j, f j = none) ∧ ∀ c, ∃ i, f i = some c ∧ p i = 0 := by
  exact WalkNext.variable_equality_nonneg hp hle A b ha

/-! ### Partition costs up to 1/3, independently of the matrix bound -/

/-- For equal probabilities the least product has blocks of the two sizes ⌊n/a⌋ and ⌊n/a⌋ + 1,
the latter n mod a times. For p > 0 these are the only sizes of a minimising partition. -/
theorem equal_probabilities_of_lt_third (p : ℝ) (hp : 0 ≤ p) (hlt : p < 1/3) (a : ℕ) (ha : 0 < a)
    (hn : a ≤ Fintype.card I) :
    least (fun _ : I => p) a =
      ((1 - 2*p) ^ (Fintype.card I / a) + 2 * p ^ (Fintype.card I / a)) ^
          (a - Fintype.card I % a) *
        ((1 - 2*p) ^ (Fintype.card I / a + 1) + 2 * p ^ (Fintype.card I / a + 1)) ^
          (Fintype.card I % a) ∧
    (∀ P : Finpartition (Finset.univ : Finset I), P.parts.card = a → Balanced P →
      Minimising (fun _ => p) a P) ∧
    (0 < p → ∀ P : Finpartition (Finset.univ : Finset I),
      Minimising (fun _ => p) a P → Balanced P) := by
  exact ⟨WalkNext.equal_least_of_lt_third hp hlt ha hn,
    fun P hP hb => ⟨hP, (WalkNext.balanced_minimising_of_lt_third hp hlt ha P hP).1 hb⟩,
    fun h P hP => (WalkNext.balanced_minimising_of_lt_third hp hlt ha P hP.1).2 h hP.2⟩

/-- In length n ≥ 2k with n > k the constant is α^k. -/
theorem long_length_of_lt_third (p : ℝ) (hp : 0 ≤ p) (hlt : p < 1/3) (k : ℕ)
    (hk : k < Fintype.card I) (hn : 2 * k ≤ Fintype.card I) :
    least (fun _ : I => p) (Fintype.card I - k) = pairMass p ^ k := by
  exact WalkNext.long_length_of_lt_third hp hlt hk hn

/-- In length n < 2k the constant is larger than α^k. This includes n = k. -/
theorem short_length_of_lt_third (p : ℝ) (hp : 0 < p) (hlt : p < 1/3) (k : ℕ)
    (hk : k ≤ Fintype.card I) (hn : Fintype.card I < 2 * k) :
    pairMass p ^ k < least (fun _ : I => p) (Fintype.card I - k) := by
  exact WalkNext.short_length_of_lt_third hp hlt hk hn

end FiniteMath.Verification.WalkVariable
