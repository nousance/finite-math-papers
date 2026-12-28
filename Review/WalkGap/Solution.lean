module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.WalkNextProof.Shapes

@[expose] public section

/-!
# The next values after equality

A is a rational matrix of rank k and b a real target. M is the probability that A applied
to independent fair signs equals b, and Z the probability that A applied to independent
lazy steps equals zero. The score (2α)^k M / Z is at most one for 0 < p ≤ 1/32, with
equality for k signed pairs. We list all cases with score at least c = α/q. In every
other case the score is below c.

A signed block has one free coordinate and the others copy it with fixed signs. A pin
fixes one coordinate to +1 or −1.
-/

noncomputable section
namespace FiniteMath.Verification.WalkGap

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

/-- Z: probability that A applied to independent lazy steps equals zero. -/
def lazyMass (p : ℝ) (A : Matrix N I ℚ) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) *
    (if Solves A 0 (fun i => (jump (y i) : ℝ)) then 1 else 0)

/-- E[X i X j | A X = b] for a vector X of independent fair signs. -/
def conditionalProduct (A : Matrix N I ℚ) (b : N → ℝ) (i j : I) : ℝ :=
  (∑ x : I → Bit, if Solves A b (signs x) then signs x i * signs x j else 0) /
  (∑ x : I → Bit, if Solves A b (signs x) then 1 else 0)

/-- α, the probability that two equal lazy steps cancel. -/
def pairMass (p : ℝ) : ℝ := 1 - 4*p + 6*p^2

/-- R_A(b) = (2α)^k M / Z. -/
def score (p : ℝ) (A : Matrix N I ℚ) (b : N → ℝ) : ℝ :=
  (2 * pairMass p) ^ A.rank * signMass A b / lazyMass p A

/-- c = α/q with q = 1 − 2p. -/
def pinScore (p : ℝ) : ℝ := pairMass p / (1 - 2*p)

/-- t₃ = α²/(q³ + 2p³). -/
def tripleScore (p : ℝ) : ℝ := pairMass p ^ 2 / ((1 - 2*p)^3 + 2*p^3)

/-- The sign named by a truth value. -/
def unit (e : Bool) : ℝ := if e then 1 else -1

/-- The real vectors obeying a system of pins and signed blocks. The label `none` marks a
pin, where the coordinate equals the sign e. Coordinates with the same label `some c`
agree after multiplication by the signs e. -/
def Obeys {d : ℕ} (f : I → Option (Fin d)) (e : I → Bool) (x : I → ℝ) : Prop :=
  (∀ i, f i = none → x i = unit (e i)) ∧
  ∀ i j, f i = f j → f i ≠ none → unit (e i) * x i = unit (e j) * x j

/-- The number of coordinates with the label c. -/
def size {d : ℕ} (f : I → Option (Fin d)) (c : Option (Fin d)) : ℕ :=
  (Finset.univ.filter fun i => f i = c).card

/-- The whole real solution space of A x = b consists of the given numbers of pins, signed
pairs and signed triples. All other coordinates are singletons, which are free. -/
def Consists (A : Matrix N I ℚ) (b : N → ℝ) (pins pairs triples : ℕ) : Prop :=
  ∃ (d : ℕ) (f : I → Option (Fin d)) (e : I → Bool),
    (∀ x : I → ℝ, Solves A b x ↔ Obeys f e x) ∧
    size f none = pins ∧
    (Finset.univ.filter fun c : Fin d => size f (some c) = 2).card = pairs ∧
    (Finset.univ.filter fun c : Fin d => size f (some c) = 3).card = triples ∧
    ∀ c : Fin d, 1 ≤ size f (some c) ∧ size f (some c) ≤ 3

theorem size_eq {d : ℕ} (f : I → Option (Fin d)) (c : Option (Fin d)) :
    size f c = WalkNext.number f c := by
  unfold size WalkNext.number
  congr

theorem consists_iff (A : Matrix N I ℚ) (b : N → ℝ) (s j t : ℕ) :
    Consists A b s j t ↔ WalkNext.Consists A b s j t := by
  simp only [Consists, size_eq]
  rfl

variable {p : ℝ}

/-- 1 > t₃ > c. -/
theorem score_order (hp : 0 < p) (hle : p ≤ 1/32) :
    tripleScore p < 1 ∧ pinScore p < tripleScore p := by
  exact WalkNext.score_order hp hle

/-- The cases with score at least c are k signed pairs, one signed triple with k − 2
signed pairs, and one pin with k − 1 signed pairs, for k the rank. -/
theorem next_values [Fintype N] (hp : 0 < p) (hle : p ≤ 1/32)
    (A : Matrix N I ℚ) (b : N → ℝ) :
    pinScore p ≤ score p A b ↔
      Consists A b 0 A.rank 0 ∨
      (∃ j, A.rank = j + 2 ∧ Consists A b 0 j 1) ∨
      (∃ j, A.rank = j + 1 ∧ Consists A b 1 j 0) := by
  simp only [consists_iff]
  exact WalkNext.next_values hp hle A b

/-- Signed pairs have target zero and score one. -/
theorem pairs_score [Fintype N] (hle : p ≤ 1/32)
    (A : Matrix N I ℚ) (b : N → ℝ) (j : ℕ) (h : Consists A b 0 j 0) :
    A.rank = j ∧ b = 0 ∧ score p A b = 1 := by
  obtain ⟨h1, h2, h3⟩ := WalkNext.consists_values (p := p) hle ((consists_iff ..).mp h)
  exact ⟨by omega, h2.mpr rfl, h3.trans (by simp)⟩

/-- A triple with pairs has target zero and score t₃. -/
theorem triple_score [Fintype N] (hle : p ≤ 1/32)
    (A : Matrix N I ℚ) (b : N → ℝ) (j : ℕ) (h : Consists A b 0 j 1) :
    A.rank = j + 2 ∧ b = 0 ∧ score p A b = tripleScore p := by
  obtain ⟨h1, h2, h3⟩ := WalkNext.consists_values (p := p) hle ((consists_iff ..).mp h)
  refine ⟨by omega, h2.mpr rfl, h3.trans ?_⟩
  rw [pow_zero, one_mul, pow_one]
  rfl

/-- A pin with pairs has a nonzero target and score c. -/
theorem pin_score [Fintype N] (hle : p ≤ 1/32)
    (A : Matrix N I ℚ) (b : N → ℝ) (j : ℕ) (h : Consists A b 1 j 0) :
    A.rank = j + 1 ∧ b ≠ 0 ∧ score p A b = pinScore p := by
  obtain ⟨h1, h2, h3⟩ := WalkNext.consists_values (p := p) hle ((consists_iff ..).mp h)
  refine ⟨by omega, fun h0 => one_ne_zero (h2.mp h0), h3.trans ?_⟩
  rw [pow_zero, mul_one, pow_one]
  rfl

/-- A score of at least c forces two correlated signs, unless there is just one nonzero
column. The event A X = b has positive probability, so the conditional mean makes sense. -/
theorem strong_pair [Fintype N] (hp : 0 < p) (hle : p ≤ 1/32)
    (A : Matrix N I ℚ) (b : N → ℝ) (hk : 0 < A.rank) (h : pinScore p ≤ score p A b) :
    0 < signMass A b ∧
    ((∃! i, A.col i ≠ 0) ∨ ∃ i j, i ≠ j ∧ 1/4 < |conditionalProduct A b i j|) := by
  exact WalkNext.strong_pair_real hp hle A b hk h

end FiniteMath.Verification.WalkGap
