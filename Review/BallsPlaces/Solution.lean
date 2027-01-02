module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Review.BallsConcentrateProof.Center
public import Review.BallsSharedLine.Solution

@[expose] public section

/-! # The first four places among half-full tables

Companion to Paper 8, The largest rank balls in regular binary matrices, everything in the proofs of
Theorem 1.1 (Section 4) and of Proposition B.1 before Theorem 3.1 is applied. X is a square of even
order n in which every line is half full. Its best signs σ, τ have the fewest errors, the cells where
1 - 2X differs from σ_i τ_j. P(H) is the probability that independent uniform letters from
A = {0, e₁, ..., e_r} and Q = {0, 1}^r on the rows and columns (in one of the two orientations with
probability 1/2 each) have scalar product zero at every error. -/

noncomputable section
namespace FiniteMath.Verification.BallsPlaces
open Finset
open scoped Classical

/-- The letters 0, e₁, ..., e_r. -/
def A (r : ℕ) : Finset (Fin r → ℕ) := insert 0 (univ.image fun i => Pi.single i 1)

/-- The cube {0, 1}^r. -/
def Q (r : ℕ) : Finset (Fin r → ℕ) := Fintype.piFinset fun _ => {0, 1}

/-- The probability that all edges of H get scalar product zero, with independent uniform row letters
from S and column letters from T. -/
def compatible {r a b : ℕ} (S T : Finset (Fin r → ℕ)) (H : Finset (Fin a × Fin b)) : ℝ :=
  (#{p ∈ Fintype.piFinset (fun _ : Fin a => S) ×ˢ Fintype.piFinset (fun _ : Fin b => T) |
      ∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0} : ℝ) / ((#S : ℝ) ^ a * (#T : ℝ) ^ b)

/-- P(H): the average over the two orientations. -/
def P {a b : ℕ} (r : ℕ) (H : Finset (Fin a × Fin b)) : ℝ :=
  (compatible (A r) (Q r) H + compatible (Q r) (A r) H) / 2

/-- Two four-cycles that share row 0 and nothing else. -/
def shared : Finset (Fin 3 × Fin 4) :=
  {(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (0, 3), (2, 2), (2, 3)}

/-- z_j of (6), the value of P on a j × 2 rectangle. -/
def z (r j : ℕ) : ℝ :=
  1 / 2 * ((1 + 3 * r * (1 / 2) ^ j + r * (r - 1) * (1 / 4) ^ j) / (r + 1) ^ 2 +
    ∑ k ∈ range (r + 1), (r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) *
      ((1 + k) / (r + 1)) ^ j)

/-- The same cells with rows and columns exchanged. -/
def transposed {a b : ℕ} (H : Finset (Fin a × Fin b)) : Finset (Fin b × Fin a) :=
  H.map (Equiv.prodComm _ _).toEmbedding

/-- H is a full j × 2 rectangle. -/
def IsRect {a b : ℕ} (j : ℕ) (H : Finset (Fin a × Fin b)) : Prop :=
  ∃ (J : Finset (Fin a)) (w w' : Fin b), #J = j ∧ w ≠ w' ∧ H = J ×ˢ {w, w'}

/-- H is a full j × 2 or 2 × j rectangle. -/
def Rect {a b : ℕ} (j : ℕ) (H : Finset (Fin a × Fin b)) : Prop :=
  IsRect j H ∨ IsRect j (transposed H)

/-- H is the pattern H' at some rows e and columns f. -/
def Copy {a b a' b' : ℕ} (H' : Finset (Fin a' × Fin b')) (H : Finset (Fin a × Fin b)) : Prop :=
  ∃ (e : Fin a' → Fin a) (f : Fin b' → Fin b), Function.Injective e ∧ Function.Injective f ∧
    H = H'.image fun p => (e p.1, f p.2)

/-- Every line is half full. -/
def HalfFull {n : ℕ} (X : Fin n → Fin n → Bool) : Prop :=
  (∀ i, 2 * #{k | X i k = true} = n) ∧ ∀ k, 2 * #{i | X i k = true} = n

/-- The errors of the signs s, t: cells with a one at equal signs or a zero at opposite signs. -/
def errors {n : ℕ} (X : Fin n → Fin n → Bool) (s t : Fin n → Bool) : Finset (Fin n × Fin n) :=
  {c | X c.1 c.2 ≠ xor (s c.1) (t c.2)}

/-- Signs with the fewest errors. -/
def Best {n : ℕ} (X : Fin n → Fin n → Bool) (s t : Fin n → Bool) : Prop :=
  ∀ s' t', #(errors X s t) ≤ #(errors X s' t')

/-- A j × 2 or 2 × j rectangle of errors has P = z_j, and z_j decreases strictly. -/
theorem rectangles {r a b j : ℕ} (hr : 1 ≤ r) {H : Finset (Fin a × Fin b)} (h : Rect j H) :
    P r H = z r j ∧ StrictAnti (z r) := ⟨BallsConc.rect_P hr h, BallsRect.z_anti hr⟩

/-- Section 4: unless there are no errors or they form a 2 × 2, a 4 × 2 or a 2 × 4 rectangle, P stays
strictly below z₄. -/
theorem three_places {r n : ℕ} (hr : 1 ≤ r) (hn : 8 ≤ n) {X : Fin n → Fin n → Bool} (hX : HalfFull X)
    {s t : Fin n → Bool} (hb : Best X s t) (h0 : (errors X s t).Nonempty)
    (h2 : ¬ Rect 2 (errors X s t)) (h4 : ¬ Rect 4 (errors X s t)) : P r (errors X s t) < z r 4 := by
  have h46 : BallsRect.z r 6 < BallsRect.z r 4 := BallsRect.z_anti hr (by norm_num)
  rcases BallsConc.either hr hX hb (j := 4) (by norm_num) hn with hB | h
  · rcases BallsConc.main_cases hr hB h0 h2 h4 with h | h
    · exact h.1.trans_lt h46
    · exact h.1.trans_lt (BallsConc.shared_lt hr)
  · exact h

/-- Proposition B.1 for P: apart from those cases the largest value is z₆, only at a 6 × 2 or 2 × 6
rectangle, for r = 1, 2. For r ≥ 3 it is the value at two squares sharing exactly one line, and only
there. -/
theorem fourth_place {r n : ℕ} (hr : 1 ≤ r) (hn : 12 ≤ n) {X : Fin n → Fin n → Bool}
    (hX : HalfFull X) {s t : Fin n → Bool} (hb : Best X s t) (h0 : (errors X s t).Nonempty)
    (h2 : ¬ Rect 2 (errors X s t)) (h4 : ¬ Rect 4 (errors X s t)) :
    (r ≤ 2 → P r (errors X s t) ≤ z r 6 ∧ (P r (errors X s t) = z r 6 ↔ Rect 6 (errors X s t))) ∧
      (3 ≤ r → P r (errors X s t) ≤ P r shared ∧ (P r (errors X s t) = P r shared ↔
        Copy shared (errors X s t) ∨ Copy shared (transposed (errors X s t)))) := by
  have cmp (r : ℕ) (hr : 1 ≤ r) :
      (r ≤ 2 → BallsRect.P r BallsRect.shared < BallsRect.z r 6) ∧
        (3 ≤ r → BallsRect.z r 6 < BallsRect.P r BallsRect.shared) := by
    have := FiniteMath.Verification.BallsSharedLine.comparison r hr
    rw [show FiniteMath.Verification.BallsSharedLine.P r (univ : Finset (Fin 6 × Fin 2)) =
      BallsRect.z r 6 from BallsRect.rect_value r 6] at this
    exact this
  have m : (P r (errors X s t) ≤ z r 6 ∧ (P r (errors X s t) = z r 6 → Rect 6 (errors X s t))) ∨
      (P r (errors X s t) ≤ P r shared ∧ (P r (errors X s t) = P r shared →
        Copy shared (errors X s t) ∨ Copy shared (transposed (errors X s t)))) := by
    rcases BallsConc.either hr hX hb (j := 6) (by norm_num) hn with hB | h
    · exact BallsConc.main_cases hr hB h0 h2 h4
    · exact Or.inl ⟨le_of_lt h, fun e => absurd e (ne_of_lt h)⟩
  constructor
  · intro h
    have c := (cmp r hr).1 h
    have key : P r (errors X s t) ≤ z r 6 ∧ (P r (errors X s t) = z r 6 → Rect 6 (errors X s t)) := by
      rcases m with m | m
      · exact m
      · exact ⟨m.1.trans c.le, fun e => absurd e (m.1.trans_lt c).ne⟩
    exact ⟨key.1, key.2, fun h => BallsConc.rect_P hr h⟩
  · intro h
    have c := (cmp r hr).2 h
    have key : P r (errors X s t) ≤ P r shared ∧ (P r (errors X s t) = P r shared →
        Copy shared (errors X s t) ∨ Copy shared (transposed (errors X s t))) := by
      rcases m with m | m
      · exact ⟨m.1.trans c.le, fun e => absurd e (m.1.trans_lt c).ne⟩
      · exact m
    exact ⟨key.1, key.2, fun h => BallsConc.copy_P hr h⟩

end FiniteMath.Verification.BallsPlaces
