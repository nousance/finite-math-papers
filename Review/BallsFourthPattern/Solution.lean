module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Review.BallsConcentrateProof.Fourth
public import Review.BallsSharedLine.Solution

@[expose] public section

/-! # The first four places among balanced patterns of errors

Companion to Paper 8, The largest rank balls in regular binary matrices, the finite part of the proofs
of Theorem 1.1 (Section 4) and of Proposition B.1: which finite sets H of errors have the largest
probabilities P(H) when every line meets as many errors on lines of either sign. The step from P(H) to
the size of a ball is Theorem 3.1 and is not part of this file. -/

noncomputable section
namespace FiniteMath.Verification.BallsFourthPattern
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

/-- The signs balance: every row and every column meets as many lines of either sign. -/
def Balanced {a b : ℕ} (H : Finset (Fin a × Fin b)) (s : Fin a → Bool) (t : Fin b → Bool) : Prop :=
  (∀ i, #{k | (i, k) ∈ H ∧ t k = true} = #{k | (i, k) ∈ H ∧ t k = false}) ∧
    ∀ k, #{i | (i, k) ∈ H ∧ s i = true} = #{i | (i, k) ∈ H ∧ s i = false}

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

/-- The values z₂ > z₄ belong to the 2 × 2 and 4 × 2 rectangles, and every other nonempty balanced
pattern stays strictly below z₄. -/
theorem first_places {r a b : ℕ} (hr : 1 ≤ r) {H : Finset (Fin a × Fin b)} {s : Fin a → Bool}
    {t : Fin b → Bool} (hB : Balanced H s t) :
    (∀ {j : ℕ}, Rect j H → P r H = z r j) ∧ z r 4 < z r 2 ∧
      (H.Nonempty → ¬ Rect 2 H → ¬ Rect 4 H → P r H < z r 4) := by
  refine ⟨fun h => BallsConc.rect_P hr h, BallsRect.z_anti hr (by norm_num), fun h0 h2 h4 => ?_⟩
  have h46 : BallsRect.z r 6 < BallsRect.z r 4 := BallsRect.z_anti hr (by norm_num)
  rcases BallsConc.main_cases hr hB h0 h2 h4 with h | h
  · exact h.1.trans_lt h46
  · exact h.1.trans_lt (BallsConc.shared_lt hr)

/-- After the empty pattern and the 2 × 2 and 4 × 2 rectangles, the largest probability among balanced
patterns belongs to the 6 × 2 rectangle at r = 1, 2 and to two squares sharing exactly one line at
r ≥ 3. Each is unique up to permutations and transposition. -/
theorem fourth_place {r a b : ℕ} (hr : 1 ≤ r) {H : Finset (Fin a × Fin b)} {s : Fin a → Bool}
    {t : Fin b → Bool} (hB : Balanced H s t) (h0 : H.Nonempty) (h2 : ¬ Rect 2 H) (h4 : ¬ Rect 4 H) :
    (r ≤ 2 → P r H ≤ z r 6 ∧ (P r H = z r 6 ↔ Rect 6 H)) ∧
      (3 ≤ r → P r H ≤ P r shared ∧
        (P r H = P r shared ↔ Copy shared H ∨ Copy shared (transposed H))) := by
  have cmp (r : ℕ) (hr : 1 ≤ r) :
      (r ≤ 2 → BallsRect.P r BallsRect.shared < BallsRect.z r 6) ∧
        (3 ≤ r → BallsRect.z r 6 < BallsRect.P r BallsRect.shared) := by
    have := FiniteMath.Verification.BallsSharedLine.comparison r hr
    rw [show FiniteMath.Verification.BallsSharedLine.P r (univ : Finset (Fin 6 × Fin 2)) =
      BallsRect.z r 6 from BallsRect.rect_value r 6] at this
    exact this
  have m := BallsConc.main_cases hr hB h0 h2 h4
  constructor
  · intro h
    have c := (cmp r hr).1 h
    have key : P r H ≤ z r 6 ∧ (P r H = z r 6 → Rect 6 H) := by
      rcases m with m | m
      · exact m
      · exact ⟨m.1.trans c.le, fun e => absurd e (m.1.trans_lt c).ne⟩
    exact ⟨key.1, key.2, fun h => BallsConc.rect_P hr h⟩
  · intro h
    have c := (cmp r hr).2 h
    have key : P r H ≤ P r shared ∧
        (P r H = P r shared → Copy shared H ∨ Copy shared (transposed H)) := by
      rcases m with m | m
      · exact ⟨m.1.trans c.le, fun e => absurd e (m.1.trans_lt c).ne⟩
      · exact m
    exact ⟨key.1, key.2, fun h => BallsConc.copy_P hr h⟩

end FiniteMath.Verification.BallsFourthPattern
