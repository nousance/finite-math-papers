module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Review.BallsLeadersProof.Switches

@[expose] public section

/-! # The fourth largest rank ball among half-full tables

Companion to Paper 8, The largest rank balls in regular binary matrices, Proposition B.1. The order n is
even and all line sums are n/2. B_r(X) is the number of binary tables Y with the individual line sums of X
and rank(Y - X) at most r, X itself included. The first three places belong to X₀, X₂, X₄ (Theorem 1.1,
folder BallsLeaders). Nothing is assumed. -/

noncomputable section
namespace FiniteMath.Verification.BallsFourthPlace
open Finset Matrix
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- Y - X as a real matrix. -/
def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- The tables with the individual line sums of X at rank distance at most r from X. Their number
is B_r(X). -/
def ball {n : ℕ} (r : ℕ) (X : Table n) : Finset (Table n) :=
  {Y : Table n | (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧
    (∀ j, #{i | Y i j = true} = #{i | X i j = true}) ∧ (difference Y X).rank ≤ r}

/-- Every line is half full. -/
def Half {n : ℕ} (X : Table n) : Prop :=
  (∀ i, 2 * #{j | X i j = true} = n) ∧ ∀ j, 2 * #{i | X i j = true} = n

/-- Two all-one diagonal blocks of side n/2 and zeros elsewhere. -/
def center (n : ℕ) : Table n := fun i j => decide (i.val < n / 2 ↔ j.val < n / 2)

/-- X_j for even j: in X₀ = X 0 turn over the j × 2 rectangle of the first j/2 rows and the first
column of each block. -/
def X (n j : ℕ) : Table n := fun i k =>
  if i.val % (n / 2) < j / 2 ∧ k.val % (n / 2) < 1 then !center n i k else center n i k

/-- Equal up to permutations of the rows and of the columns. -/
def Same {n : ℕ} (Y Z : Table n) : Prop := ∃ e f : Equiv.Perm (Fin n), ∀ i j, Y i j = Z (e i) (f j)

/-- Equal up to row and column permutations and transposition. -/
def Equivalent {n : ℕ} (Y Z : Table n) : Prop := Same Y Z ∨ Same (fun j i => Y i j) Z

/-- Turn over the four cells in the rows i, a and the columns c, d. -/
def turn {n : ℕ} (Y : Table n) (i a c d : Fin n) : Table n := fun x y =>
  if (x = i ∨ x = a) ∧ (y = c ∨ y = d) then !Y x y else Y x y

/-- Turning these four cells is a switch: the ones sit exactly at two opposite corners. -/
def Switch {n : ℕ} (Y : Table n) (i a c d : Fin n) : Prop := Y i c = Y a d ∧ Y i d = Y a c ∧ Y i c ≠ Y i d

/-- Z is the result of two switches on X₀ whose rows and columns have exactly one line in common. -/
def TwoSwitches {n : ℕ} (Z : Table n) : Prop := ∃ i a c d i' a' c' d' : Fin n,
  Switch (center n) i a c d ∧ Switch (turn (center n) i a c d) i' a' c' d' ∧
  #(({i, a} : Finset (Fin n)) ∩ {i', a'}) + #(({c, d} : Finset (Fin n)) ∩ {c', d'}) = 1 ∧
  Z = turn (turn (center n) i a c d) i' a' c' d'

/-- Proposition B.1 for r = 1, 2. For all large even n the largest size below that of X₄ is the size at X₆.
It occurs only there, up to row and column permutations and transposition. -/
theorem fourth_small {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 2) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    Half (X n 6) ∧ #(ball r (X n 6)) < #(ball r (X n 4)) ∧
    ∀ Y : Table n, Half Y →
      (#(ball r Y) < #(ball r (X n 4)) → #(ball r Y) ≤ #(ball r (X n 6))) ∧
      (#(ball r Y) = #(ball r (X n 6)) ↔ Equivalent Y (X n 6)) := by
  obtain ⟨N, h⟩ := _root_.BallsLeaders.three (r := r) (by omega)
  obtain ⟨N', h'⟩ := _root_.BallsLeaders.fourth (r := r) (by omega)
  refine ⟨2 * max (max N N') 3, fun n hn ev => ?_⟩
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp ev
  obtain ⟨-, b2, b4, -⟩ := h m (by omega)
  obtain ⟨f0, f1, f2⟩ := h' m (by omega) _ rfl
  have eqv {Y Z : Table (2 * m)} (g : Equivalent Y Z) : #(ball r Y) = #(ball r Z) := _root_.BallsLeaders.ball_equivalent g
  rw [if_pos (by omega)] at f0 f1 f2
  have b2 : #(ball r (X (2 * m) 2)) < #(ball r (X (2 * m) 0)) := b2
  have b4 : #(ball r (X (2 * m) 4)) < #(ball r (X (2 * m) 2)) := b4
  have f1 : #(ball r (X (2 * m) 6)) < #(ball r (X (2 * m) 4)) := f1
  refine ⟨f0, f1, fun Y hY => ?_⟩
  have c : Equivalent Y (X (2 * m) 0) ∨ Equivalent Y (X (2 * m) 2) ∨ Equivalent Y (X (2 * m) 4) ∨
    Equivalent Y (X (2 * m) 6) ∨ #(ball r Y) < #(ball r (X (2 * m) 6)) := f2 Y hY
  rcases c with c | c | c | c | c
  · have := eqv c; exact ⟨fun _ => by omega, fun _ => by omega, eqv⟩
  · have := eqv c; exact ⟨fun _ => by omega, fun _ => by omega, eqv⟩
  · have := eqv c; exact ⟨fun _ => by omega, fun _ => by omega, eqv⟩
  · have := eqv c; exact ⟨fun _ => by omega, fun _ => c, eqv⟩
  · exact ⟨fun _ => by omega, fun _ => by omega, eqv⟩

/-- Proposition B.1 for r ≥ 3. For all large even n the largest size below that of X₄ is the size at any
result of two switches on X₀ that share exactly one line. It occurs only there, up to row and column
permutations and transposition. -/
theorem fourth_large {r : ℕ} (hr : 3 ≤ r) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ∀ F : Table n, TwoSwitches F → Half F ∧ #(ball r F) < #(ball r (X n 4)) ∧
    ∀ Y : Table n, Half Y →
      (#(ball r Y) < #(ball r (X n 4)) → #(ball r Y) ≤ #(ball r F)) ∧
      (#(ball r Y) = #(ball r F) ↔ Equivalent Y F) := by
  obtain ⟨N, h⟩ := _root_.BallsLeaders.three (r := r) (by omega)
  obtain ⟨N', h'⟩ := _root_.BallsLeaders.fourth (r := r) (by omega)
  refine ⟨2 * max (max N N') 3, fun n hn ev F hF => ?_⟩
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp ev
  obtain ⟨-, b2, b4, -⟩ := h m (by omega)
  obtain ⟨f0, f1, f2⟩ := h' m (by omega) _ rfl
  have eqv {Y Z : Table (2 * m)} (g : Equivalent Y Z) : #(ball r Y) = #(ball r Z) := _root_.BallsLeaders.ball_equivalent g
  rw [if_neg (by omega)] at f0 f1 f2
  obtain ⟨i, a, c, d, i', a', c', d', g, g', one, rfl⟩ := hF
  have q := _root_.BallsLeaders.any_switches (by omega) g g' one
  have qs : #(ball r (turn (turn (center (2 * m)) i a c d) i' a' c' d')) = #(ball r (_root_.BallsLeaders.two (2 * m))) := eqv q
  have back {Y : Table (2 * m)} (u : Equivalent Y (_root_.BallsLeaders.two (2 * m))) :
      Equivalent Y (turn (turn (center (2 * m)) i a c d) i' a' c' d') := _root_.BallsLeaders.equiv_trans u (_root_.BallsLeaders.equiv_symm q)
  have b2 : #(ball r (X (2 * m) 2)) < #(ball r (X (2 * m) 0)) := b2
  have b4 : #(ball r (X (2 * m) 4)) < #(ball r (X (2 * m) 2)) := b4
  have f1 : #(ball r (_root_.BallsLeaders.two (2 * m))) < #(ball r (X (2 * m) 4)) := f1
  rw [← qs] at f1
  refine ⟨_root_.BallsLeaders.half_switches g g', f1, fun Y hY => ?_⟩
  have c : Equivalent Y (X (2 * m) 0) ∨ Equivalent Y (X (2 * m) 2) ∨ Equivalent Y (X (2 * m) 4) ∨
    Equivalent Y (_root_.BallsLeaders.two (2 * m)) ∨ #(ball r Y) < #(ball r (_root_.BallsLeaders.two (2 * m))) := f2 Y hY
  rw [← qs] at c
  rcases c with c | c | c | c | c
  · have := eqv c; exact ⟨fun _ => by omega, fun _ => by omega, eqv⟩
  · have := eqv c; exact ⟨fun _ => by omega, fun _ => by omega, eqv⟩
  · have := eqv c; exact ⟨fun _ => by omega, fun _ => by omega, eqv⟩
  · have := eqv (back c); exact ⟨fun _ => by omega, fun _ => back c, eqv⟩
  · exact ⟨fun _ => by omega, fun _ => by omega, eqv⟩

/-- Two such switches exist from order six on. -/
theorem two_switches_exist {n : ℕ} (hn : 6 ≤ n) (ev : Even n) : ∃ F : Table n, TwoSwitches F := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp ev
  obtain ⟨i, a, c, d, a', c', d', h1, h2, h3, h4⟩ := _root_.BallsLeaders.two_is (h := m) (by omega)
  exact ⟨_root_.BallsLeaders.two (2 * m), i, a, c, d, i, a', c', d', h1, h2, h3, h4⟩

end FiniteMath.Verification.BallsFourthPlace
