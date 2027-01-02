module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Review.BallsPicturesProof.Basic

@[expose] public section

/-! # Around the three centers

Companion to Paper 8, The largest rank balls in regular binary matrices: the statements in the abstract, in
Section 1 with its caveats and in Section 4 that Theorem 1.1, Theorem 3.1 and the exact counts at radius one
do not contain word for word. Except in `no_two_blocks` the line sums are n/2. -/

noncomputable section
namespace FiniteMath.Verification.BallsPictures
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

/-- The errors of the signs (-1)^σ, (-1)^τ: cells with a one at equal signs or a zero at opposite signs. -/
def errors {n : ℕ} (X : Table n) (σ τ : Fin n → Bool) : Finset (Fin n × Fin n) :=
  {c | X c.1 c.2 ≠ xor (σ c.1) (τ c.2)}

/-- Select every row and every column independently with probability 1/2. This is the chance that no cell
of H has both its lines selected. -/
def chance {n : ℕ} (H : Finset (Fin n × Fin n)) : ℝ :=
  (#{p : Finset (Fin n) × Finset (Fin n) | ∀ e ∈ H, ¬ (e.1 ∈ p.1 ∧ e.2 ∈ p.2)} : ℝ) / 4 ^ n

/-- Abstract: at every fixed radius and all large even orders a single switch from X₀ leaves less than half
as many choices. -/
theorem less_than_half {r : ℕ} (hr : 1 ≤ r) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    2 * #(ball r (X n 2)) < #(ball r (X n 0)) := by
  obtain ⟨N, h⟩ := _root_.BallsPictures.less_than_half hr
  refine ⟨2 * N, fun n hn ev => ?_⟩
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp ev
  exact h m (by omega)

/-- Caveats: in order six X₄ and X₂ agree up to column permutations, when the switch of X₂ uses the two rows
that X₄ leaves alone. With the first row of each block turned in X₂ one also permutes the rows. -/
theorem order_six :
    (∃ f : Equiv.Perm (Fin 6), ∀ i j, X 6 4 i j =
      if (i = 2 ∨ i = 5) ∧ (f j = 0 ∨ f j = 3) then !center 6 i (f j) else center 6 i (f j)) ∧
    ∃ e f : Equiv.Perm (Fin 6), ∀ i j, X 6 4 i j = X 6 2 (e i) (f j) := ⟨⟨Equiv.swap 0 3, by decide⟩, ⟨Equiv.swap 0 2 * Equiv.swap 3 5, Equiv.swap 0 3, by decide⟩⟩

/-- Caveats: at radius n - 1 the ball at every center is the whole space of half-full tables. -/
theorem whole_space {n : ℕ} {Y : Table n} (hY : Half Y) : ball (n - 1) Y = ({Z | Half Z} : Finset (Table n)) := _root_.BallsPictures.whole hY

/-- Section 1.1: select the two rows and two columns of a switch independently with probability 1/2 each. In 7
of the 16 cases no changed cell has both its lines selected. -/
theorem four_cells : #{p : Finset (Fin 2) × Finset (Fin 2) | ∀ i j, ¬ (i ∈ p.1 ∧ j ∈ p.2)} = 7 := by decide

/-- Section 1.1: at every half-full table, for signs with as few errors as possible, the chance of avoiding all
errors is the fraction of the largest ball at radius one, up to C/n. -/
theorem radius_one : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → Even n → ∀ Y : Table n, Half Y → ∀ σ τ : Fin n → Bool,
    (∀ σ' τ', #(errors Y σ τ) ≤ #(errors Y σ' τ')) →
    |(#(ball 1 Y) : ℝ) / #(ball 1 (center n)) - chance (errors Y σ τ)| ≤ C / n := _root_.BallsPictures.radius_one

/-- Section 1.1: with all line sums d and 2d < n < 3d there are no two all-one diagonal blocks of side d. -/
theorem no_two_blocks {n d : ℕ} (h1 : 2 * d < n) (h2 : n < 3 * d) (Y : Table n)
    (rows : ∀ i, #{j | Y i j = true} = d) (cols : ∀ j, #{i | Y i j = true} = d) :
    ¬ ∃ R R' C C' : Finset (Fin n), #R = d ∧ #R' = d ∧ #C = d ∧ #C' = d ∧ Disjoint R R' ∧ Disjoint C C' ∧
      (∀ i ∈ R, ∀ j ∈ C, Y i j = true) ∧ ∀ i ∈ R', ∀ j ∈ C', Y i j = true := fun ⟨R, R', C, C', hR, hR', hC, hC', dR, dC, f, f'⟩ =>
    _root_.BallsPictures.no_two_blocks h1 h2 Y rows cols R R' C C' hR hR' hC hC' dR dC f f'

/-- Section 4: distinct sign products disagree in at least n cells. -/
theorem products_far {n : ℕ} (σ τ σ' τ' : Fin n → Bool) :
    (∀ i j, xor (σ i) (τ j) = xor (σ' i) (τ' j)) ∨
      n ≤ #{c : Fin n × Fin n | xor (σ c.1) (τ c.2) ≠ xor (σ' c.1) (τ' c.2)} := _root_.BallsPictures.products_far σ τ σ' τ'

end FiniteMath.Verification.BallsPictures
