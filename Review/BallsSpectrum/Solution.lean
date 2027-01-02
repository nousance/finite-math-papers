module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Review.BallsSpectrumProof.Rectangles

@[expose] public section

/-! # Which fractions of the maximum can survive?

Companion to Paper 8, The largest rank balls in regular binary matrices, Theorem 5.1 with display (7). The
order n is even and every line of the center is half full. S is the set of limits of B_r(X) / B_r(X₀) as the
order tends to infinity with the center allowed to vary. -/

noncomputable section
namespace FiniteMath.Verification.BallsSpectrum
open Finset
open scoped Classical

open Matrix Filter Topology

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

/-- X₀: two all-one diagonal blocks of side n/2 and zeros elsewhere. -/
def center (n : ℕ) : Table n := fun i j => decide (i.val < n / 2 ↔ j.val < n / 2)

/-- S₀ = S: the limits of B_r(X) / B_r(X₀) along half-full tables X whose even orders tend to infinity. -/
def Limits (r : ℕ) : Set ℝ :=
  {x | ∃ (n : ℕ → ℕ) (X : ∀ k, Table (n k)), Tendsto n atTop atTop ∧ (∀ k, Even (n k)) ∧ (∀ k, Half (X k)) ∧
    Tendsto (fun k => (#(ball r (X k)) : ℝ) / #(ball r (center (n k)))) atTop (𝓝 x)}

/-- S_{j+1}: the limits of sequences of distinct elements of S_j. -/
def Derived (r : ℕ) : ℕ → Set ℝ
  | 0 => Limits r
  | j + 1 => {x | ∃ u : ℕ → ℝ, Function.Injective u ∧ (∀ k, u k ∈ Derived r j) ∧ Tendsto u atTop (𝓝 x)}

/-- The letters 0, e₁, ..., e_r. -/
def A (r : ℕ) : Finset (Fin r → ℕ) := insert 0 (univ.image fun i => Pi.single i 1)

/-- The cube {0, 1}^r. -/
def Q (r : ℕ) : Finset (Fin r → ℕ) := Fintype.piFinset fun _ => {0, 1}

/-- The probability that all edges of G get scalar product zero and that the marked rows R and the marked
columns C get the letter zero, with independent uniform row letters from S and column letters from T. -/
def marked {r a b : ℕ} (S T : Finset (Fin r → ℕ)) (G : Finset (Fin a × Fin b)) (R : Finset (Fin a))
    (C : Finset (Fin b)) : ℝ :=
  (#{p ∈ Fintype.piFinset (fun _ : Fin a => S) ×ˢ Fintype.piFinset (fun _ : Fin b => T) |
      (∀ e ∈ G, p.1 e.1 ⬝ᵥ p.2 e.2 = 0) ∧ (∀ i ∈ R, p.1 i = 0) ∧ ∀ j ∈ C, p.2 j = 0} : ℝ) /
    ((#S : ℝ) ^ a * (#T : ℝ) ^ b)

/-- P(G; R, C): the average over the two orientations. -/
def P {a b : ℕ} (r : ℕ) (G : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b)) : ℝ :=
  (marked (A r) (Q r) G R C + marked (Q r) (A r) G R C) / 2

/-- A list of signs. -/
def Signs {n : ℕ} (σ : Fin n → ℝ) : Prop := ∀ i, σ i = 1 ∨ σ i = -1

/-- The first rule: the neighbors of each vertex have sign sum zero. -/
def Balanced {a b : ℕ} (G : Finset (Fin a × Fin b)) (σ : Fin a → ℝ) (τ : Fin b → ℝ) : Prop :=
  (∀ i, ∑ j with (i, j) ∈ G, τ j = 0) ∧ ∀ j, ∑ i with (i, j) ∈ G, σ i = 0

/-- The second rule: the marked set is empty or contains both signs. -/
def BothSigns {a : ℕ} (σ : Fin a → ℝ) (R : Finset (Fin a)) : Prop :=
  R = ∅ ∨ (∃ i ∈ R, σ i = 1) ∧ ∃ i ∈ R, σ i = -1

/-- x = P(G; R, C) for a finite graph with signs and marks under the two rules, where
h = (|R| - 1)₊ + (|C| - 1)₊ is at least j. The subtractions are truncated at zero. -/
def Represented (r j : ℕ) (x : ℝ) : Prop :=
  ∃ (a b : ℕ) (G : Finset (Fin a × Fin b)) (σ : Fin a → ℝ) (τ : Fin b → ℝ) (R : Finset (Fin a)) (C : Finset (Fin b)),
    Signs σ ∧ Signs τ ∧ Balanced G σ τ ∧ BothSigns σ R ∧ BothSigns τ C ∧ j ≤ (#R - 1) + (#C - 1) ∧ x = P r G R C

/-- Theorem 5.1: S_j consists of zero and the probabilities with h ≥ j. -/
theorem spectrum {r : ℕ} (hr : 1 ≤ r) (j : ℕ) : Derived r j = {0} ∪ {x | Represented r j x} := by
  have e : ∀ j, Derived r j = BallsSpec.SS r j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change {x | ∃ u : ℕ → ℝ, Function.Injective u ∧ (∀ k, u k ∈ Derived r j) ∧ Tendsto u atTop (𝓝 x)} = _
      rw [ih]; rfl
  rw [e]; exact Set.ext fun x => BallsSpec.spectrum hr j x

/-- Theorem 5.1: every limit is rational. -/
theorem rational {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : x ∈ Limits r) : ∃ q : ℚ, (q : ℝ) = x := BallsSpec.rational hr hx

/-- Theorem 5.1, display (7). For j = 1 this is the largest accumulation point of S. -/
theorem derived_max {r : ℕ} (hr : 1 ≤ r) {j : ℕ} (hj : 1 ≤ j) :
    IsGreatest (Derived r j) (((1 / ((r : ℝ) + 1)) ^ (j + 1) + (1 / 2) ^ (r * (j + 1))) / 2) := by
  have e : ∀ j, Derived r j = BallsSpec.SS r j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change {x | ∃ u : ℕ → ℝ, Function.Injective u ∧ (∀ k, u k ∈ Derived r j) ∧ Tendsto u atTop (𝓝 x)} = _
      rw [ih]; rfl
  rw [e]; exact BallsSpec.largest_value hr hj

/-- The introduction to the theorem: the values of P on the j × 2 rectangles with j = 2k even are infinitely many
different elements of S, and they decrease to the largest accumulation point. -/
theorem rectangles {r : ℕ} (hr : 1 ≤ r) :
    (∀ k, 1 ≤ k → P r (univ : Finset (Fin (2 * k) × Fin 2)) ∅ ∅ ∈ Limits r) ∧
    StrictAnti (fun k : ℕ => P r (univ : Finset (Fin (2 * k) × Fin 2)) ∅ ∅) ∧
    Tendsto (fun k : ℕ => P r (univ : Finset (Fin (2 * k) × Fin 2)) ∅ ∅) atTop
      (𝓝 (((1 / ((r : ℝ) + 1)) ^ 2 + (1 / 4) ^ r) / 2)) := BallsSpec.rectangles hr

end FiniteMath.Verification.BallsSpectrum
