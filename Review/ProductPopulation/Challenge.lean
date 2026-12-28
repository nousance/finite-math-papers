module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Labelled rectangles at every feasible deletion length

A type is an observed label up to reversal of all its signs.
The axis with more types must survive deletion of fewer than l types.
In a tie both axes are tested. -/

noncomputable section
namespace FiniteMath.Verification.ProductPopulation

open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

def Distinct (u : I → J → ℝ) : Prop :=
  (∀ i j, (∀ x, u i x = u j x) → i = j) ∧ (∀ i j, ¬ ∀ x, u i x = -u j x)

def remaining (M : Matrix I J ℝ) (E : Finset I) :=
  M.submatrix (Subtype.val : ↥(Eᶜ : Finset I) → I) id

def Preserve (M : Matrix I J ℝ) (l : ℕ) : Prop :=
  ∀ E : Finset I, E.card < l → (remaining M E).rank = M.rank

def available (m n r l : ℕ) : Set ℕ :=
  {p | ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (X : Matrix U V ℝ),
    (∀ i j, X i j = 1 ∨ X i j = -1) ∧ Distinct X.row ∧ Distinct X.col ∧ X.rank = r ∧
    r < Fintype.card U ∧ r < Fintype.card V ∧
    (Fintype.card V ≤ Fintype.card U → Preserve X l) ∧
    (Fintype.card U ≤ Fintype.card V → Preserve X.transpose l) ∧
    p = (Fintype.card U)^m * (Fintype.card V)^n}

def score (m n r t : ℕ) :=
  max ((3*2^(r-3))^m * (r+1)^n) ((2^(r-2)+2^t)^m * (2*(r-1)-t)^n)

def Window (r l t : ℕ) :=
  t+3 ≤ r ∧ 1 ≤ l ∧ l ≤ 2^t ∧ (0 < t → 2^(t-1) < l)

/-- A two-endpoint maximum at every aspect ratio. -/
theorem optimum (m n r l t : ℕ) (hs : 6 ≤ r) (w : Window r l t)
    (order : n ≤ m) (pos : 0 < n) :
    IsGreatest (available m n r l) (score m n r t) := by
  sorry

def flip (s : Bool) (x : ℝ) := if s then -x else x

def types (X : Matrix I J ℝ) : Setoid I where
  r i j := ∃ s : Bool, ∀ k, X i k = flip s (X j k)
  iseqv := {
    refl := fun i => ⟨false,fun _ => rfl⟩
    symm := by
      rintro i j ⟨s,h⟩
      exact ⟨s,fun k => by rw [h]; cases s <;> simp [flip]⟩
    trans := by
      rintro i j k ⟨s,h⟩ ⟨t,g⟩
      exact ⟨s ^^ t,fun a => by rw [h,g]; cases s <;> cases t <;> simp [flip]⟩
  }

abbrev Types (X : Matrix I J ℝ) := Quotient (types X)

def number (X : Matrix I J ℝ) := Fintype.card (Types X)

def Safe (X : Matrix I J ℝ) (l : ℕ) :=
  ∀ E : Finset (Types X), E.card < l →
    (X.submatrix (Subtype.val : {i : I // Quotient.mk (types X) i ∉ E} → I) id).rank = X.rank

def Good (X : Matrix I J ℝ) (r l : ℕ) :=
  (∀ i j, X i j = 1 ∨ X i j = -1) ∧ X.rank = r ∧ r < number X ∧ r < number X.transpose ∧
  (number X.transpose ≤ number X → Safe X l) ∧ (number X ≤ number X.transpose → Safe X.transpose l)

def population (m n r l : ℕ) := {X : Matrix (Fin m) (Fin n) ℝ | Good X r l}

def cap (r : ℕ) := 2^(r-1)
def mainTerm (m n r t : ℕ) := 2^(m+n)*score m n r t
def overhead (r : ℕ) := (cap r+1)^2*2^(r*cap r)*(2*cap r)^(2*cap r)

/-- The cost of describing the reduced table depends only on the rank. -/
theorem counts (m n r l t : ℕ) (hs : 6 ≤ r) (w : Window r l t)
    (order : n ≤ m) (large : cap r ≤ n) :
    (population m n r l).Finite ∧
    mainTerm m n r t ≤ (2*cap r)^(2*cap r)*(population m n r l).ncard ∧
    (population m n r l).ncard ≤ (cap r+1)^2*2^(r*cap r)*mainTerm m n r t := by
  sorry

def exceptions (m n k r l t : ℕ) :=
  {X ∈ population (m*k) (n*k) r l | (number X)^m * (number X.transpose)^n ≠ score m n r t}

/-- Exponential concentration at each fixed aspect ratio. -/
theorem tail (m n k r l t : ℕ) (hs : 6 ≤ r) (w : Window r l t)
    (order : n ≤ m) (large : cap r ≤ n*k) :
    (exceptions m n k r l t).ncard * score m n r t ^ k ≤
      overhead r * (score m n r t - 1)^k * (population (m*k) (n*k) r l).ncard := by
  sorry

def outcome (X : Matrix I J ℝ) (a b d : ℕ) :=
  ((number X = a ∧ number X.transpose = b) ∨ (number X = b ∧ number X.transpose = a)) ∧
  ∀ u, Good X 6 u ↔ u ≤ d

def misses (n l a b d : ℕ) := {X ∈ population n n 6 l | ¬outcome X a b d}

/-- The two leading sizes and the two changes of exponential rate at rank six.
The two populations compared are nonempty, and deletion costs count types. -/
theorem six (n : ℕ) (hn : 32 ≤ n) :
    0 < (population n n 6 1).ncard ∧ 0 < (population n n 6 2).ncard ∧
    (misses n 1 17 10 1).ncard * 170^n ≤
      overhead 6 * 168^n * (population n n 6 1).ncard ∧
    (population n n 6 1).ncard * 168^n ≤
      overhead 6 * 170^n * (misses n 1 17 10 1).ncard ∧
    (misses n 2 24 7 8).ncard * 168^n ≤
      overhead 6 * 162^n * (population n n 6 2).ncard ∧
    (population n n 6 2).ncard * 162^n ≤
      overhead 6 * 168^n * (misses n 2 24 7 8).ncard := by
  sorry

end FiniteMath.Verification.ProductPopulation
