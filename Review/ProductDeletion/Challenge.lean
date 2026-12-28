module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Rank protection and the weaker condition on pairs of columns

A deletion of fewer than l rows is allowed to be empty. All ranks
are real. The row side is at least as large as the column side. -/

noncomputable section
namespace FiniteMath.Verification.ProductDeletion

open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

def Distinct (u : I → J → ℝ) : Prop :=
  (∀ i j, (∀ x, u i x = u j x) → i = j) ∧ (∀ i j, ¬ ∀ x, u i x = -u j x)

def remaining (M : Matrix I J ℝ) (E : Finset I) :=
  M.submatrix (Subtype.val : ↥(Eᶜ : Finset I) → I) id

def Preserve (M : Matrix I J ℝ) (l : ℕ) : Prop :=
  ∀ E : Finset I, E.card < l → (remaining M E).rank = M.rank

def Same (M : Matrix I J ℝ) (E : Finset I) (j k : J) : Prop :=
  ∃ b : Bool, ∀ i : ↥(Eᶜ : Finset I), M i.val j = if b then -M i.val k else M i.val k

def Separate (M : Matrix I J ℝ) (l : ℕ) : Prop :=
  ∀ E : Finset I, E.card < l → ∀ j k, k ≠ j → ¬ Same M E j k

def products (h l : ℕ) (weaker : Bool) : Set ℕ :=
  {p | ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (M : Matrix X Y ℝ),
    (∀ i j, M i j = 1 ∨ M i j = -1) ∧ Distinct M.row ∧ Distinct M.col ∧ M.rank = h+1 ∧
    h+1 < Fintype.card Y ∧ Fintype.card Y ≤ Fintype.card X ∧
    (if weaker then Separate M l else Preserve M l) ∧
    p = Fintype.card X * Fintype.card Y}

def cutoff (h t : ℕ) := max ((h+2)*3*2^(h-2)) ((2*h-t)*(2^(h-1)+2^t))

/-- A single common set of deleted rows works for all but at most t−1
columns. The partner need not be unique. -/
theorem common (M : Matrix I J ℝ) (h t : ℕ)
    (hs : 5 ≤ h) (ht : 1 ≤ t) (room : t+2 ≤ h)
    (sgn : ∀ i j, M i j = 1 ∨ M i j = -1) (hr : Distinct M.row) (hc : Distinct M.col)
    (rank : M.rank ≤ h+1) (large : h+2 ≤ Fintype.card J)
    (order : Fintype.card J ≤ Fintype.card I)
    (big : cutoff h t < Fintype.card I * Fintype.card J) :
    ∃ E : Finset I, E.card ≤ 2^(t-1) ∧
      (univ.filter fun j => ¬ ∃ k, k ≠ j ∧ Same M E j k).card ≤ t-1 := by
  sorry

/-- Exact feasibility, including attainment at the last allowed length. -/
theorem feasible (h l : ℕ) (hs : 5 ≤ h) (pos : 1 ≤ l) (weaker : Bool) :
    (products h l weaker).Nonempty ↔ l ≤ 2^(h-2) := by
  sorry

/-- Both requirements give exactly the same maximum on every plateau. -/
theorem sharp (h t l : ℕ) (hs : 5 ≤ h) (ht : 1 ≤ t) (room : t+2 ≤ h)
    (low : 2^(t-1) < l) (high : l ≤ 2^t) :
    IsGreatest (products h l false) (cutoff h t) ∧
    IsGreatest (products h l true) (cutoff h t) := by
  sorry

/-- Location of the crossover on the whole feasible range. -/
theorem crossover (h t : ℕ) (hs : 5 ≤ h) (ht : 1 ≤ t) (room : t+2 ≤ h) :
    cutoff h t =
      if 2*t+6 ≤ h then (2*h-t)*(2^(h-1)+2^t) else (h+2)*3*2^(h-2) := by
  sorry

end FiniteMath.Verification.ProductDeletion
