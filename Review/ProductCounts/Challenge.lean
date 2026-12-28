module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Entrywise classification and exact labelled counts above the second cutoff

Every label is retained. Row and column signs and permutations
give different matrices when they change at least one entry. -/

noncomputable section
namespace FiniteMath.Verification.ProductCounts

open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

def Distinct (u : I → J → ℝ) : Prop :=
  (∀ i j, (∀ x, u i x = u j x) → i = j) ∧ (∀ i j, ¬ ∀ x, u i x = -u j x)

def remaining (M : Matrix I J ℝ) (E : Finset I) :=
  M.submatrix (Subtype.val : ↥(Eᶜ : Finset I) → I) id

def Admissible (M : Matrix I J ℝ) (h : ℕ) : Prop :=
  (∀ i j, M i j = 1 ∨ M i j = -1) ∧ Distinct M.row ∧ Distinct M.col ∧
  M.rank = h+1 ∧ h+1 < Fintype.card J ∧ Fintype.card J ≤ Fintype.card I

def cutoff (h : ℕ) := max ((h+2)*3*2^(h-2)) ((2*h-2)*(2^(h-1)+4))

def Drops (M : Matrix I J ℝ) (E : Finset I) := (remaining M E).rank < M.rank

def Minimal (M : Matrix I J ℝ) (E : Finset I) : Prop :=
  Drops M E ∧ ∀ F : Finset I, F ⊂ E → ¬ Drops M F

/-- Projective sign words, fixing the sign at position zero. -/
abbrev Word (h : ℕ) := {v : Fin h → Bool // ∀ i, i.val = 0 → v i = false}

def flip (b : Bool) (x : ℝ) := if b then -x else x

def paired {h : ℕ} (u : J ↪ Fin h × Bool) (j : J) : Prop :=
  ∃ k, k ≠ j ∧ (u k).1 = (u j).1

/-- Columns use distinct slots. A coordinate can appear twice.
Off E we read a signed word. On E all pairs have a common
pattern, with the single coordinate distinguishing a second row. -/
def construct (E : Finset I) (z : I) (h : ℕ) (u : J ↪ Fin h × Bool)
    (w : ↥(Eᶜ : Finset I) ↪ Word h) (r : I → Bool) (c : J → Bool) : Matrix I J ℝ :=
  Matrix.of fun i j => flip (c j) (flip (r i)
    (if hi : i ∈ E then
       flip (if i = z ∨ paired u j then false else true) 1
     else flip (u j).2 (flip ((w ⟨i,mem_compl.mpr hi⟩).val (u j).1) 1)))

def family (X Y : Type) [Fintype X] [Fintype Y] (h e : ℕ) :=
  {M : Matrix X Y ℝ | Admissible M h ∧ ∃ E : Finset X, E.card = e ∧ Minimal M E}

/-- Every such matrix is produced by the construction and conversely. -/
theorem classify (M : Matrix I J ℝ) (E : Finset I) (z : I) (h : ℕ)
    (hs : 5 ≤ h) (cols : Fintype.card J = 2*h-1 ∨ Fintype.card J = 2*h)
    (high : cutoff h < Fintype.card I * Fintype.card J)
    (hz : z ∈ E) (small : E.card ≤ 2) (one : Fintype.card J = 2*h → E.card = 1) :
    (Admissible M h ∧ Minimal M E) ↔ ∃ u w r c, construct E z h u w r c = M := by
  sorry

/-- Falling factorials count ordered injections. The formula automatically
vanishes when the number of ordinary rows exceeds the projective cube. -/
theorem count (h e : ℕ) (hs : 5 ≤ h)
    (cols : Fintype.card J = 2*h-1 ∨ Fintype.card J = 2*h)
    (high : cutoff h < Fintype.card I * Fintype.card J)
    (low : 1 ≤ e) (small : e ≤ 2) (one : Fintype.card J = 2*h → e = 1) :
    (family I J h e).Finite ∧
    h.factorial * 2^(h+1) * (family I J h e).ncard =
      (Fintype.card I).choose e * ((2*h).descFactorial (Fintype.card J) *
        (2^(h-1) : ℕ).descFactorial (Fintype.card I-e) * 2^(Fintype.card I+Fintype.card J)) := by
  sorry

/-- The two possible exceptional sizes occur in the ratio 1 to 64. -/
theorem rank_nine (rows : Fintype.card I = 129) (cols : Fintype.card J = 15) :
    0 < (family I J 8 1).ncard ∧ (family I J 8 2).ncard = 64 * (family I J 8 1).ncard := by
  sorry

end FiniteMath.Verification.ProductCounts
