module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Even
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.DiagonalCommonRowProof.Common

@[expose] public section

/-! # The common row and the remaining rectangle

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Section 5.1. In a uniform binary square with n/2 ones in every
row and column, condition on the event F that the first t/2 rows coincide and the next t/2 rows are their complement. Then the
common row is uniform among all rows with n/2 ones, the remaining n - t rows form a uniform regular table, and the two are
independent. Here n = t + N. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalCommonRow
open Finset
open scoped Classical

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The probability of E for a uniform regular table. -/
def pr (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{H : Fin m → Fin n → Bool | Regular d e H ∧ E H} : ℝ) / #{H : Fin m → Fin n → Bool | Regular d e H}

/-- The event F: the first t/2 rows coincide and the next t/2 rows are their complement. -/
def Repeated {n : ℕ} (t : ℕ) (H : Fin n → Fin n → Bool) : Prop :=
  (∀ i i' : Fin n, (i : ℕ) < t / 2 → (i' : ℕ) < t / 2 → H i = H i') ∧
    ∀ i i' : Fin n, (i : ℕ) < t / 2 → t / 2 ≤ (i' : ℕ) → (i' : ℕ) < t → ∀ j, H i' j = !H i j

/-- Given F, the probability that the first row lies in A and the last N rows lie in Q is the product of the share of A among
the rows with n/2 ones and the share of Q among the N x n tables with row sums n/2 and column sums N/2. -/
theorem common_row {t N : ℕ} (ht : Even t) (hN : Even N) (h2 : 0 < t)
    (hF : 0 < pr (t + N) (t + N) ((t + N) / 2) ((t + N) / 2) (Repeated t))
    (A : (Fin (t + N) → Bool) → Prop) (Q : (Fin N → Fin (t + N) → Bool) → Prop) :
    pr (t + N) (t + N) ((t + N) / 2) ((t + N) / 2)
        (fun H => Repeated t H ∧ A (H (Fin.castAdd N ⟨0, h2⟩)) ∧ Q (fun i => H (Fin.natAdd t i))) /
      pr (t + N) (t + N) ((t + N) / 2) ((t + N) / 2) (Repeated t) =
    (#{u : Fin (t + N) → Bool | #{j | u j = true} = (t + N) / 2 ∧ A u} : ℝ) / (t + N).choose ((t + N) / 2) *
      ((#{G : Fin N → Fin (t + N) → Bool | Regular ((t + N) / 2) (N / 2) G ∧ Q G} : ℝ) /
        #{G : Fin N → Fin (t + N) → Bool | Regular ((t + N) / 2) (N / 2) G}) := by
  obtain ⟨s, rfl⟩ := ht
  obtain ⟨q, rfl⟩ := hN
  have hs : 1 ≤ s := by omega
  have e1 : (s + s + (q + q)) / 2 = s + q := by omega
  have e2 : (q + q) / 2 = q := by omega
  rw [e1] at hF
  rw [e1, e2]
  exact _root_.DiagonalRepeated.common hs h2 hF A Q

end FiniteMath.Verification.DiagonalCommonRow

#print axioms FiniteMath.Verification.DiagonalCommonRow.common_row
