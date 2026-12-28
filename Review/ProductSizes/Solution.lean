module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BinaryProductProof.FrontSetSizes

@[expose] public section

/-! # Which sizes are possible?

The size assertion of Theorem S, Corollary 24, the rank difference and
the bound for two spanning sets. This file does not state the classification
of entries of tables with extremal sizes. -/

noncomputable section
namespace FiniteMath.Verification.ProductSizes

/-- Keep all coordinatewise maximal pairs after each doubling step. -/
def front : ℕ → Set (ℕ × ℕ)
  | 0 => {(1, 1)}
  | m + 1 => {p | Maximal (fun q : ℕ × ℕ =>
      ∃ a b, (a, b) ∈ front m ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b))) p}

def Below (m a b : ℕ) : Prop := ∃ p ∈ front m, a ≤ p.1 ∧ b ≤ p.2

def Distinct {I J : Type} (u : I → J → ℝ) : Prop :=
  (∀ i j, (∀ x, u i x = u j x) → i = j) ∧ (∀ i j, ¬ ∀ x, u i x = -u j x)

def parity {I J : Type} (M : Matrix I J ℝ) : Matrix I J (ZMod 2) :=
  Matrix.of fun i j => if M i j = 0 then 0 else 1

private theorem front_same : ∀ m, front m = SignProjection.Front.front m
  | 0 => rfl
  | m + 1 => by simp only [front, SignProjection.Front.front, front_same m]

private theorem below_iff {m a b : ℕ} : Below m a b ↔ SignProjection.Front.Below m (a,b) := by
  unfold Below SignProjection.Front.Below
  rw [front_same]
  rfl

/-- Rank is exact. Zero rows and columns are optional. -/
theorem sizes (m a b : ℕ) :
    (∃ M : Matrix (Fin a) (Fin b) ℝ, M.rank = m ∧ (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      Function.Injective M.row ∧ Function.Injective M.col) ↔
    m ≤ a ∧ m ≤ b ∧ Below m a b := by
  rw [below_iff]
  exact SignProjection.Front.Parity.possible_sizes

#print axioms sizes

/-- Forbidding the zero types costs one place each. -/
theorem basic (m a b : ℕ) :
    (∃ M : Matrix (Fin a) (Fin b) ℝ, M.rank = m ∧ (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      Function.Injective M.row ∧ Function.Injective M.col ∧
      (∀ i, M.row i ≠ 0) ∧ (∀ j, M.col j ≠ 0)) ↔
    m ≤ a ∧ m ≤ b ∧ Below m (a+1) (b+1) := by
  rw [below_iff]
  exact SignProjection.Front.Parity.basic_sizes

#print axioms basic

/-- For signs, equal and opposite lines are both excluded. -/
theorem signs (m a b : ℕ) :
    (∃ M : Matrix (Fin a) (Fin b) ℝ, M.rank = m+1 ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      Distinct M.row ∧ Distinct M.col) ↔
    m+1 ≤ a ∧ m+1 ≤ b ∧ Below m a b := by
  rw [below_iff]
  exact SignProjection.Front.Parity.sign_sizes

#print axioms signs

/-- The same frontier element allows both increases simultaneously. -/
theorem rank_loss {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (bits : ∀ i j, M i j = 0 ∨ M i j = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col) :
    (parity M).rank ≤ M.rank ∧
    Below M.rank (Fintype.card I + (M.rank - (parity M).rank))
      (Fintype.card J + (M.rank - (parity M).rank)) := by
  rw [below_iff]
  exact SignProjection.Front.Parity.size_with_loss M bits rows cols

#print axioms rank_loss

/-- Necessary conditions at a maximal pair of sizes. -/
theorem at_maximum {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (bits : ∀ i j, M i j = 0 ∨ M i j = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (maximal : (Fintype.card I, Fintype.card J) ∈ front M.rank) :
    (parity M).rank = M.rank ∧ (∃ i, M.row i = 0) ∧ (∃ j, M.col j = 0) := by
  rw [front_same] at maximal
  exact ⟨SignProjection.Front.Parity.no_loss M bits rows cols maximal,
    SignProjection.Front.Parity.origins M bits rows cols maximal⟩

#print axioms at_maximum

/-- The two sets need no triangular subconfiguration or origin assumption. -/
theorem sets {m : ℕ} (A B : Set (Fin m → ℝ))
    (spanA : Submodule.span ℝ A = ⊤) (spanB : Submodule.span ℝ B = ⊤)
    (bits : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1) :
    A.Finite ∧ B.Finite ∧ Below m (insert 0 A).ncard (insert 0 B).ncard := by
  rw [below_iff]
  exact SignProjection.Front.Parity.sets spanA spanB bits

#print axioms sets

end FiniteMath.Verification.ProductSizes
