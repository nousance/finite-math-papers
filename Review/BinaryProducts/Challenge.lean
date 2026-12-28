module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # The hierarchy for binary scalar products

The two thresholds are doubled, including at level zero. -/

noncomputable section
namespace FiniteMath.Verification.BinaryProducts

variable {d : ℕ}

theorem finite (A B : Set (Fin d → ℝ))
    (hb : Submodule.span ℝ B = ⊤)
    (pairs : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1) :
    A.Finite := by
  sorry

/-- Conjecture 1 of Kupavskii and Tsarev. -/
theorem hierarchy (A B : Set (Fin d → ℝ))
    (ha : Submodule.span ℝ A = ⊤) (hb : Submodule.span ℝ B = ⊤)
    (pairs : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1)
    (k : ℕ) (hk : k ≤ d)
    (a : 2^k*(d-k+2) < 2*A.ncard) (b : 2^k*(d-k+2) < 2*B.ncard) :
    A.ncard * B.ncard ≤ (2^(d-k)+k)*2^k*(d-k+1) := by
  sorry

/-- Spanning witnesses for the product, also at parameters where
one of the sizes fails the strict test. -/
theorem construction (d k : ℕ) (hk : k ≤ d) :
    ∃ A B : Set (Fin d → ℝ), Submodule.span ℝ A = ⊤ ∧ Submodule.span ℝ B = ⊤ ∧
      (∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1) ∧
      A.ncard = 2^(d-k)+k ∧ B.ncard = (d-k+1)*2^k := by
  sorry

def Distinct {I J : Type} (u : I → J → ℝ) : Prop :=
  (∀ i j, (∀ x, u i x = u j x) → i = j) ∧ (∀ i j, ¬ ∀ x, u i x = -u j x)

variable {I J : Type} [Fintype I] [Fintype J]

/-- Level zero holds without any size tests. -/
theorem unconditional (M : Matrix I J ℝ) (signs : ∀ i j, M i j = 1 ∨ M i j = -1)
    (rows : Distinct M.row) (cols : Distinct M.col) (r : ℕ) (rank : M.rank ≤ r) :
    2 * (Fintype.card I * Fintype.card J) ≤ r*2^r := by
  sorry

/-- The sign formulation uses an upper bound on the real rank. -/
theorem signs (M : Matrix I J ℝ) (signs : ∀ i j, M i j = 1 ∨ M i j = -1)
    (rows : Distinct M.row) (cols : Distinct M.col)
    (r k : ℕ) (hk : k < r) (rank : M.rank ≤ r)
    (a : (r-k+1)*2^k < 2*Fintype.card I) (b : (r-k+1)*2^k < 2*Fintype.card J) :
    Fintype.card I * Fintype.card J ≤ (r-k)*(2^(r-k-1)+k)*2^k := by
  sorry

end FiniteMath.Verification.BinaryProducts
