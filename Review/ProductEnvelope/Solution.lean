module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BinaryProductProof.EnvelopeSharp

@[expose] public section

/-! # Sign tables with few column types

At rank r with r+j column types there are at most 2^(r-2)(1+2^(-j)) row
types. The bounds are multiplied out to avoid negative powers. -/

noncomputable section
namespace FiniteMath.Verification.ProductEnvelope

def Distinct {I J : Type} (u : I → J → ℝ) : Prop :=
  (∀ i j, (∀ x, u i x = u j x) → i = j) ∧ (∀ i j, ¬ ∀ x, u i x = -u j x)

/-- The bound for every j. The rank may be smaller than r. -/
theorem bound {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (signs : ∀ i j, M i j = 1 ∨ M i j = -1)
    (rows : Distinct M.row) (cols : Distinct M.col)
    (r j : ℕ) (rank : M.rank ≤ r) (width : Fintype.card J = r+j) :
    2^(j+2) * Fintype.card I ≤ 2^r * (2^j+1) := by
  exact SignProjection.few_columns M signs rows cols r j rank width

#print axioms bound

/-- Heights of reduced sign tables of rank r with b column types. -/
def heights (r b : ℕ) : Set ℕ :=
  {a | ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (M : Matrix I J ℝ),
    (∀ i j, M i j = 1 ∨ M i j = -1) ∧ Distinct M.row ∧ Distinct M.col ∧
    M.rank = r ∧ Fintype.card J = b ∧ Fintype.card I = a}

/-- Equality for every j up to r-2. -/
theorem sharp (r j : ℕ) (small : j+2 ≤ r) :
    IsGreatest (heights r (r+j)) (2^(r-2) + 2^(r-2-j)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le small
  have e₁ : j+2+m-2 = j+m := by omega
  have e₂ : j+m-j = m := by omega
  rw [e₁,e₂]
  constructor
  · refine ⟨_,_,inferInstance,inferInstance,SignProjection.Star.table j m,
      fun _ _ => SignProjection.Star.sign_isSign _,SignProjection.Star.rows_reduced,
      SignProjection.Star.cols_reduced,?_,?_,SignProjection.Star.card_rows⟩
    · rw [SignProjection.Star.rank_eq]; omega
    · rw [SignProjection.Star.card_cols]; omega
  · rintro _ ⟨I,J,_,_,M,sg,hr,hc,rank,width,rfl⟩
    have h := SignProjection.few_columns M sg hr hc (j+2+m) j rank.le width
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(j+2) by positivity)
    apply h.trans_eq
    ring

#print axioms sharp

/-- The form for binary scalar products. Neither set has to contain the
origin. With both origins present, B.ncard = d+1+j gives at most
2^(d-1) + 2^(d-1-j) elements of A. -/
theorem binary {d : ℕ} (A B : Set (Fin d → ℝ))
    (ha : Submodule.span ℝ A = ⊤) (hb : Submodule.span ℝ B = ⊤)
    (pairs : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1) :
    2 * A.ncard * 2^B.ncard ≤ 2^d * 2^B.ncard + 2^(2*d+1) := by
  exact SignProjection.binary_envelope A B ha hb pairs

#print axioms binary

end FiniteMath.Verification.ProductEnvelope
