module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Low rank on a fixed subspace and the size of a covering catalogue -/

@[expose] public section

namespace FiniteMath.Verification.SymmFixedSpace

open Module

variable {F : Type*} [Field F] {t k e : ℕ} [Fintype F]

/-- The fraction of maps of rank at most e on S is at most
q^(e(k+h)) / q^(kh), with h the dimension of S and q the field size.
Both denominators have been cleared. -/
theorem card_lowRankOn_mul_le (S : Submodule F (Fin t → F)) (k e : ℕ) :
    Nat.card {A : (Fin t → F) →ₗ[F] (Fin k → F) // finrank F (S.map A) ≤ e} *
        Fintype.card F ^ (k * finrank F S) ≤
      Fintype.card F ^ (e * (k + finrank F S)) *
        Nat.card ((Fin t → F) →ₗ[F] (Fin k → F)) := by
  sorry

/-- A covering catalogue contains an eligible space of dimension h for which
q^(kh) ≤ (catalogue size) q^(e(k+h)). In particular the dimensions may vary,
and P can enforce a lower bound on the dimension of each eligible space. -/
theorem exists_pow_le_card_mul_of_cover {ι : Type*} [Fintype ι]
    (S : ι → Submodule F (Fin t → F)) (k e : ℕ) (P : ι → Prop)
    (cover : ∀ A : (Fin t → F) →ₗ[F] (Fin k → F),
      ∃ i, P i ∧ finrank F ((S i).map A) ≤ e) :
    ∃ i, P i ∧ Fintype.card F ^ (k * finrank F (S i)) ≤
      Fintype.card ι * Fintype.card F ^ (e * (k + finrank F (S i))) := by
  sorry

/-- If every map has a low-rank witness saving at least d in the exponent,
the catalogue must contain at least q^d entries. -/
theorem pow_le_card_of_cover {ι : Type*} [Fintype ι]
    (S : ι → Submodule F (Fin t → F)) (k e d : ℕ)
    (cover : ∀ A : (Fin t → F) →ₗ[F] (Fin k → F), ∃ i,
      d + e * (k + finrank F (S i)) ≤ k * finrank F (S i) ∧
      finrank F ((S i).map A) ≤ e) :
    Fintype.card F ^ d ≤ Fintype.card ι := by
  sorry

end FiniteMath.Verification.SymmFixedSpace
