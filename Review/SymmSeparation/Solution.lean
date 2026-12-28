module

public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# One end per matrix

A large block of small rank forces a principal submatrix of large nullity
inside every sufficiently large pivot. The argument uses only the pivot's
order, so it also works for arbitrary index sets in a nonsymmetric matrix.
-/

namespace FiniteMath.Verification.SymmSeparation

variable {ι K : Type*} [Field K] (A : Matrix ι ι K)

/-- Rank of the principal submatrix on the indices in `S`. -/
noncomputable def principalRank (S : Finset ι) : ℕ :=
  (A.submatrix (fun i : S => i.val) (fun i : S => i.val)).rank

/-- Deleting the same indices from both axes cannot increase rank. -/
theorem principalRank_mono {J S : Finset ι} (h : J ⊆ S) :
    principalRank A J ≤ principalRank A S := by
  let f : J → S := fun i => ⟨i.val, h i.property⟩
  exact (A.submatrix (fun i : S => i.val) (fun i : S => i.val)).rank_submatrix_le f f

/-- The intersection itself witnesses the forced nullity. Retain the actual
number of missed indices, which may be smaller than the complement of `S`. -/
theorem inter_nullity_lower_bound [DecidableEq ι] (B S : Finset ι) :
    B.card - (B \ S).card - principalRank A S ≤
      (B ∩ S).card - principalRank A (B ∩ S) := by
  have hr := principalRank_mono A (Finset.inter_subset_right (s₁ := B) (s₂ := S))
  have hc := Finset.card_inter_add_card_sdiff B S
  omega

variable [Fintype ι]

/-- An end-zero pivot meeting an end-one block has bounded order.
Here `t / 2` is natural division and `d` bounds every principal nullity. -/
theorem card_le_of_principal_nullity (B S : Finset ι) (t d : ℕ)
    (hS : Fintype.card ι - t / 2 ≤ S.card)
    (hB : ∀ J ⊆ B, J.card - principalRank A J ≤ d) :
    B.card ≤ t / 2 + principalRank A S + d := by
  classical
  have hmiss : (B \ S).card ≤ t / 2 := by
    have hu := Finset.card_le_univ (B ∪ S)
    have hd := Finset.card_sdiff_add_card B S
    omega
  have h := (inter_nullity_lower_bound A B S).trans (hB _ Finset.inter_subset_left)
  omega

/-- A single low-rank block excludes end zero for *every* pivot of order
`s` above the separation threshold. -/
theorem one_end_per_matrix (S : Finset ι) (s t r d : ℕ)
    (hS : Fintype.card ι - t / 2 ≤ S.card) (hr : principalRank A S ≤ r)
    (hsep : t / 2 + r + d < s) :
    ¬ ∃ B : Finset ι, B.card = s ∧ ∀ J ⊆ B, J.card - principalRank A J ≤ d := by
  rintro ⟨B, hcard, hB⟩
  have h := card_le_of_principal_nullity A B S t d hS hB
  omega

variable {n : ℕ} (M : Matrix (Fin n) (Fin n) K)

/-- The event `𝓔₁` from the separate branch estimates. Since rank is integral,
the real cutoff `n / 10` is equivalent to its natural floor. -/
def crossingEventOne (t : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = n - t / 2 ∧ principalRank M S ≤ n / 10

/-- At end one the block can be trimmed to the exact order in `𝓔₁`. -/
theorem crossingEventOne_of_block (S : Finset (Fin n)) (t : ℕ)
    (hS : n - t / 2 ≤ S.card) (hr : principalRank M S ≤ n / 10) :
    crossingEventOne M t := by
  obtain ⟨J, hJ, hcard⟩ := Finset.exists_subset_card_eq hS
  exact ⟨J, hcard, (principalRank_mono M hJ).trans hr⟩

/-- At end zero, the same separation argument puts the matrix in `𝓔₀`. -/
theorem not_crossingEventOne_of_principal_nullity (B : Finset (Fin n)) (t d : ℕ)
    (hB : ∀ J ⊆ B, J.card - principalRank M J ≤ d)
    (hsep : t / 2 + n / 10 + d < B.card) :
    ¬ crossingEventOne M t := by
  rintro ⟨S, hS, hr⟩
  exact one_end_per_matrix M S B.card t (n / 10) d (by simpa using hS.ge) hr hsep
    ⟨B, rfl, hB⟩

end FiniteMath.Verification.SymmSeparation
