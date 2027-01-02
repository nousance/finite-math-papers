module

public import Review.LawEveryProof.Base
public import FiniteMath.FiniteLaw.JSSResample

@[expose] public section

/-!
# The lower bound of Theorem 1.2 for all `m` by `n` matrices

`k` zero rows or `k + 1` equal rows, as in Section 16.1. Neither `m ≤ n` nor distinct letters are needed. The last part
translates the conditioning lemma of the library for later use.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

theorem zeroMass_pow_le_tail (a : ι → F) (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1) (m n k : ℕ)
    (hkm : k ≤ m) : (zeroMass a w ^ k) ^ n ≤ tail a w m n k := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (show k ≤ (univ : Finset (Fin m)).card by simpa using hkm)
  have h := mass_zero_rows (J := Fin n) a w hs S
  rw [hS, Fintype.card_fin] at h
  rw [← h, tail_eq_mass]
  refine mass_mono w hw fun X hX => ?_
  rw [← hS]
  exact rank_of_zero_rows a X S hX

theorem collision_pow_le_tail (a : ι → F) (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1) (m n k : ℕ)
    (hkm : k < m) : (∑ s, w s ^ (k + 1)) ^ n ≤ tail a w m n k := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (show k + 1 ≤ (univ : Finset (Fin m)).card by simpa using hkm)
  obtain ⟨i₀, hi⟩ := card_pos.1 (by omega : 0 < S.card)
  have h := mass_equal_rows (J := Fin n) w hs S i₀ hi
  rw [hS, Fintype.card_fin] at h
  rw [← h, tail_eq_mass]
  refine mass_mono w hw fun X hX => ?_
  have := rank_of_equal_rows a X S i₀ hi hX
  omega

/-- The lower bound for the tail. -/
theorem lower_bound (a : ι → F) (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1) (m n k : ℕ) (hkm : k < m) :
    base a w k ^ n ≤ tail a w m n k := by
  rcases max_cases (zeroMass a w ^ k) (∑ s, w s ^ (k + 1)) with h | h
  · rw [base, h.1]
    exact zeroMass_pow_le_tail a w hw hs m n k hkm.le
  · rw [base, h.1]
    exact collision_pow_le_tail a w hw hs m n k hkm

/-! ## Conditioning on some of the rows -/

variable {I J M : Type} [Fintype I] [Fintype J] [Fintype M] [DecidableEq I] [DecidableEq J] [DecidableEq M]

theorem mass_eq_library (w : ι → ℝ) (E : Matrix I J ι → Prop) : mass w E = JSS.Sparse.mass w E := rfl

/-- The rows that an embedding `e` selects are independent letters. -/
theorem mass_submatrix (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (e : M ↪ I) (B : Matrix M J ι → Prop) :
    mass w (fun X : Matrix I J ι => B (X.submatrix e id)) = mass w B :=
  JSS.Sparse.mass_submatrix e (Function.Embedding.refl J) hw hs B

/-- Let `E` be an event that depends only on the rows outside `e`, and let `B` be an event for the rows of `e` that may
also depend on the other rows. If `B` has probability at most `b` for all values of the other rows, then this is so given `E`. -/
theorem mass_and_le (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (e : M ↪ I) (E : Matrix I J ι → Prop)
    (B : Matrix I J ι → Matrix M J ι → Prop)
    (hE : ∀ X Y : Matrix I J ι, (∀ i, i ∉ Set.range e → X i = Y i) → (E X ↔ E Y))
    (hB : ∀ X Y : Matrix I J ι, (∀ i, i ∉ Set.range e → X i = Y i) → ∀ Z, B X Z ↔ B Y Z)
    (b : ℝ) (hb : ∀ X, mass w (B X) ≤ b) :
    mass w (fun X => E X ∧ B X (X.submatrix e id)) ≤ mass w E * b := by
  have h (X : Matrix I J ι) (Y : Matrix M J ι) (i : I) (hi : i ∉ Set.range e) :
      JSS.Sparse.replace e (Function.Embedding.refl J) X Y i = X i := funext fun j =>
    JSS.Sparse.replace_out e _ X Y fun ⟨⟨i', j'⟩, h⟩ => hi ⟨i', congrArg Prod.fst h⟩
  exact JSS.Sparse.mass_rect_le e (Function.Embedding.refl J) hw hs E B (fun X Y => hE _ _ (h X Y))
    (fun X Y Z => hB _ _ (h X Y) Z) hb

end FiniteMath.LawEvery
