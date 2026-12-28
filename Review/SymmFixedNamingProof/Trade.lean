module

public import Review.SymmFixedNamingProof.Fibres
public import Review.SymmFixedNamingProof.Budget
import Mathlib.Tactic.Linarith

/-! # Testing trade naming against a coordinate cube -/

@[expose] public section

namespace FiniteMath.Verification.SymmFixedNaming

open Module FiniteMath.Verification.SymmFixedFibres FiniteMath.Verification.SymmFixedBudget

variable {F : Type*} [Field F] {t : ℕ}

/-- A coordinate subcube, padded on the right by zeros. -/
theorem coordinate_cube (F : Type*) [Field F] {s : ℕ} (hs : s ≤ t) :
    ∃ Y : Finset (Fin t → Bool), Y.card = 2 ^ s ∧ finrank F (dir F Y) ≤ s := by
  let pad := fun (x : Fin s → Bool) (j : Fin t) =>
    if h : j.val < s then x ⟨j.val, h⟩ else false
  have hinj : Function.Injective pad := by
    intro x y h
    funext j
    simpa [pad, j.isLt] using congrFun h ⟨j.val, j.isLt.trans_le hs⟩
  let L : (Fin s → F) →ₗ[F] (Fin t → F) :=
    { toFun := fun x j => if h : j.val < s then x ⟨j.val, h⟩ else 0
      map_add' := by
        intro x y
        funext j
        by_cases hj : j.val < s <;> simp [hj]
      map_smul' := by
        intro c x
        funext j
        by_cases hj : j.val < s <;> simp [hj] }
  let Y := Finset.univ.image pad
  have hmem (x) (hx : x ∈ Y) : cube F x ∈ L.range := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨cube F a, ?_⟩
    funext j
    by_cases hj : j.val < s <;> simp [L, cube, pad, hj]
  have hd : dir F Y ≤ L.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact L.range.sub_mem (hmem x hx) (hmem y hy)
  refine ⟨Y, ?_, (Submodule.finrank_mono hd).trans ?_⟩
  · simp [Y, Finset.card_image_of_injective _ hinj]
  · simpa using L.finrank_range_le

variable [Fintype F] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem trade_names (S : ι → Submodule F (Fin t → F))
    (ht : 4 * Real.logb 2 (Fintype.card F) ≤ t)
    (name : ∀ σ : ℝ, 0 ≤ σ → σ ≤ t → ∀ X Y : Finset (Fin t → Bool),
      (2 : ℝ) ^ σ ≤ X.card → (2 : ℝ) ^ σ ≤ Y.card → ∃ i j,
      min (finrank F (S i) : ℝ) (finrank F (S j) : ℝ) -
        2 * (((finrank F (S i) : ℝ) - finrank F ↥(S i ⊓ dir F X)) +
          ((finrank F (S j) : ℝ) - finrank F ↥(S j ⊓ dir F Y))) ≥
        σ - epsilon (Fintype.card F) / 2 * t)
    (P : Finset (Fin t → Bool)) (hP : 2 ^ t ≤ P.card ^ 2) :
    ∃ i, t ≤ 3 * finrank F (S i) ∧
      finrank F (S i) ≤ finrank F ↥(S i ⊓ dir F P) + ⌊epsilon (Fintype.card F) * t⌋₊ := by
  let s := t / 2
  have hs : s ≤ t := by omega
  obtain ⟨Y, hY, hd⟩ := coordinate_cube F hs
  have hsize : (2 : ℝ) ^ (s : ℝ) ≤ P.card := by
    have hsq : (2 ^ s : ℕ) ^ 2 ≤ P.card ^ 2 := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by decide) (show s * 2 ≤ t by omega)).trans hP
    rw [Real.rpow_natCast]
    exact_mod_cast (show 2 ^ s ≤ P.card by nlinarith)
  obtain ⟨i, j, hij⟩ := name s (Nat.cast_nonneg _) (by exact_mod_cast hs) P Y hsize
    (by rw [Real.rpow_natCast, hY]; norm_cast)
  have hi : (finrank F ↥(S i ⊓ dir F P) : ℝ) ≤ finrank F (S i) := by
    exact_mod_cast Submodule.finrank_mono (inf_le_left (a := S i) (b := dir F P))
  have hj : (finrank F ↥(S j ⊓ dir F Y) : ℝ) ≤ finrank F (S j) := by
    exact_mod_cast Submodule.finrank_mono (inf_le_left (a := S j) (b := dir F Y))
  have hj' : (finrank F ↥(S j ⊓ dir F Y) : ℝ) ≤ s := by
    exact_mod_cast (Submodule.finrank_mono (inf_le_right (a := S j) (b := dir F Y))).trans hd
  have hl := log_lower (Fintype.one_lt_card (α := F))
  have hu : epsilon (Fintype.card F) ≤ 1 / 48 := by
    unfold epsilon
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  refine ⟨i, ?_, ?_⟩
  · have hr : (t : ℝ) ≤ 2 * (s : ℝ) + 1 := by
      exact_mod_cast (show t ≤ 2 * s + 1 by omega)
    suffices (t : ℝ) ≤ 3 * (finrank F (S i) : ℝ) by exact_mod_cast this
    linarith only [hi, hj, hij, min_le_left (finrank F (S i) : ℝ) (finrank F (S j)),
      hr, ht, hl, mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) t)]
  · have hex : finrank F (S i) - finrank F ↥(S i ⊓ dir F P) ≤
        ⌊epsilon (Fintype.card F) * t⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub (by exact_mod_cast hi)]
      linarith only [hi, hj, hj', hij, min_le_right (finrank F (S i) : ℝ) (finrank F (S j))]
    omega

end FiniteMath.Verification.SymmFixedNaming
