module

public import FiniteMath.ExactWalk.PairEnergy

@[expose] public section

/-!
# One equation on the visible signs

With two nonzero coefficients the equation fixes the product of two signs. With at least
three, equalising the coefficients gives a mean rank increase of at least 5/8.
-/

noncomputable section
namespace FiniteMath.WalkNext

open Finset Matrix
open scoped Classical
open LazyWalk LazyWalk.Exact

variable {J : Type} [Fintype J]

omit [Fintype J] in
theorem vec_cases (x : J → Bit) (i : J) : vec x i = 1 ∨ vec x i = -1 := by
  have h : ∀ b : Bit, sign b = 1 ∨ sign b = -1 := by decide
  rcases h (x i) with h | h
  · left; simp [vec, h]
  · right; simp [vec, h]

theorem two_coefficients (C : Matrix (Fin 1) J ℝ) (μ : (J → Bit) → ℝ)
    (h1 : (∑ x, μ x) = 1) (h0 : ∀ x, 0 ≤ μ x) (haff : ∃ z, ∀ x, 0 < μ x → C *ᵥ vec x = z)
    {i j : J} (hij : i ≠ j) (hi : C 0 i ≠ 0) (hj : C 0 j ≠ 0)
    (hrest : ∀ l, l ≠ i → l ≠ j → C 0 l = 0) : |corr μ i j| = 1 := by
  obtain ⟨z, hz⟩ := haff
  have hsum (x : J → Bit) : (C *ᵥ vec x) 0 = C 0 i * vec x i + C 0 j * vec x j := by
    rw [Matrix.mulVec, dotProduct, ← sum_subset (subset_univ {i, j}) fun l _ hl => by
      simp only [mem_insert, mem_singleton, not_or] at hl
      rw [hrest l hl.1 hl.2, zero_mul], sum_pair hij]
  obtain ⟨w, hw⟩ : ∃ w, 0 < μ w := by
    by_contra! hn
    have : ∑ x, μ x ≤ 0 := sum_nonpos fun x _ => hn x
    linarith
  have key : ∀ x, 0 < μ x → vec x i * vec x j = vec w i * vec w j := by
    intro x hx
    have h : C 0 i * vec x i + C 0 j * vec x j = C 0 i * vec w i + C 0 j * vec w j := by
      rw [← hsum, ← hsum, hz x hx, hz w hw]
    rcases vec_cases x i with a | a <;> rcases vec_cases x j with b | b <;>
      rcases vec_cases w i with c | c <;> rcases vec_cases w j with d | d <;>
      rw [a, b, c, d] at h ⊢ <;> norm_num
    all_goals first
      | exact absurd (by linarith : C 0 i = 0) hi
      | exact absurd (by linarith : C 0 j = 0) hj
  have hc : corr μ i j = vec w i * vec w j := by
    rw [corr]
    calc
      _ = ∑ x, μ x * (vec w i * vec w j) := by
        refine sum_congr rfl fun x _ => ?_
        rcases (h0 x).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        · rw [key x h]
      _ = _ := by rw [← sum_mul, h1, one_mul]
  rw [hc]
  rcases vec_cases w i with c | c <;> rcases vec_cases w j with d | d <;> rw [c, d] <;> norm_num

theorem one_row (C : Matrix (Fin 1) J ℝ) (u v : Fin 1 ↪ J) (μ : (J → Bit) → ℝ)
    (hu : goodBasis C u) (hv : goodBasis C v) (hex : 2 ≤ (exposed u v).card)
    (h0 : ∀ x, 0 ≤ μ x) (h1 : (∑ x, μ x) = 1)
    (haff : ∃ z, ∀ x, 0 < μ x → C *ᵥ vec x = z)
    (hc : ∀ i j, i ≠ j → |corr μ i j| ≤ 1/4) :
    5/8 ≤ ∑ x, ∑ y, μ x * μ y * (extra C (x + y) : ℝ) := by
  have good (w : Fin 1 ↪ J) (hw : goodBasis C w) : C 0 (w 0) ≠ 0 := by
    unfold goodBasis at hw
    rwa [Matrix.det_fin_one, Matrix.submatrix_apply] at hw
  have hne : u 0 ≠ v 0 := by
    intro h
    have : exposed u v = ∅ := by
      ext j
      simp only [exposed, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_not,
        Set.mem_range]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨0, by rw [← h, Subsingleton.elim a 0]⟩
      · rintro ⟨a, rfl⟩; exact ⟨0, by rw [h, Subsingleton.elim a 0]⟩
    rw [this, card_empty] at hex
    omega
  let S := univ.filter fun j => C 0 j ≠ 0
  have hS (j) : j ∈ S ↔ C 0 j ≠ 0 := by simp [S]
  have h3 : 3 ≤ S.card := by
    by_contra! hlt
    have hsub : {u 0, v 0} ⊆ S := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact (hS _).mpr (good u hu)
      · rw [mem_singleton.mp hj]; exact (hS _).mpr (good v hv)
    have heq : {u 0, v 0} = S := eq_of_subset_of_card_le hsub (by rw [card_pair hne]; omega)
    have := two_coefficients C μ h1 h0 haff hne (good u hu) (good v hv) fun l hl hl' => by
      by_contra h
      have := (hS l).mpr h
      rw [← heq, mem_insert, mem_singleton] at this
      exact this.elim hl hl'
    have h2 := hc _ _ hne
    rw [this] at h2
    norm_num at h2
  let w : J → ℝ := fun j => if C 0 j = 0 then 1 else |C 0 j|⁻¹
  have hw (j) : 0 < w j := by
    simp only [w]; split
    · exact one_pos
    · next h => exact inv_pos.mpr (abs_pos.mpr h)
  have hu' := goodBasis_scaled hu hw
  have hsq (j) : (C * diagonal w) 0 j ^ 2 = if j ∈ S then 1 else 0 := by
    rw [mul_diagonal]
    by_cases h : C 0 j = 0
    · simp [hS, h]
    · have : j ∈ S := (hS j).mpr h
      rw [ite_eq_left this]
      simp only [w, ite_eq_right h]
      rw [mul_pow, inv_pow, sq_abs]
      field_simp
  have hG : ((C * diagonal w) * (C * diagonal w)ᵀ).det = S.card := by
    rw [Matrix.det_fin_one, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, ← sq, hsq]
    simp
  have hdiag (j) (hj : j ∈ S) : rowProj (C * diagonal w) j j = 1 / S.card := by
    have h := rowProj_minor (C * diagonal w) ⟨fun _ : Fin 1 => j, fun a b _ => Subsingleton.elim a b⟩
    rw [Matrix.det_fin_one, Matrix.det_fin_one, hG] at h
    have h : rowProj (C * diagonal w) j j = (C * diagonal w) 0 j ^ 2 / S.card := h
    rw [h, hsq, ite_eq_left hj]
  have hcard : (3:ℝ) ≤ S.card := by exact_mod_cast h3
  have h := pair_energy_from_diagonal C (rowProj_symmetric _) (rowProj_idempotent _ hu') h0 h1
    (ρ := 1/4) (by norm_num) (by norm_num) hc S (L := 1 / S.card * (1 - 1 / S.card))
    (fun i hi => by rw [hdiag i hi]) (trace_scaled_le_extra C w hw hu')
  refine le_trans ?_ h
  have h4 : (1 - (1/4:ℝ)^2) * (1 / S.card * (1 - 1 / S.card)) * S.card =
      15/16 * (1 - 1 / S.card) := by
    have : (S.card : ℝ) ≠ 0 := by positivity
    field_simp; ring
  have h5 : 1 / (S.card : ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hcard
  rw [h4]
  linarith

end FiniteMath.WalkNext
