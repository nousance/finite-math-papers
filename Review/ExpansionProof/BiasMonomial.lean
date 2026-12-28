module

public import Review.ExpansionProof.BiasLeading

@[expose] public section

/-! # Scalar remainders after cancellation of the odd sign terms -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Bias

open Finset
open scoped Classical

variable {m : ℕ} {ρ δ : ℝ} {Z D : Finset (Fin m)}

def error (ρ δ : ℝ) : ℝ := ρ^2 + ρ * δ^2 + δ^4

theorem error_nonneg (hρ : 0 ≤ ρ) (δ : ℝ) : 0 ≤ error ρ δ := by
  unfold error
  positivity

theorem error_le_sq (hρ : 0 ≤ ρ) (δ : ℝ) : error ρ δ ≤ (ρ + δ^2)^2 := by
  unfold error
  nlinarith [mul_nonneg hρ (sq_nonneg δ)]

theorem sq_le_error (ρ δ : ℝ) : (ρ + δ^2)^2 ≤ 2 * error ρ δ := by
  unfold error
  nlinarith [sq_nonneg ρ, sq_nonneg (δ^2)]

private theorem factor_le (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1)
    {z d : ℕ} (hz : z ≤ Z.card) (hd : d ≤ D.card) :
    |factor ρ δ Z D| ≤ ρ^z * |δ|^d := by
  rw [factor, abs_mul, abs_pow, abs_pow, abs_of_nonneg hρ]
  gcongr ?_ * ?_
  · exact pow_le_pow_of_le_one hρ hρ' hz
  · apply le_trans _ (pow_le_pow_of_le_one (abs_nonneg δ) hδ hd)
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hρ')]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

theorem factor_base_bound (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1)
    (he : Even D.card) :
    |factor ρ δ Z D - low 0 0 Z D| ≤ ρ + δ^2 := by
  by_cases hz : Z = ∅
  · subst Z
    by_cases hd : D = ∅
    · subst D
      simpa [factor, low] using add_nonneg hρ (sq_nonneg δ)
    · have h₂ : 2 ≤ D.card := by
        obtain ⟨k, hk⟩ := he
        have := card_pos.mpr (ne_empty_iff_nonempty.mp hd)
        omega
      have h := factor_le hρ hρ' hδ (Z := ∅) (Nat.zero_le _) h₂
      simp only [pow_zero, one_mul, sq_abs] at h
      simpa [low, hd] using h.trans (le_add_of_nonneg_left hρ)
  · have hz' : 1 ≤ Z.card := card_pos.mpr (ne_empty_iff_nonempty.mp hz)
    have h := factor_le hρ hρ' hδ hz' (Nat.zero_le D.card)
    simp only [pow_zero, pow_one, mul_one] at h
    simpa [low, hz] using h.trans (le_add_of_nonneg_right (sq_nonneg δ))

theorem factor_error_bound (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1)
    (he : Even D.card) :
    |factor ρ δ Z D - low ρ δ Z D| ≤ 2 * error ρ δ := by
  have he0 := error_nonneg hρ δ
  have hcross := mul_nonneg hρ (sq_nonneg δ)
  have hd4 := sq_nonneg (δ^2)
  obtain ⟨k, hk⟩ := he
  by_cases hz : Z = ∅
  · subst Z
    by_cases hd : D = ∅
    · subst D
      simp [factor, low]
      positivity
    by_cases hd₂ : D.card = 2
    · simp only [factor, low, hd, hd₂, card_empty, pow_zero, one_mul, ite_true, ite_false,
        zero_add, add_zero]
      have heq : ((1 - ρ) * δ)^2 - δ^2 = -(ρ * (2 - ρ) * δ^2) := by ring
      rw [heq, abs_neg, abs_of_nonneg (by
        exact mul_nonneg (mul_nonneg hρ (by linarith)) (sq_nonneg _))]
      unfold error
      nlinarith [sq_nonneg ρ, sq_nonneg (ρ * δ)]
    · have h₄ : 4 ≤ D.card := by
        have := card_pos.mpr (ne_empty_iff_nonempty.mp hd)
        omega
      have h := factor_le hρ hρ' hδ (Z := ∅) (Nat.zero_le _) h₄
      simp only [pow_zero, one_mul, (by decide : Even 4).pow_abs] at h
      simp [low, hd, hd₂]
      unfold error
      nlinarith [sq_nonneg ρ]
  · have hz' : 1 ≤ Z.card := card_pos.mpr (ne_empty_iff_nonempty.mp hz)
    by_cases hd : D = ∅
    · subst D
      by_cases hz₁ : Z.card = 1
      · simp [factor, low, hz, hz₁]
        positivity
      · have h := factor_le hρ hρ' hδ (Z := Z) (by omega : 2 ≤ Z.card) (Nat.zero_le (∅ : Finset (Fin m)).card)
        simp only [pow_zero, mul_one] at h
        simp [low, hz, hz₁]
        unfold error
        nlinarith [sq_nonneg ρ]
    · have h₂ : 2 ≤ D.card := by
        have := card_pos.mpr (ne_empty_iff_nonempty.mp hd)
        omega
      have h := factor_le hρ hρ' hδ hz' h₂
      rw [pow_one, sq_abs] at h
      simp [low, hz, hd]
      unfold error
      nlinarith [sq_nonneg ρ]

end FiniteMath.Boundary.Expansion.Bias
end
