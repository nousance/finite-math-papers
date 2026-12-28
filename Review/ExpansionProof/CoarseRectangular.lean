module

public import Review.ExpansionProof.CoarseLocalization
public import Review.ExpansionProof.CoarseRank

@[expose] public section

/-!
# Uniform rectangular dependence with prescribed independent rows

The number of rows missing from the random part is fixed after choosing
the density window. This keeps the window independent of that deficit.
-/

noncomputable section
namespace FiniteMath.Boundary.Coarse

open Filter FiniteMath.Review
open _root_.NearFair (AugmentedRelation)
open _root_.RareZero (ternaryRealMat)
open scoped Classical

/-- Uniform probability estimate for a relation among m+1 independent
random rows and i prescribed linearly independent real rows. -/
theorem fixed_span_of_localization (hComp : LocalizationTarget) (T c : ℝ)
    (hT : 0 ≤ T) (hc : 1/2 < c) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1/4 ∧
      ∀ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m i : ℕ, m + i < n → n - m ≤ J →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → n * δ ^ 2 ≤ T →
      ∀ g : Fin i → Fin n → ℝ, LinearIndependent ℝ g →
        Tikhomirov.prob (blockWeight ρ δ (m + 1) n)
          (fun A => AugmentedRelation (ternaryRealMat A) g) ≤ c ^ n := by
  obtain ⟨b, hb, hbc⟩ := exists_between hc
  have hb' : 0 < b := by linarith
  obtain ⟨α, ν, hα, hα', hν, hν', hcompress⟩ := compression_of_localization hComp hT hb
  let η := b - 1/2
  have hη : 0 < η := sub_pos.mpr hb
  obtain ⟨w, hw, hw', hkernel⟩ := ExpansionInput.kernel_atoms hα hα' hν hν' hη
  obtain ⟨N₀, h₀⟩ := ExpansionInput.bias_small T (1/2) (by norm_num)
  refine ⟨min w (1/4), lt_min hw (by norm_num), min_le_right _ _, ?_⟩
  intro J
  obtain ⟨N, _, hN⟩ := hkernel T hT J b hb'
  filter_upwards [hcompress J, eventually_ge_atTop N₀, eventually_ge_atTop N,
    polynomial_absorb hb' hbc 1 3] with n hn h₀n hNn hpoly
  intro m i hmi hJ ρ δ hρ hρ' hd g hg
  obtain ⟨hρw, hρ4⟩ := le_min_iff.mp hρ'
  have hδ := h₀ n h₀n δ hd
  have hmn : m ≤ n := by omega
  have hcomp := hn m hmn hJ ρ δ hρ hρ4 hδ hd
  have hbad := hN n m hNn hmn hJ ρ δ hρ hρw hδ hd
  have h := augmented_cost hρ (by linarith) hδ hη α ν hmi g hg
  rw [show 1 / 2 + η = b from add_sub_cancel _ _] at h
  have hdim : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
  refine h.trans ((mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add hcomp hbad) (b ^ n)) (by positivity)).trans ?_)
  refine le_trans ?_ hpoly
  rw [pow_one]
  linarith only [mul_le_mul_of_nonneg_right hdim (pow_nonneg hb'.le n)]

/-- The same estimate in the column-indexed sample convention. -/
theorem fixed_rows_of_localization (hComp : LocalizationTarget) (T c : ℝ)
    (hT : 0 ≤ T) (hc : 1/2 < c) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1/4 ∧
      ∀ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m i : ℕ, m + i < n → n - m ≤ J →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → n * δ ^ 2 ≤ T →
      ∀ g : Fin i → Fin n → ℝ, LinearIndependent ℝ g →
        prob ρ (pos ρ δ) (neg ρ δ)
          (fun x : Sample (m + 1) n =>
            AugmentedRelation ((mat x).map (Int.castRingHom ℝ)) g) ≤ c ^ n := by
  obtain ⟨w, hw, hw', h⟩ := fixed_span_of_localization hComp T c hT hc
  refine ⟨w, hw, hw', fun J => (h J).mono ?_⟩
  intro n hn m i hmi hJ ρ δ hρ hρ' hd g hg
  have he := hn m i hmi hJ ρ δ hρ hρ' hd g hg
  rw [← model_block] at he
  simpa only [ternaryRealMat_optBlock] using he

end FiniteMath.Boundary.Coarse
end
