module

public import Review.ExpansionReduceProof.Near
public import Review.ExpansionReduceProof.LeftNormal

@[expose] public section

/-! # Rectangular exclusion -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Filter Module Topology Matrix ExpansionTermsReduction
open scoped Classical

variable {m n d k : ℕ} {ρ δ : ℕ → ℝ}

/-- An orthonormal frame in the left kernel of a matrix of rank at most `m - d`. -/
theorem kernel_frame {A : Matrix (Fin m) (Fin n) ℝ} (h : A.rank + d ≤ m) :
    ∃ Q : Matrix (Fin m) (Fin d) ℝ, Qᵀ * Q = 1 ∧ Qᵀ * A = 0 ∧
      ∀ k, norm₂ (fun i => Q i k) = 1 ∧ (fun i => Q i k) ᵥ* A = 0 := by
  have h1 := finrank_leftKer A
  rw [Fintype.card_fin] at h1
  obtain ⟨Q, hQ1, hQ2⟩ := exists_frame (leftKer A) (d := d) (by omega)
  have h2 (k : Fin d) : (fun i => Q i k) ᵥ* A = 0 := mem_leftKer'.mp (col_mem hQ2 k)
  refine ⟨Q, hQ1, ?_, fun k => ⟨frame_col hQ1 k, h2 k⟩⟩
  ext k j
  exact congrFun (h2 k) j

/-- The residual bound for `m = n - j` rows with `j ≥ 1`. The cases are: an incompressible left normal,
a large norm, a kernel frame near a bounded head, and a kernel frame far from every bounded head. -/
theorem rect_rate (h : Regime ρ δ) {j : ℕ} (hj : 1 ≤ j) (d : ℕ) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    Rate (θ * (1/2) ^ d) fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j ∧
      ¬ HasListed θ d (real x)} := by
  intro c hc
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  have hpos : (0 : ℝ) < (1/2) ^ d := by positivity
  have hb0 : 0 < b := lt_of_le_of_lt (mul_nonneg (by linarith) hpos.le) hb1
  have hhalf : (1/2 : ℝ) ^ (d + 1) < b := by
    rw [pow_succ]
    nlinarith
  obtain ⟨T, hT⟩ := h.bias
  -- the order of choices: `K`, then `τ`, then the size limit `s`, then `ν` and `α`
  obtain ⟨K, hK, hnorm⟩ := norm_choice T hb0
  obtain ⟨τ, hτ, hnear⟩ := near_rate h j d hθ hK hb1
  obtain ⟨s, ν₀, hν₀, hfar⟩ := far h j d hτ (sub_pos.mpr hhalf)
  obtain ⟨α₀, hα₀, hfar⟩ := hfar (min ν₀ 1) (by positivity) (min_le_left _ _)
  have hleft := left_normal_rate h j d (α := min α₀ (1/2)) (ν := min ν₀ 1) (by positivity)
    (min_le_right _ _) (by positivity) (min_le_right _ _) b
    (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hhalf)
  filter_upwards [hnorm, hnear τ le_rfl s, hfar (min α₀ (1/2)) (min_le_left _ _), hleft,
    poly_absorb hb0.le hb2 4 0] with n h1 h2 h3 h4 h5
  have hl := h.law n
  rw [add_sub_cancel] at h3
  let E1 : Set (Draw (n - j) n) := {x | (real x).rank + d ≤ n - j ∧
    ∃ u, norm₂ u = 1 ∧ ¬ Compressible (min α₀ (1/2)) (min ν₀ 1) u ∧ u ᵥ* real x = 0}
  let E2 : Set (Draw (n - j) n) := {x | ¬ NormLe (real x) (K * √n)}
  let E3 : Set (Draw (n - j) n) := {x | (real x).rank + d ≤ n - j ∧ ¬ HasListed θ d (real x) ∧
    NormLe (real x) (K * √n) ∧ ∃ Q : Matrix (Fin (n - j)) (Fin d) ℝ, Qᵀ * Q = 1 ∧
      Qᵀ * real x = 0 ∧ ∃ S : Finset (Fin (n - j)), S.card ≤ s ∧ normF Sᶜ Q ≤ τ}
  let E4 : Set (Draw (n - j) n) := {x | ∃ Q : Matrix (Fin (n - j)) (Fin d) ℝ, Qᵀ * Q = 1 ∧
    Qᵀ * real x = 0 ∧ Thin (min α₀ (1/2)) (min ν₀ 1) Q ∧
      ∀ S : Finset (Fin (n - j)), S.card ≤ s → τ < normF Sᶜ Q}
  have hcover : {x : Draw (n - j) n | (real x).rank + d ≤ n - j ∧ ¬ HasListed θ d (real x)} ⊆
      ((E1 ∪ E2) ∪ E3) ∪ E4 := by
    rintro x ⟨hx1, hx2⟩
    by_cases hu : ∃ u, norm₂ u = 1 ∧ ¬ Compressible (min α₀ (1/2)) (min ν₀ 1) u ∧ u ᵥ* real x = 0
    · exact Or.inl (Or.inl (Or.inl ⟨hx1, hu⟩))
    obtain ⟨Q, hQ1, hQ2, hQ3⟩ := kernel_frame hx1
    have hthin : Thin (min α₀ (1/2)) (min ν₀ 1) Q := fun k => by
      by_contra hn
      exact hu ⟨_, (hQ3 k).1, hn, (hQ3 k).2⟩
    by_cases hN : NormLe (real x) (K * √n)
    swap
    · exact Or.inl (Or.inl (Or.inr hN))
    by_cases hS : ∃ S : Finset (Fin (n - j)), S.card ≤ s ∧ normF Sᶜ Q ≤ τ
    · exact Or.inl (Or.inr ⟨hx1, hx2, hN, Q, hQ1, hQ2, hS⟩)
    · push Not at hS
      exact Or.inr ⟨Q, hQ1, hQ2, hthin, hS⟩
  have hE2 : pr (ρ n) (δ n) E2 ≤ b ^ n := h1 (n - j) (Nat.sub_le _ _) _ _ hl (hT n)
  have h6 := (pr_mono hl hcover).trans ((pr_union hl _ _).trans (add_le_add
    ((pr_union hl _ _).trans (add_le_add ((pr_union hl _ _).trans (add_le_add h4 hE2)) h2)) h3))
  refine h6.trans (le_trans (le_of_eq ?_) h5)
  ring

end FiniteMath.Verification.ExpansionReduceSteps
end
