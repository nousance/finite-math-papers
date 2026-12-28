module

public import Review.ExpansionProof.WindowRates
public import Review.ExpansionProof.WindowLower
public import Review.ExpansionProof.WindowUpper
public import Review.ExpansionProof.WindowProfile
public import Review.ExpansionProof.ProfilePolynomial

@[expose] public section

/-! # Theorem 14 and its sharpness and transition limits

The rank probabilities use actual independent entries. The full sum contains
all orientations of each allowed space before the probability is exponentiated.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Filter Topology Real Correction

variable {d j : ℕ} {ρ : ℕ → ℝ}

/-- Theorem 14. One bound holds uniformly through all the transitions. -/
theorem relative : Relative := relative_of_bounds lower upper

private theorem central_tendsto {R Q : ℕ → ℝ} {K : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, |R n - (1 + Q n)| ≤ K * (n:ℝ)^(-(2/3:ℝ)))
    (hq : Tendsto (fun n : ℕ => Q n / (n:ℝ)^(-(1/3:ℝ))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (R n - 1) / (n:ℝ)^(-(1/3:ℝ))) atTop (𝓝 1) := by
  have hK : Tendsto (fun n : ℕ => K * (n:ℝ)^(-(1/3:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
        tendsto_natCast_atTop_atTop).const_mul K
  have h0 : Tendsto (fun n : ℕ => (R n - (1 + Q n)) / (n:ℝ)^(-(1/3:ℝ)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hK
    filter_upwards [h, eventually_gt_atTop 0] with n hn hn'
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)^(-(1/3:ℝ))),
      div_le_iff₀ (by positivity : 0 < (n:ℝ)^(-(1/3:ℝ))), mul_assoc,
      ← Real.rpow_add (by positivity : (0:ℝ) < n)]
    norm_num at hn ⊢
    exact hn
  have hh := h0.add hq
  rw [zero_add] at hh
  refine hh.congr (fun n => ?_)
  rw [← add_div]
  ring

/-- The relative error times n^(1/3) tends to exactly one. This holds
for both events and any fixed column excess. -/
theorem sharpness (j : ℕ) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n = (2/3)*log n) :
    Tendsto (fun n : ℕ => (tailR 2 j n (ρ n) 0 / main 2 j n (ρ n) 0 - 1) /
      (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (pointR 2 j n (ρ n) 0 / main 2 j n (ρ n) 0 - 1) /
      (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 1) := by
  obtain ⟨K,_,h⟩ := central_error lower upper j hρ
  exact ⟨central_tendsto (K := K) (h.mono fun _ hn => hn.2.1) (sharp_ratio j hρ),
    central_tendsto (K := K) (h.mono fun _ hn => hn.2.2) (sharp_ratio j hρ)⟩

private theorem multiply_equivalents {R M A P : ℕ → ℝ}
    (hm : ∀ᶠ n in atTop, 0 < M n)
    (h : Tendsto (fun n => R n / M n) atTop (𝓝 1))
    (hf : Tendsto (fun n => (M n / A n) / P n) atTop (𝓝 1)) :
    Tendsto (fun n => (R n / A n) / P n) atTop (𝓝 1) := by
  have he := h.mul hf
  rw [one_mul] at he
  refine he.congr' (hm.mono ?_)
  intro n hn
  rw [← mul_div_assoc, ← mul_div_assoc, div_mul_cancel₀ _ hn.ne']

/-- The symmetric transition polynomial, formula (18.1), for both rank events. -/
theorem profile (hd : 0 < d) (hj : 2 ≤ d+j) {ρ : ℕ → ℝ} {L : ℝ}
    (hr : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ L*log n) :
    Tendsto (fun n : ℕ => (tailR d j n (ρ n) 0 / (c j * cutoff d ^ n)) /
      Profile.value Marked.coeff d n (n * ρ n)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (pointR d j n (ρ n) 0 / (c j * cutoff d ^ n)) /
      Profile.value Marked.coeff d n (n * ρ n)) atTop (𝓝 1) := by
  obtain ⟨hm,ht,hp⟩ := relative.sequence hd hj (δ := fun _ => 0)
    (density_small hr hw) hr ⟨0,Eventually.of_forall fun _ => by simp⟩
  have he := main_profile hd hj hr hw
  exact ⟨multiply_equivalents hm ht he, multiply_equivalents hm hp he⟩

theorem law_of_offset {r y : ℝ} (hr : 0 < r) {ρ : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)*ρ n - r*log n) atTop (𝓝 y)) :
    (∀ᶠ n in atTop, 0 ≤ ρ n) ∧ (∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ (r+1)*log n) := by
  have hL : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb := h.eventually (Ioo_mem_nhds (show y-1 < y by linarith) (show y < y+1 by linarith))
  constructor
  · filter_upwards [hb,hL.eventually (eventually_ge_atTop ((1-y)/r)),eventually_gt_atTop 0]
      with n h₁ h₂ hn
    exact nonneg_of_mul_nonneg_right (by linarith only [h₁.1,(div_le_iff₀ hr).mp h₂])
      (by positivity : (0:ℝ) < n)
  · filter_upwards [hb,hL.eventually (eventually_ge_atTop (y+1))] with n h₁ h₂
    linarith only [h₁.2,h₂]

/-- Last window, including all active sizes in the marked family. -/
theorem last (hd : 0 < d) (hj : 2 ≤ d+j) {ρ : ℕ → ℝ} {y : ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)*ρ n - log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => tailR d j n (ρ n) 0 / (c j * cutoff d ^ n * (n:ℝ)^2))
      atTop (𝓝 (exp (2*y) * Marked.P d (exp (-y)))) ∧
    Tendsto (fun n : ℕ => pointR d j n (ρ n) 0 / (c j * cutoff d ^ n * (n:ℝ)^2))
      atTop (𝓝 (exp (2*y) * Marked.P d (exp (-y)))) := by
  obtain ⟨hr,hl⟩ := law_of_offset (ρ := ρ) (y := y) (r := 1) zero_lt_one (by simpa using hw)
  obtain ⟨ht,hp⟩ := profile hd hj hr hl
  exact ⟨Profile.marked_limit ht hw,Profile.marked_limit hp hw⟩

theorem last_two (j : ℕ) {ρ : ℕ → ℝ} {y : ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)*ρ n - log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => tailR 2 j n (ρ n) 0 / (c j * cutoff 2 ^ n * (n:ℝ)^2))
      atTop (𝓝 (4*exp (-2*y) + 6*exp (-3*y) + 2*exp (-4*y))) ∧
    Tendsto (fun n : ℕ => pointR 2 j n (ρ n) 0 / (c j * cutoff 2 ^ n * (n:ℝ)^2))
      atTop (𝓝 (4*exp (-2*y) + 6*exp (-3*y) + 2*exp (-4*y))) := by
  obtain ⟨hr,hl⟩ := law_of_offset (ρ := ρ) (y := y) (r := 1) zero_lt_one (by simpa using hw)
  obtain ⟨ht,hp⟩ := profile (d := 2) (j := j) (by omega) (by omega) hr hl
  exact ⟨Profile.marked_limit_two ht hw,Profile.marked_limit_two hp hw⟩

#print axioms relative
#print axioms sharpness
#print axioms profile
#print axioms last
#print axioms last_two

end FiniteMath.Boundary.Expansion.Window
end
