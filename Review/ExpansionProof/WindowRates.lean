module

public import Review.ExpansionProof.WindowError
public import Review.ExpansionProof.Finite
public import Review.NearFair.Profiles.AnalysisLogWindow

@[expose] public section

/-! # Uniform relative errors in the transition estimates

Both the exact-rank and tail probabilities have one leading sum. The window
width and multiplicative bound may depend on the fixed deficits and the bias
budget. The second estimate removes the sharpness family at the middle window.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Filter Real Correction
open scoped Topology

variable {d j : ℕ} {sharp : Bool}

/-- Parameter order and explicit rates of Theorem 14. -/
def Relative : Prop :=
  ∀ d j : ℕ, 0 < d → 2 ≤ d+j → ∀ T : ℝ,
    ∃ K w : ℝ, 0 < K ∧ 0 < w ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
      0 < main d j n ρ δ ∧
      |tailR d j n ρ δ / main d j n ρ δ - 1| ≤ K * (n:ℝ)^(-rate d) ∧
      |pointR d j n ρ δ / main d j n ρ δ - 1| ≤ K * (n:ℝ)^(-rate d)

theorem relative_of_bounds (hl : Lower) (hu : Upper) : Relative := by
  intro d j hd hj T
  obtain ⟨θ,w,hθ,hθ',hw,h⟩ := corollary_thirteen finite_rank_expansion hd hj T
  obtain ⟨K,v,hK,hv,hb⟩ := ratio_of_bounds hd hj hl hu T
    (sharp := false) (by simp) hθ hθ'
  refine ⟨K,min w v,hK,lt_min hw hv,?_⟩
  filter_upwards [h,hb] with n hn hb ρ δ hr hr' hd
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr'
  obtain ⟨ht,hp⟩ := hn ρ δ hr hr₁ hd
  obtain ⟨hm, hb'⟩ := hb ρ δ hr hr₂ hd (by simp)
  have he : approx false d j n ρ δ / main d j n ρ δ = 1 := by
    simp [approx,hm.ne']
  refine ⟨hm, ?_, ?_⟩
  · rw [← he]
    exact hb' 1 (Or.inr rfl) _ ht
  · rw [← he]
    exact hb' 0 (Or.inl rfl) _ hp

private theorem tendsto_rate {a C : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => C * (n:ℝ)^(-a)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, mul_zero] using ht.const_mul C

private theorem tendsto_ratio {a C : ℝ} {F : ℕ → ℝ} (ha : 0 < a)
    (h : ∀ᶠ n in atTop, |F n - 1| ≤ C * (n:ℝ)^(-a)) :
    Tendsto F atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_
    (tendsto_rate ha (C := C))
  simpa only [Real.dist_eq] using h

/-- Arbitrary sequences in the density and bias window, including oscillating ones. -/
theorem Relative.sequence (H : Relative) (hd : 0 < d) (hj : 2 ≤ d+j)
    {ρ δ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) (hn : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hb : ∃ T : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ) * (δ n)^2 ≤ T) :
    (∀ᶠ n : ℕ in atTop, 0 < main d j n (ρ n) (δ n)) ∧
    Tendsto (fun n => tailR d j n (ρ n) (δ n) / main d j n (ρ n) (δ n)) atTop (𝓝 1) ∧
    Tendsto (fun n => pointR d j n (ρ n) (δ n) / main d j n (ρ n) (δ n)) atTop (𝓝 1) := by
  obtain ⟨T,hT⟩ := hb
  obtain ⟨K,w,_,hw,h⟩ := H _ _ hd hj T
  have he := (h.and (hn.and ((hρ.eventually (ge_mem_nhds hw)).and hT))).mono
    (fun n h => h.1 (ρ n) (δ n) h.2.1 h.2.2.1 h.2.2.2)
  exact ⟨he.mono (fun _ x => x.1),
    tendsto_ratio (C := K) (rate_pos d) (he.mono (fun _ x => x.2.1)),
    tendsto_ratio (C := K) (rate_pos d) (he.mono (fun _ x => x.2.2))⟩

theorem density_small {ρ : ℕ → ℝ} {L : ℝ} (hr : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ L*log n) : Tendsto ρ atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => L * (log n / n)) atTop (𝓝 0) := by
    simpa using _root_.NearFair.Profiles.tendsto_log_nat_div_nat.const_mul L
  refine squeeze_zero' hr ?_ ht
  filter_upwards [hw, eventually_ge_atTop 1] with n hn hn'
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ) < n)]
  rw [mul_comm]
  exact hn

theorem central_error (hl : Lower) (hu : Upper) (j : ℕ)
    {ρ : ℕ → ℝ} (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n = (2/3)*log n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      0 < main 2 j n (ρ n) 0 ∧
      |tailR 2 j n (ρ n) 0 / main 2 j n (ρ n) 0 -
        (1 + sharpTerm j n (ρ n) 0 / main 2 j n (ρ n) 0)| ≤ K * (n:ℝ)^(-(2/3:ℝ)) ∧
      |pointR 2 j n (ρ n) 0 / main 2 j n (ρ n) 0 -
        (1 + sharpTerm j n (ρ n) 0 / main 2 j n (ρ n) 0)| ≤ K * (n:ℝ)^(-(2/3:ℝ)) := by
  have hr : ∀ᶠ n in atTop, 0 ≤ ρ n := by
    filter_upwards [hρ, eventually_ge_atTop 1] with n hn hn'
    refine nonneg_of_mul_nonneg_right ?_ (by positivity : (0:ℝ) < n)
    rw [hn]
    exact mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast hn'))
  have ht := density_small (L := 2/3) hr (hρ.mono fun _ h => h.le)
  obtain ⟨θ,w,hθ,hθ',hw,h⟩ := corollary_thirteen finite_rank_expansion
    (by decide : 0 < 2) (by omega : 2 ≤ 2+j) 0
  obtain ⟨K,v,hK,hv,hb⟩ := ratio_of_bounds (by decide : 0 < 2) (by omega : 2 ≤ 2+j)
    hl hu 0 (sharp := true) (fun _ => rfl) hθ hθ'
  refine ⟨K,hK,?_⟩
  filter_upwards [h,hb,hρ,hr,ht.eventually (ge_mem_nhds (lt_min hw hv))]
    with n hn hn' he hrn hw'
  obtain ⟨ha,hv'⟩ := le_min_iff.mp hw'
  obtain ⟨ht',hp⟩ := hn _ 0 hrn ha (by simp)
  obtain ⟨hpos,hratio⟩ := hn' _ 0 hrn hv' (by simp) (fun _ => he)
  have H : 1 + sharpTerm j n (ρ n) 0 / main 2 j n (ρ n) 0 =
      approx true 2 j n (ρ n) 0 / main 2 j n (ρ n) 0 := by
    rw [approx, ite_eq_left rfl, add_div, div_self hpos.ne']
  rw [H]
  exact ⟨hpos,hratio 1 (Or.inr rfl) _ ht',hratio 0 (Or.inl rfl) _ hp⟩

end FiniteMath.Boundary.Expansion.Window
end
