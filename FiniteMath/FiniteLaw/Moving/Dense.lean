module

public import FiniteMath.FiniteLaw.Moving.Entropy

/-! Fix all the free parameters of the dense estimate before allowing the
dimension and the law to vary. The final product filter records a single
neighbourhood and a single lower dimension cutoff. -/

@[expose] public section
noncomputable section
namespace JSS.Moving

open Filter Finset Shannon
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w : ι → ℝ}
    {q r B : ℕ} [Fact q.Prime] {A : ι → ℤ_[q]} {δ h θ ν : ℝ}

theorem tuning (law : Law w) (two : Two w)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hr : 1 ≤ r) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ' : δ < 1/8)
    (hh : 0 < h) (hh' : h ≤ 1) (hθ : 0 < θ) (hθ' : θ < 1)
    (hbad : ∀ᶠ v in near w, ∀ a : ℕ,
      (∑ x : Fin a → ι, if ¬firstTypical v q δ h x then maskWeight v x else 0) ≤
        (q : ℝ) ^ (-(ν * a))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ L H₀ H₁ : ℕ, 0 < L ∧
      ∀ᶠ p in moving w, Shannon.TruncationAt p.1 A r B L H₀ H₁ δ h θ ρ ν p.2 := by
  obtain ⟨κ, hk, hkh, hw⟩ := atom_scale (q := q) law two hh
  obtain ⟨U, ρ, hU, hρ, hρ', hsmooth⟩ :=
    Shannon.exists_smoothing_params (q := q) hr hB hδ hδ' hh hh' hk hkh hθ hθ'
  obtain ⟨L, hL, hrare⟩ := exists_rare_level (q := q) B hr hδ hδ' hh hh'
  obtain ⟨H₀, hquiet⟩ := quiet two A ha hL hρ
  obtain ⟨H₁, hcases⟩ := cases_at_precision two A ha hL hρ
  refine ⟨ρ, hρ, hρ', L, H₀, H₁, hL, ?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w),tendsto_fst.eventually hw,
    tendsto_fst.eventually hbad, tendsto_fst.eventually hquiet,tendsto_fst.eventually hcases,
    tendsto_snd.eventually hsmooth, tendsto_snd.eventually hrare,
    tendsto_snd.eventually (eventually_lengths hδ hδ' r),
    tendsto_snd.eventually (eventually_firstLen_half hδ hδ' r),
    tendsto_snd.eventually ((tendsto_maxLevel hδ' hh hr).eventually (eventually_ge_atTop L)),
    tendsto_snd.eventually ((tendsto_midLen hδ).eventually (eventually_ge_atTop (H₀ * q ^ (L*r)))),
    tendsto_snd.eventually ((tendsto_midLen hδ).eventually (eventually_ge_atTop (2 * H₁)))]
    with pair hv hw hbad hquiet hcases hs hrn hlen hhalf hLJ hb hstep
  rcases pair with ⟨w,n⟩
  obtain ⟨hpos,hsum⟩ := hv
  refine ⟨by omega, hlen.2, hhalf, hLJ,
    level_mul_le_width hδ hδ' hh hh' hr le_rfl, hb, hstep, hquiet, ?_, ?_, ?_⟩
  · exact hcases hLJ hstep hθ.le (truncatedLaw_nonneg hpos)
      (truncatedLaw_mass_le hpos hsum q δ h (firstLen δ r n))
  · intro i hi
    exact charged_from_blocks (Shannon.smooth_bound hpos hsum ha hw hU hθ (hs i hi)) (hrn i hi)
  · intro E
    rw [rowTypical_bad_mass w hsum E (firstTypical w q δ h)]
    exact hbad _

theorem dense_rate (law : Law w) (two : Two w)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hδ : 0 < δ) (hδ' : δ < 1/8) (hh : 0 < h) (hh' : h ≤ 1)
    (hH : h * Real.log q < entropy w) (hr : 0 < r) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ᶠ p in moving w,
    ∀ m : ℕ, p.2 ≤ m → m ≤ 2*p.2 → ∀ U : Matrix (Fin m) (Fin p.2) ℤ_[q],
      (∑ X : Matrix (Fin m) (Fin p.2) ι, if DenseResidual W r (X.map A + U) then
        ∏ i, ∏ j, p.1 (X i j) else 0) ≤
      (((q:ℝ)^(-(1-3*δ)*h)) ^ r) ^ p.2 := by
  have hq : 1 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 := zero_lt_one.trans hq
  have hcap : 1 < (q:ℝ)^(δ*h/4) := Real.one_lt_rpow hq (by positivity)
  obtain ⟨c, hc, hc'⟩ := exists_between (lt_min (show (1:ℝ) < 2 by norm_num) hcap)
  obtain ⟨hc₂, hcq⟩ := lt_min_iff.mp hc'
  let θ := c - 1
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ' : θ < 1 := by dsimp [θ]; linarith
  have hθq : 1+θ ≤ (q:ℝ)^(δ*h/4) := by dsimp [θ]; linarith
  have hcut : (1 - δ/4) * h * Real.log q < entropy w := by
    have hlq : 0 < Real.log (q : ℝ) := Real.log_pos hq
    nlinarith [mul_pos (mul_pos hδ hh) hlq]
  obtain ⟨ν, hν, hbad⟩ := bad_rate law hcut
  obtain ⟨R, _, hR⟩ := Shannon.exists_exception_count r hν
  obtain ⟨ρ, _, _, L, H₀, H₁, hL, htune⟩ :=
    tuning (B := 20*(r+R+1)) law two ha hr
      (by omega) hδ hδ' hh hh' hθ hθ' hbad
  refine ⟨R+r+H₀, fun W hW => ?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w),htune,
    tendsto_snd.eventually (light_cost_eventually q r hδ hh),tendsto_snd.eventually (eventually_ge_atTop 1),
    tendsto_snd.eventually (Shannon.eventually_absorb (q := q) hr hδ hδ' hh hh' hν hR (r+H₀*q^(L*r)))]
      with pair hv ht hl hn ha'
  rcases pair with ⟨w,n⟩
  obtain ⟨hpos,hsum⟩ := hv
  intro m hnm hm' U
  have hlight := hl r m hr le_rfl hm' (1+θ) (by positivity) hθq
  rw [← Real.rpow_mul_natCast hq0.le]
  exact (Shannon.dense_layout_cover hpos hsum U ht hL (by omega) (by omega)
    hn hnm hm' hθ hθ'.le hlight).trans (ha' m hm')

end JSS.Moving
