module

public import Review.ExpansionProof.ProfileCentered

@[expose] public section

/-! # Ratios at fixed displacements inside the windows

A bounded bias stabilizes the locations up to bounded displacements.
When its scaled square converges, the exact ratios depend on the
orientation sums at the limiting bias.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Profile

open Finset Real Filter Topology Asymptotics Core Correction

variable {d j s t : ℕ} {ρ δ : ℕ → ℝ} {y ξ : ℝ}

private theorem ratio_of_scales {F G D : ℕ → ℝ} {a b u v : ℝ}
    (hb : 0 < b) (hf : Tendsto (fun n => F n / D n) atTop (𝓝 (a * exp u)))
    (hg : Tendsto (fun n => G n / D n) atTop (𝓝 (b * exp v))) :
    Tendsto (fun n => F n / G n) atTop (𝓝 (a/b * exp (u-v))) := by
  have hn := (mul_pos hb (exp_pos v)).ne'
  have h := hf.div hg hn
  rw [mul_div_mul_comm, ← exp_sub] at h
  refine h.congr' ?_
  filter_upwards [hg.eventually_ne hn] with n hne
  have hd : D n ≠ 0 := fun h => hne (by rw [h, div_zero])
  exact div_div_div_cancel_right₀ hd _ _

theorem first_scales (d j : ℕ)
    (hw : Tendsto (offset (2/5) (expectedZeros ρ)) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    let b := (6*(d:ℝ)+12)/5
    Tendsto (fun n : ℕ => largeSum d j ρ δ n / (cutoff d ^ n * (n:ℝ)^b))
      atTop (𝓝 (largeCoeff d ξ * exp (-(2*(d:ℝ)+4)*y))) ∧
    Tendsto (fun n : ℕ => middleSum d j ρ δ n / (cutoff d ^ n * (n:ℝ)^b))
      atTop (𝓝 (middleCoeff d ξ * exp ((-2*(d:ℝ)-3/2)*y))) := by
  have hl := large_centered d j (by norm_num : 0 < (2/5:ℝ)) hw hb
  have hu := middle_centered d j (by norm_num : 0 < (2/5:ℝ)) hw hb
  rw [show growth (2*d+4) 0 (2/5) = (6*(d:ℝ)+12)/5 by unfold growth; push_cast; ring] at hl
  rw [show growth (2*d+3) (3/2) (2/5) = (6*(d:ℝ)+12)/5 by unfold growth; push_cast; ring] at hu
  exact ⟨hl, hu⟩

theorem second_scales (d j : ℕ)
    (hw : Tendsto (offset (2/3) (expectedZeros ρ)) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    let b := (2*(d:ℝ)+6)/3
    Tendsto (fun n : ℕ => middleSum d j ρ δ n / (cutoff d ^ n * (n:ℝ)^b))
      atTop (𝓝 (middleCoeff d ξ * exp ((-2*(d:ℝ)-3/2)*y))) ∧
    Tendsto (fun n : ℕ => pieceSum d j (2*d+2) ρ δ n / (cutoff d ^ n * (n:ℝ)^b))
      atTop (𝓝 (pieceCoeff ξ d (2*d+2) * exp ((-2*(d:ℝ))*y))) := by
  have hu := middle_centered d j (by norm_num : 0 < (2/3:ℝ)) hw hb
  have hv := piece_centered d j (2*d+2) (by norm_num : 0 < (2/3:ℝ)) hw hb
  rw [show growth (2*d+3) (3/2) (2/3) = (2*(d:ℝ)+6)/3 by unfold growth; push_cast; ring] at hu
  rw [show growth (2*d+2) 2 (2/3) = (2*(d:ℝ)+6)/3 by unfold growth; push_cast; ring,
    show 2-((2*d+2:ℕ):ℝ) = -2*(d:ℝ) by push_cast; ring] at hv
  exact ⟨hu, hv⟩

theorem degree_scale (d j s : ℕ)
    (hw : Tendsto (fun n : ℕ => expectedZeros ρ n - log n) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    Tendsto (fun n : ℕ => pieceSum d j s ρ δ n / (cutoff d ^ n * (n:ℝ)^2))
      atTop (𝓝 (pieceCoeff ξ d s * exp ((2-(s:ℝ))*y))) := by
  rw [← offset_one] at hw
  have h := piece_centered d j s zero_lt_one hw hb
  rw [show growth s 2 1 = ((2:ℕ):ℝ) by simp [growth]] at h
  simpa only [Real.rpow_natCast] using h

theorem first_ratio (hd : 0 < d) (j : ℕ)
    (hw : Tendsto (offset (2/5) (expectedZeros ρ)) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    Tendsto (fun n => largeSum d j ρ δ n / middleSum d j ρ δ n) atTop
      (𝓝 (largeCoeff d ξ / middleCoeff d ξ * exp (-5*y/2))) := by
  obtain ⟨hl, hu⟩ := first_scales d j hw hb
  have h := ratio_of_scales (middleCoeff_pos hd ξ) hl hu
  rwa [show -(2*(d:ℝ)+4)*y - (-2*(d:ℝ)-3/2)*y = -5*y/2 by ring] at h

/-- The denominator includes all marked supports. At this center the
highest degree alone is an equivalent for that sum. -/
theorem second_ratio (hd : 0 < d) (j : ℕ)
    (hw : Tendsto (offset (2/3) (expectedZeros ρ)) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    Tendsto (fun n => middleSum d j ρ δ n / lastSum d j ρ δ n) atTop
      (𝓝 (middleCoeff d ξ / pieceCoeff ξ d (2*d+2) * exp (-3*y/2))) := by
  obtain ⟨hu, hv⟩ := second_scales d j hw hb
  have h := ratio_of_scales (pieceCoeff_pos hd (top_mem d) ξ) hu hv
  rw [show (-2*(d:ℝ)-3/2)*y - -2*(d:ℝ)*y = -3*y/2 by ring] at h
  have hlog := Logarithmic.of_centered (by norm_num : 0 < (2/3:ℝ)) hw hb
  have he := hlog.last_high hd j (by
    rw [← offset_one]
    exact offset_before (by norm_num) (hw.isBigO_one ℝ))
  exact ((IsEquivalent.refl (u := middleSum d j ρ δ)).div he).tendsto_nhds_iff.mpr h

theorem degree_ratio (hd : 0 < d) (j t : ℕ) (hs : s ∈ sizes d)
    (hw : Tendsto (fun n : ℕ => expectedZeros ρ n - log n) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    Tendsto (fun n => pieceSum d j t ρ δ n / pieceSum d j s ρ δ n) atTop
      (𝓝 (pieceCoeff ξ d t / pieceCoeff ξ d s * exp (((s:ℝ)-t)*y))) := by
  have h := ratio_of_scales (pieceCoeff_pos hd hs ξ)
    (degree_scale d j t hw hb) (degree_scale d j s hw hb)
  rwa [show (2-(t:ℝ))*y - (2-(s:ℝ))*y = ((s:ℝ)-t)*y by ring] at h

/-- A weighted sum includes all support moments and the indicator
of any prescribed subset of active sizes as special cases. -/
theorem weighted_degree_limit (d j : ℕ) (w : ℕ → ℝ)
    (hw : Tendsto (fun n : ℕ => expectedZeros ρ n - log n) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    Tendsto (fun n : ℕ => (∑ s ∈ sizes d, w s * pieceSum d j s ρ δ n) /
      (cutoff d ^ n * (n:ℝ)^2)) atTop
      (𝓝 (∑ s ∈ sizes d, w s * (pieceCoeff ξ d s * exp ((2-(s:ℝ))*y)))) := by
  simp only [sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun s _ => (degree_scale d j s hw hb).const_mul (w s)

theorem last_centered (d j : ℕ)
    (hw : Tendsto (fun n : ℕ => expectedZeros ρ n - log n) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    Tendsto (fun n : ℕ => lastSum d j ρ δ n / (cutoff d ^ n * (n:ℝ)^2)) atTop
      (𝓝 (exp (2*y) * poly (pieceCoeff ξ) d (exp (-y)))) := by
  have he : exp (2*y) * poly (pieceCoeff ξ) d (exp (-y)) =
      ∑ s ∈ sizes d, pieceCoeff ξ d s * exp ((2-(s:ℝ))*y) := by
    rw [poly, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_left_comm, ← exp_natCast_mul, ← exp_add,
      show 2*y + (s:ℝ)*(-y) = (2-(s:ℝ))*y by ring]
  rw [he]
  simpa only [one_mul, lastSum_eq] using weighted_degree_limit d j (fun _ => 1) hw hb

end FiniteMath.Boundary.Expansion.Profile
end
