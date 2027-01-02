module

public import Review.ExpansionProof.LinkWindowDefs
public import Review.ExpansionProof.CubeLimitAnalysis

@[expose] public section

/-!
# The signed triple and two-pair contributions in the joint window

For a block of size s, divide its normalized mass by (1−ρ)^s. The
all-zero column contributes a multiple of ρ^s and disappears at the
scale n. The remaining term keeps the sign orientation in its exponent.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Filter Topology
open _root_.RareZero.Window _root_.NearFair.Profiles

variable {ρ δ : ℕ → ℝ} {y t : ℝ}

/-- The two window limits already give eventual entry into any fixed
positive density window and any bias budget strictly larger than t. -/
theorem window_near_fair
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t))
    {w T : ℝ} (hw₀ : 0 < w) (hT : t < T) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ ρ n ∧ ρ n ≤ w ∧ (n : ℝ) * δ n ^ 2 ≤ T := by
  filter_upwards [density_eventually_in_window hw hw₀, ht.eventually_le_const hT] with n h h'
  exact ⟨h.1, h.2, h'⟩

theorem window_block_limit
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t))
    (s : ℕ) (hs : 2 ≤ s) (k a : ℝ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ r d, f r d = k * r^s + (1 - r)^s * (1 + a * d^2)) :
    Tendsto (fun n : ℕ => (n : ℝ)^s * (f (ρ n) (δ n))^n) atTop
      (𝓝 (Real.exp (-y)^s * Real.exp (a*t))) := by
  have hr := density_tendsto_zero hw
  have hz : Tendsto (fun n : ℕ => (n : ℝ) * ρ n ^ s) atTop (𝓝 0) := by
    have h := (nat_mul_density_sq_tendsto_zero hw).mul (hr.pow (s - 2))
    simpa only [mul_assoc, ← pow_add, Nat.add_sub_of_le hs, zero_mul] using h
  have hb : Tendsto (fun n => (1 - ρ n)^s) atTop (𝓝 1) := by
    simpa using (hr.const_sub 1).pow s
  let u := fun n => f (ρ n) (δ n) / (1 - ρ n)^s
  have hu : Tendsto (fun n : ℕ => (n : ℝ) * (u n - 1)) atTop (𝓝 (a*t)) := by
    have h := ((hz.const_mul k).div hb one_ne_zero).add (ht.const_mul a)
    rw [mul_zero, zero_div, zero_add] at h
    apply h.congr'
    filter_upwards [hb.eventually (lt_mem_nhds zero_lt_one)] with n hn
    dsimp only [u, Pi.div_apply]
    rw [hf]
    have hne : (1 - ρ n)^s ≠ 0 := hn.ne'
    field_simp
    ring
  have h := ((cube_clean_scale hw).pow s).mul (tendsto_pow_of_nat_mul_sub_one hu)
  apply h.congr'
  filter_upwards [hb.eventually (lt_mem_nhds zero_lt_one)] with n hn
  dsimp only [u]
  rw [mul_pow, pow_right_comm (1 - ρ n) n s, mul_assoc, ← mul_pow, mul_div_cancel₀ _ hn.ne']

/-- The two triple orientations give exponents 12t and −4t. The mixed
orientation has three possible exceptional labels. -/
theorem triple_limit
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => (4 : ℝ)^n * tripleTerm n (ρ n) (δ n)) atTop
      (𝓝 (tripleLimit y t)) := by
  have hp := window_block_limit hw ht 3 (by decide) 4 12
    (fun r d => 4 * (r^3 + pos r d ^ 3 + neg r d ^ 3)) (by
      intro r d
      unfold pos neg
      ring)
  have hm := window_block_limit hw ht 3 (by decide) 4 (-4)
    (fun r d => 4 * (r^3 + pos r d * neg r d * (pos r d + neg r d))) (by
      intro r d
      unfold pos neg
      ring)
  have h := ((tendsto_choose_div_pow 3).mul (hp.add (hm.const_mul 3))).const_mul 2
  have he : 2 * (1 / ((3 : ℕ).factorial : ℝ) *
      (Real.exp (-y)^3 * Real.exp (12*t) + 3 * (Real.exp (-y)^3 * Real.exp (-4*t)))) =
      tripleLimit y t := by
    norm_num [tripleLimit, Nat.factorial]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  dsimp only [tripleTerm]
  rw [mul_pow (4 : ℝ), mul_pow (4 : ℝ)]
  field_simp

/-- The two signs on a pair give the hyperbolic cosine. The two
independent pairs give its square. -/
theorem pairs_limit
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => (4 : ℝ)^n * pairsTerm n (ρ n) (δ n)) atTop
      (𝓝 (pairsLimit y t)) := by
  have hp := window_block_limit hw ht 2 (by decide) 2 4
    (fun r d => 2 * pairPlus r d) (fun _ _ => by rw [pairPlus_eq]; ring)
  have hm := window_block_limit hw ht 2 (by decide) 2 (-4)
    (fun r d => 2 * pairMinus r d) (fun _ _ => by rw [pairMinus_eq]; ring)
  have h := ((tendsto_choose_div_pow 4).mul ((hp.add hm).pow 2)).const_mul 6
  have he : 6 * (1 / ((4 : ℕ).factorial : ℝ) *
      (Real.exp (-y)^2 * Real.exp (4*t) + Real.exp (-y)^2 * Real.exp (-4*t))^2) =
      pairsLimit y t := by
    rw [pairsLimit, Real.cosh_eq, neg_mul]
    norm_num [Nat.factorial]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ)^n = ((2 : ℝ)^n)^2 := by
    rw [pow_right_comm]
    norm_num
  dsimp only [pairsTerm, pairPlus, pairMinus]
  rw [mul_pow (2 : ℝ), mul_pow (2 : ℝ), h4]
  field_simp

end FiniteMath.Boundary.Links
end
