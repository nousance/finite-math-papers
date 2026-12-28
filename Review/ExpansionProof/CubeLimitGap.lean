module

public import Review.ExpansionProof.CubeLimitVariation
public import Review.ExpansionProof.CubeTarget

@[expose] public section

/-! # Applying the uniform cube estimates along the logarithmic window -/

noncomputable section
namespace FiniteMath.Boundary

open Finset Filter Topology
open scoped Classical
open _root_.RareZero.Window

variable {ρ δ : ℕ → ℝ} {y s : ℝ}

/-- Both estimates apply when the number of columns is the asymptotic index.
The two scaling assumptions already imply eventual validity of the law. -/
theorem cube_gap_window (gap : CubeGap)
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 s)) :
    Tendsto (fun n => prob (ρ n) (pos (ρ n) (δ n)) (neg (ρ n) (δ n))
      (fun x : Sample (n - 1) n => cubeS x ≠ cubeX x)) atTop (𝓝 0) ∧
    Tendsto (fun n => cubeMean (ρ n) (δ n) (n - 1)) atTop
      (𝓝 (2 * Real.exp (-y) + Real.exp (-y)^2 * Real.cosh (4 * s))) := by
  obtain ⟨ρ₀, c, hρ, hc, hc', hgap⟩ := gap (|s|+1) (by positivity)
  have hT := hs.eventually (gt_mem_nhds (show s < |s| + 1 by linarith [le_abs_self s]))
  have h : ∀ᶠ n in atTop,
      prob (ρ n) (pos (ρ n) (δ n)) (neg (ρ n) (δ n))
        (fun x : Sample (n - 1) n => cubeS x ≠ cubeX x) ≤ c^(n - 1) ∧
      |cubeMean (ρ n) (δ n) (n - 1) - cubeMeanApprox (ρ n) (δ n) n| ≤ c^(n - 1) := by
    filter_upwards [(tendsto_sub_atTop_nat 1).eventually hgap, density_eventually_in_window hw hρ,
      hT, eventually_ge_atTop 1] with n hg hr ht hn
    have hδ : ((n - 1 : ℕ) : ℝ) * δ n ^ 2 ≤ |s| + 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1)) (sq_nonneg _)).trans ht.le
    have he := hg (ρ n) (δ n) hr.1 hr.2 hδ
    rw [Nat.sub_add_cancel hn] at he
    exact he
  have hz : Tendsto (fun n : ℕ => c^(n - 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').comp (tendsto_sub_atTop_nat 1)
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_
      (h.mono fun _ he => he.1)
    filter_upwards [cube_law_eventually hw hs] with n hl
    exact prob_nonneg hl.1 hl.2.1 hl.2.2 _
  · have ha := cubeMeanApprox_limit hw hs
    have hlow := ha.sub hz
    have hhigh := ha.add hz
    rw [sub_zero] at hlow
    rw [add_zero] at hhigh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    · filter_upwards [h] with n he
      linarith [(abs_le.mp he.2).1]
    · filter_upwards [h] with n he
      linarith [(abs_le.mp he.2).2]

private theorem cube_event_distance {m l : ℕ} {r p b : ℝ}
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (E : ℕ → Prop) :
    |prob r p b (fun x : Sample m l => E (cubeS x)) -
      prob r p b (fun x : Sample m l => E (cubeX x))| ≤
      prob r p b (fun x : Sample m l => cubeS x ≠ cubeX x) := by
  let D := fun x : Sample m l => cubeS x ≠ cubeX x
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine le_trans (prob_mono hr hp hb ?_) (prob_or_le hr hp hb D _)
    intro x hx
    exact or_iff_not_imp_left.mpr fun h => (not_ne_iff.mp h) ▸ hx
  · rw [sub_le_iff_le_add]
    refine le_trans (prob_mono hr hp hb ?_) (prob_or_le hr hp hb D _)
    intro x hx
    exact or_iff_not_imp_left.mpr fun h => (not_ne_iff.mp h).symm ▸ hx

/-- Uniform convergence on all events of section sizes. The target is the
pushforward of Poisson mass by doubling. -/
theorem cube_transition_tv (gap : CubeGap)
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 s)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ E : ℕ → Prop,
      |prob (ρ n) (pos (ρ n) (δ n)) (neg (ρ n) (δ n))
        (fun x : Sample (n - 1) n => E (cubeS x)) -
        ∑' k, if E (2 * k) then cubePoisson (Real.exp (-y)) k else 0| < ε := by
  intro ε hε
  have hhalf := half_pos hε
  filter_upwards [cube_law_eventually hw hs, cube_zeroFree_variation hw hs _ hhalf,
    (cube_gap_window gap hw hs).1.eventually (gt_mem_nhds hhalf)] with n hl hx hg
  intro E
  have h₁ := (cube_event_distance (m := n - 1) (l := n) hl.1 hl.2.1 hl.2.2 E).trans_lt hg
  have h₂ := hx (fun k => E (2 * k))
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

end FiniteMath.Boundary
end
