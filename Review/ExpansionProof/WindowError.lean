module

public import Review.ExpansionProof.WindowCompare

@[expose] public section

/-! # Absorbing exponential errors and passing to relative probabilities -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Filter Real Correction

variable {d j n : ℕ} {ρ δ θ : ℝ} {sharp : Bool}

def precision (d : ℕ) (sharp : Bool) : ℝ :=
  if sharp then 2/3 else rate d

theorem precision_pos (d : ℕ) (sharp : Bool) : 0 < precision d sharp := by
  unfold precision
  split
  · norm_num
  · exact rate_pos _

theorem precision_le (d : ℕ) (sharp : Bool) : precision d sharp ≤ 1 := by
  unfold precision
  split
  · norm_num
  · exact rate_le_one _

theorem slack_le (n : ℕ) (hr : 0 ≤ ρ) : slack n ρ ≤ n * ρ := by
  have hx : 0 ≤ (n:ℝ) * ρ := by positivity
  unfold slack
  split <;> linarith

/-- Even the smallest-support leading scale absorbs the analytic error
after shrinking the density window. This holds beyond the logarithmic range. -/
theorem absorb {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < cutoff d) :
    ∃ w : ℝ, 0 < w ∧ ∀ n : ℕ, 1 ≤ n → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ w →
      ∀ a : ℝ, a ≤ 1 →
      θ ^ n ≤ scale d n ρ (d+2) 2 * exp (-(slack n ρ)) * exp (-(a * log n)) := by
  have hb := hθ.trans hθ'
  have hg : 0 < log (cutoff d) - log θ := sub_pos.mpr (log_lt_log hθ hθ')
  refine ⟨(log (cutoff d) - log θ) / (d+1 : ℝ), by positivity, ?_⟩
  intro n hn ρ hr hw a ha
  have hw' := (le_div_iff₀ (by positivity : (0:ℝ) < d+1)).mp hw
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have hc : a ≤ (↑(d+2) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) d)]
  have hm := mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg (α := ℝ) n)
  have he := mul_le_mul_of_nonneg_right hc hlog
  unfold scale
  rw [← exp_log (pow_pos hθ n), ← exp_log (pow_pos hb n), log_pow, log_pow,
    ← exp_add, ← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  push_cast at he ⊢
  linarith only [he,hm,slack_le n hr]

/-- Both comparisons use the same leading family definition. -/
private theorem choose_leader {s : ℕ} {g : ℝ} (hd : 0 < d) (hn : 1 ≤ n)
    (hr : 0 ≤ ρ) (hs : sharp = true → d = 2)
    (hw : sharp = true → (n:ℝ)*ρ = (2/3)*log n) (ho : discarded sharp d s g) :
    ∃ t f, leader d t f ∧ scale d n ρ s g * exp (slack n ρ) ≤
      scale d n ρ t f * exp (-(slack n ρ)) * exp (-(precision d sharp * log n)) := by
  cases sharp with
  | false => exact compare hd hr ho n
  | true =>
    have hd2 := hs rfl
    subst d
    exact ⟨7, 3/2, Or.inr (Or.inl ⟨rfl,rfl⟩), compare_sharp ho hn (hw rfl)⟩

theorem ratio_of_bounds (hd : 0 < d) (hj : 2 ≤ d+j)
    (hl : Lower) (hu : Upper) (T : ℝ) (hs : sharp = true → d = 2)
    (hθ : 0 < θ) (hθ' : θ < cutoff d) :
    ∃ K w : ℝ, 0 < K ∧ 0 < w ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
      (sharp = true → (n:ℝ)*ρ = (2/3)*log n) →
      0 < main d j n ρ δ ∧
      ∀ e : ℝ, (e = 0 ∨ e = 1) → ∀ R : ℝ,
        |R - correction d j (n-j) n ρ δ e| ≤ θ ^ n →
        |R / main d j n ρ δ - approx sharp d j n ρ δ / main d j n ρ δ| ≤
          K * (n:ℝ) ^ (-precision d sharp) := by
  obtain ⟨A,w₁,hA,hw₁,hL⟩ := hl d j hd hj T
  obtain ⟨C,w₂,hC,hw₂,hU⟩ := hu d j hd hj sharp hs T
  obtain ⟨w₃,hw₃,habs⟩ := absorb hθ hθ'
  refine ⟨(1+C)*A, min w₁ (min w₂ w₃), by positivity, by positivity, ?_⟩
  filter_upwards [hL, hU, eventually_ge_atTop (1 : ℕ)] with n hL' hU' hn
  intro ρ δ hr hρ hδ hwindow
  obtain ⟨h1,h23⟩ := le_min_iff.mp hρ
  obtain ⟨h2,h3⟩ := le_min_iff.mp h23
  have lower := hL' ρ δ hr h1 hδ
  have hmin := lower (d+2) 2 (Or.inr (Or.inr ⟨le_rfl,by omega,rfl⟩))
  have hpos : 0 < main d j n ρ δ :=
    pos_of_mul_pos_right ((mul_pos (scale_pos _ _ _ _ _) (exp_pos _)).trans_le hmin) hA.le
  refine ⟨hpos, ?_⟩
  intro e he R hR
  obtain ⟨s,g,hsg,hm⟩ := hU' ρ δ hr h2 hδ e he
  obtain ⟨t,f,htf,hco⟩ := choose_leader hd hn hr hs hwindow hsg
  have hbase := habs n hn ρ hr h3 _ (precision_le d sharp)
  have h₀ := hbase.trans
    (mul_le_mul_of_nonneg_right hmin (exp_pos _).le)
  have h₁ := hco.trans
    (mul_le_mul_of_nonneg_right (lower _ _ htf) (exp_pos _).le)
  rw [mul_assoc] at hm
  rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos,
    Real.rpow_def_of_pos (by positivity : (0:ℝ) < n), mul_neg, mul_comm (log n)]
  exact (abs_sub_le _ _ _).trans <|
    (add_le_add hR hm).trans <| by
      have h₃ := mul_le_mul_of_nonneg_left h₁ hC.le
      linarith only [h₀,h₃]

end FiniteMath.Boundary.Expansion.Window
end
