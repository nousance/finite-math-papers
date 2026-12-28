module

public import Review.ExpansionProof.Law

@[expose] public section

/-! # Parameter choices in the exponential tail estimate -/

noncomputable section
namespace FiniteMath.Boundary.Smith

open Filter Real

theorem eventually_small (T : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ δ : ℝ, m * δ^2 ≤ T → |δ| ≤ a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (T / a^2)
  filter_upwards [eventually_ge_atTop n] with m hm δ hδ
  have h1 : T < (m : ℝ) * a^2 := (div_lt_iff₀ (by positivity : 0 < a^2)).mp
    (hn.trans_le (by exact_mod_cast hm))
  have h2 := lt_of_mul_lt_mul_left (hδ.trans_lt h1) (Nat.cast_nonneg m)
  nlinarith [sq_abs δ]

theorem eventually_five {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, 5 ≤ exp (c*m) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4/c)
  filter_upwards [eventually_ge_atTop n] with m hm
  have h := (div_lt_iff₀ hc).mp (hn.trans_le (by exact_mod_cast hm : (n : ℝ) ≤ m))
  linarith only [h, Real.add_one_le_exp (c*m)]

theorem entry_bounds {ρ δ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/4) (hd : |δ| ≤ 1/10) :
    1/4 ≤ pos ρ δ ∧ 1/4 ≤ neg ρ δ ∧ pos ρ δ ≤ 3/5 ∧ neg ρ δ ≤ 3/5 := by
  obtain ⟨hm, hp⟩ := abs_le.mp hd
  unfold pos neg
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hm)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hp)]
  · nlinarith [mul_nonneg hr (show 0 ≤ (1/2 : ℝ) + δ by linarith)]
  · nlinarith [mul_nonneg hr (show 0 ≤ (1/2 : ℝ) - δ by linarith)]

theorem cutoff {t c₂ : ℝ} (ht : t ≤ c₂/4) (ht' : 0 < t) {m : ℕ}
    (hmt : 5 ≤ exp (t*m)) : 2 * exp (t*m) ^ 2 ≤ exp (c₂ * m) := by
  calc
    _ ≤ exp (t*m) * exp (t*m) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = exp ((3*t) * m) := by rw [sq, ← exp_add, ← exp_add]; congr 1; ring
    _ ≤ _ := exp_le_exp.mpr <| mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem normalized {P lam t : ℝ} {m : ℕ} (hl : 0 < lam) (hl' : lam ≤ t/4)
    (h : P * (exp (t*m) / 2) ≤ exp ((lam * log 2 + t/4)*m)) :
    P ≤ 2 * exp (-((t/2)*m)) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < exp (t*m) / 2)
  refine h.trans ?_
  have hx : lam * log 2 ≤ lam := by
    have hlog : log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left hlog hl.le).trans_eq (mul_one _)
  calc
    _ ≤ exp ((t/2)*m) := exp_le_exp.mpr <| mul_le_mul_of_nonneg_right
      (by linarith only [hx, hl']) (by positivity)
    _ = exp (-(t/2*m)) * exp (t*m) := by rw [← exp_add]; congr 1; ring
    _ = _ := by ring

theorem sum_cost {m : ℕ} {c t d a : ℝ} (h1 : 2*c ≤ t/2) (h2 : 2*c ≤ d)
    (h3 : 2*c ≤ 1) (h4 : 2*c ≤ a) (h5 : 5 ≤ exp (c*m)) :
    2 * exp (-((t/2)*m)) + exp (-(d*m)) + exp (-(m:ℝ)) + exp (-(a*m)) ≤
      exp (-(c*m)) := by
  have h : ∀ b : ℝ, 2*c ≤ b → exp (-(b*m)) ≤ exp (-(2*c*m)) :=
    fun b hb => exp_le_exp.mpr <| neg_le_neg <| mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m)
  calc
    _ ≤ 5 * exp (-(2*c*m)) := by
      have ho := h 1 h3
      rw [one_mul] at ho
      linarith only [h (t/2) h1, h d h2, ho, h a h4]
    _ ≤ exp (c*m) * exp (-(2*c*m)) := mul_le_mul_of_nonneg_right h5 (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

end FiniteMath.Boundary.Smith
end
