module

public import Review.BallsTiltProof.DisjointTilt

@[expose] public section

/-! The expected number of high scores as a function of the level. -/

noncomputable section
namespace BallsRows
open Finset Filter Topology
open scoped Classical

lemma level_facts {h : ℕ} (hh : 1 ≤ h) (x₁ M : ℝ) : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧ M ≤ √((2 * h - 1) * Real.log n) ∧ ∀ x, |x| ≤ x₁ →
    √((2 * h - 1) * Real.log n) / 2 ≤ level h n x ∧ level h n x ≤ 2 * √((2 * h - 1) * Real.log n) := by
  have L := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [L.eventually_ge_atTop (1 + (|M| + 2 * |x₁| + 1) ^ 2)] with n hn
  simp only [Function.comp] at hn
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨v, hv⟩ : ∃ v, v = √((2 * h - 1) * Real.log n) := ⟨_, rfl⟩
  rw [← hv]
  have a0 := abs_nonneg x₁
  have m0 := abs_nonneg M
  have v1 : |M| + 2 * |x₁| + 1 ≤ v := by
    rw [hv]; refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (|M| + 2 * |x₁| + 1)]
  have v0 : 0 < v := by linarith
  refine ⟨by nlinarith [sq_nonneg (|M| + 2 * |x₁| + 1)], by linarith [le_abs_self M], fun x hx => ?_⟩
  unfold level; rw [← hv]
  have b : |x / v| ≤ 1 := by
    rw [abs_div, abs_of_pos v0, div_le_one v0]; linarith [le_abs_self x₁]
  obtain ⟨b1, b2⟩ := abs_le.1 b
  have b3 : |x / v| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos v0, div_le_iff₀ v0]; linarith [le_abs_self x₁]
  obtain ⟨b4, b5⟩ := abs_le.1 b3
  constructor <;> linarith

lemma level_sq {h n : ℕ} (x : ℝ) (hv : 0 < √((2 * h - 1) * Real.log n)) :
    level h n x ^ 2 = √((2 * h - 1) * Real.log n) ^ 2 + 2 * x + (x / √((2 * h - 1) * Real.log n)) ^ 2 := by
  unfold level; field_simp; ring

lemma Q_anti {u v : ℝ} (h : u ≤ v) : BallsGumbel.Q v ≤ BallsGumbel.Q u :=
  MeasureTheory.measureReal_mono (Set.Ioi_subset_Ioi h)

set_option maxHeartbeats 1000000 in
/-- A small change of x changes the rate by a factor near one. -/
theorem rate_near {h : ℕ} (hh : 1 ≤ h) (x₁ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ x x', |x| ≤ x₁ → x' ≤ x + δ → |x'| ≤ x₁ →
    (1 - ε) * rate h n x ≤ rate h n x' := by
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 4 * δ ≤ ε := ⟨min 1 (ε / 4), by positivity, min_le_left _ _, by linarith [min_le_right (1 : ℝ) (ε / 4)]⟩
  refine ⟨δ, d0, ?_⟩
  filter_upwards [level_facts hh x₁ (2 + 2 / δ + x₁ ^ 2 / δ)] with n hn x x' hx hs hx'
  obtain ⟨l1, hM, H⟩ := hn
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have q0 : ∀ u, 0 ≤ BallsGumbel.Q u := fun u => by unfold BallsGumbel.Q; positivity
  unfold rate
  rcases le_total x' x with le | le
  · have : BallsGumbel.Q (level h n x) ≤ BallsGumbel.Q (level h n x') := by
      refine Q_anti ?_
      unfold level; gcongr
    have c := q0 (level h n x)
    calc (1 - ε) * (n.choose h * BallsGumbel.Q (level h n x)) ≤ 1 * (n.choose h * BallsGumbel.Q (level h n x)) := by gcongr; linarith
      _ ≤ _ := by rw [one_mul]; gcongr
  obtain ⟨u1, u2⟩ := H x hx
  obtain ⟨u3, u4⟩ := H x' hx'
  have v0 : 0 < √((2 * h - 1) * Real.log n) := by have : 0 ≤ 2 / δ + x₁ ^ 2 / δ := by positivity
                                                  linarith
  have s1 := level_sq x v0
  have s2 := level_sq x' v0
  have e : level h n x' = level h n x + (x' - x) / √((2 * h - 1) * Real.log n) := by unfold level; ring
  obtain ⟨v, hv⟩ : ∃ v, v = √((2 * h - 1) * Real.log n) := ⟨_, rfl⟩
  rw [← hv] at hM u1 u2 u3 u4 v0 s1 s2 e
  obtain ⟨u, hu⟩ : ∃ u, u = level h n x := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u, u = level h n x' := ⟨_, rfl⟩
  rw [← hu] at u1 u2 s1 e ⊢
  rw [← hu'] at u3 u4 s2 e ⊢
  have p1 : 0 ≤ 2 / δ := by positivity
  have p2 : 0 ≤ x₁ ^ 2 / δ := by positivity
  have v1 : 2 ≤ v := by linarith
  have vd : 2 ≤ δ * v := by
    have : 2 / δ ≤ v := by linarith
    rwa [div_le_iff₀' d0] at this
  have ux : x₁ ^ 2 ≤ δ * v := by
    have : x₁ ^ 2 / δ ≤ v := by linarith
    rwa [div_le_iff₀' d0] at this
  have g1 : u' ≤ (1 + δ) * u := by
    have : (x' - x) / v ≤ δ := by rw [div_le_iff₀ v0]; nlinarith
    rw [e]; nlinarith
  have u'0 : 0 < u' := by linarith
  have u0 : 0 < u := by linarith
  have g2 : 1 / u' ^ 2 ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ u' := by linarith
    have : u' ≤ u' ^ 2 := by nlinarith
    nlinarith
  have g3 : u' ^ 2 / 2 - u ^ 2 / 2 ≤ 2 * δ := by
    have : (x' / v) ^ 2 ≤ 2 * δ := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have : x' ^ 2 ≤ x₁ ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hx').1]) (abs_le.1 hx').2
      nlinarith
    have := sq_nonneg (x / v)
    rw [s1, s2]; linarith
  have m1 := (BallsGumbel.mills u'0).2
  have m2 := (BallsGumbel.mills u0).1
  have f1 : Real.exp (-(2 * δ)) * BallsGumbel.phi u ≤ BallsGumbel.phi u' := by
    unfold BallsGumbel.phi
    rw [mul_left_comm, ← Real.exp_add]
    gcongr; linarith
  have f2 : 1 - 2 * δ ≤ Real.exp (-(2 * δ)) := by linarith [Real.add_one_le_exp (-(2 * δ))]
  have ph := BallsGumbel.phi_pos u
  have key : (1 - 2 * δ) * BallsGumbel.Q u ≤ (1 + δ) ^ 2 * BallsGumbel.Q u' := by
    calc (1 - 2 * δ) * BallsGumbel.Q u ≤ Real.exp (-(2 * δ)) * (BallsGumbel.phi u / u) := by
          have := q0 u
          gcongr
      _ = (Real.exp (-(2 * δ)) * BallsGumbel.phi u) / u := by ring
      _ ≤ BallsGumbel.phi u' / u := by gcongr
      _ ≤ (1 + δ) * (BallsGumbel.phi u' / u') := by
          rw [← mul_div_assoc, div_le_div_iff₀ u0 u'0]
          have := mul_le_mul_of_nonneg_left g1 (BallsGumbel.phi_pos u').le
          linarith
      _ ≤ (1 + δ) * ((1 + δ) * BallsGumbel.Q u') := by
          have := q0 u'
          gcongr; exact m1.trans (by gcongr)
      _ = _ := by ring
  have key2 : (1 - ε) * BallsGumbel.Q u ≤ BallsGumbel.Q u' := by
    by_cases e1 : 1 ≤ ε
    · have := mul_nonneg (sub_nonneg.2 e1) (q0 u); nlinarith [q0 u']
    · push Not at e1
      have c1 : (1 - 4 * δ) * (1 + δ) ^ 2 ≤ 1 - 2 * δ := by nlinarith [mul_nonneg d0.le (sq_nonneg δ), sq_nonneg δ]
      have c2 : (1 - 4 * δ) * (1 + δ) ^ 2 * BallsGumbel.Q u ≤ (1 + δ) ^ 2 * BallsGumbel.Q u' := (mul_le_mul_of_nonneg_right c1 (q0 u)).trans key
      have c3 : (1 - 4 * δ) * BallsGumbel.Q u ≤ BallsGumbel.Q u' := by
        refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (1 + δ) ^ 2 by positivity)
        linarith
      exact (mul_le_mul_of_nonneg_right (by linarith) (q0 u)).trans c3
  calc _ = n.choose h * ((1 - ε) * BallsGumbel.Q u) := by ring
    _ ≤ _ := by gcongr

/-- The rate is large. -/
theorem rate_ge {h : ℕ} (hh : 1 ≤ h) (x₁ : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ x, |x| ≤ x₁ → (n : ℝ) ^ (1 / 4 : ℝ) ≤ rate h n x := by
  obtain ⟨C, hC⟩ : ∃ C, C = 8 * h * (Real.sqrt (2 * Real.pi) * Real.exp (x₁ + 1) * 2 ^ h * h.factorial) := ⟨_, rfl⟩
  filter_upwards [level_facts hh x₁ (2 + |x₁|), BallsTilt.ev_log C 1 (s := 1 / 4) (by norm_num), eventually_ge_atTop (2 * h + 1)] with n hn hl n1 x hx
  obtain ⟨l1, hM, H⟩ := hn
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨u1, u2⟩ := H x hx
  have a0 := abs_nonneg x₁
  have v0 : 0 < √((2 * h - 1) * Real.log n) := by linarith
  have s1 := level_sq x v0
  have s2 := Real.sq_sqrt (show 0 ≤ (2 * h - 1) * Real.log n by nlinarith)
  obtain ⟨v, hv⟩ : ∃ v, v = √((2 * h - 1) * Real.log n) := ⟨_, rfl⟩
  rw [← hv] at hM u1 u2 v0 s1 s2
  obtain ⟨u, hu⟩ : ∃ u, u = level h n x := ⟨_, rfl⟩
  unfold rate
  rw [← hu] at u1 u2 s1 ⊢
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have u0 : 1 ≤ u := by linarith
  have u3 : u ≤ 4 * h * Real.log n := by
    have : v ≤ v ^ 2 := by nlinarith
    rw [s2] at this; nlinarith
  have xv : (x / v) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    refine sq_le_sq' ?_ ?_ <;> linarith [(abs_le.1 hx).1, (abs_le.1 hx).2, le_abs_self x₁]
  have e1 : u ^ 2 / 2 ≤ h * Real.log n - Real.log n / 2 + (x₁ + 1) := by
    rw [s1, s2]; linarith [(abs_le.1 hx).2]
  have p : (Real.sqrt (2 * Real.pi))⁻¹ * (((n : ℝ) ^ h)⁻¹ * √n * (Real.exp (x₁ + 1))⁻¹) ≤ BallsGumbel.phi u := by
    unfold BallsGumbel.phi
    gcongr
    calc _ = Real.exp (-(h * Real.log n) + Real.log n / 2 + -(x₁ + 1)) := by
          rw [Real.exp_add _ (-(x₁ + 1)), Real.exp_add (-(h * Real.log n)), Real.exp_neg, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), Real.exp_half, Real.exp_log n0]
      _ ≤ _ := by gcongr; linarith
  have q1 : BallsGumbel.phi u / u ≤ 2 * BallsGumbel.Q u := by
    refine (BallsGumbel.mills (by linarith)).2.trans ?_
    have : BallsGumbel.Q u = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi u) := rfl
    have q0 : 0 ≤ BallsGumbel.Q u := by rw [this]; positivity
    gcongr
    have : 1 / u ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have c : (n : ℝ) ^ h ≤ 2 ^ h * h.factorial * n.choose h := by
    have a1 : (n + 1 - h) ^ h ≤ h.factorial * n.choose h := by
      have := Nat.pow_sub_le_descFactorial n h
      rwa [Nat.descFactorial_eq_factorial_mul_choose] at this
    have a2 : (n : ℝ) ≤ 2 * ((n + 1 - h : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n + 1 - h))
    calc (n : ℝ) ^ h ≤ (2 * ((n + 1 - h : ℕ) : ℝ)) ^ h := by gcongr
      _ = 2 ^ h * ((n + 1 - h : ℕ) : ℝ) ^ h := by rw [mul_pow]
      _ ≤ 2 ^ h * (h.factorial * n.choose h) := by gcongr; exact_mod_cast a1
      _ = _ := by ring
  rw [pow_one] at hl
  have c0 : (0 : ℝ) < n.choose h := by exact_mod_cast Nat.choose_pos (by omega)
  have l0 : 0 < Real.log n := by linarith
  -- assemble
  have r : √(n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add n0, Real.sqrt_eq_rpow]; norm_num
  have f : √(n : ℝ) ≤ C * Real.log n * (n.choose h * BallsGumbel.Q u) := by
    have k1 : (Real.sqrt (2 * Real.pi))⁻¹ * (((n : ℝ) ^ h)⁻¹ * √n * (Real.exp (x₁ + 1))⁻¹) ≤ 2 * BallsGumbel.Q u * u := by
      refine p.trans ?_
      rwa [div_le_iff₀ (by linarith)] at q1
    have q0 : 0 ≤ BallsGumbel.Q u := by unfold BallsGumbel.Q; positivity
    have pi0 : 0 < Real.sqrt (2 * Real.pi) := by positivity
    calc √(n : ℝ) = (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ h * Real.exp (x₁ + 1)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * (((n : ℝ) ^ h)⁻¹ * √n * (Real.exp (x₁ + 1))⁻¹)) := by field_simp
      _ ≤ (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ h * Real.exp (x₁ + 1)) * (2 * BallsGumbel.Q u * u) := by gcongr
      _ ≤ (Real.sqrt (2 * Real.pi) * (2 ^ h * h.factorial * n.choose h) * Real.exp (x₁ + 1)) * (2 * BallsGumbel.Q u * (4 * h * Real.log n)) := by gcongr
      _ = _ := by rw [hC]; ring
  have q4 : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have q0 : 0 ≤ n.choose h * BallsGumbel.Q u := by unfold BallsGumbel.Q; positivity
  refine le_of_mul_le_mul_left ?_ q4
  rw [← r]
  exact f.trans (mul_le_mul_of_nonneg_right hl q0)

end BallsRows
