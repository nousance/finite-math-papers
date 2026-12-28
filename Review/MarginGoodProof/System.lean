module

public import Review.MarginCostProof.Inversion

@[expose] public section

/-! # One system of congruences

At most one character is large for given row phases. It is the same for every
column, so n columns lose the size of the group only once. -/

noncomputable section
namespace MarginGood
open Finset MeasureTheory MarginCost
open scoped Real Classical

/-- The quadratic decay in the distance from zero. -/
lemma dist_decay (x : T) : 8 * ‖x‖ ^ 2 ≤ 1 - (e x).re := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  -- choose the representative in the central interval
  set b : ℝ := a - round a with hb
  have hx : ((a : ℝ) : T) = (b : T) := by
    rw [hb, AddCircle.coe_sub]
    have : ((round a : ℝ) : T) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨round a, by simp⟩
    rw [this, sub_zero]
  have b2 : |b| ≤ 1 / 2 := by rw [hb]; exact abs_sub_round a
  show 8 * ‖((a : ℝ) : T)‖ ^ 2 ≤ 1 - (e ((a : ℝ) : T)).re
  have nb : ‖((a : ℝ) : T)‖ = |b| := by rw [UnitAddCircle.norm_eq]
  rw [nb, hx, e_re, sq_abs]
  have pi0 := Real.pi_pos
  have := Real.cos_le_one_sub_mul_cos_sq (x := 2 * π * b) (by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]; nlinarith)
  have h : 2 / π ^ 2 * (2 * π * b) ^ 2 = 8 * b ^ 2 := by field_simp; ring
  linarith [h]

lemma K_decay {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (x : T) :
    K p x ≤ Real.exp (-(8 * (p * (1 - p)) * ‖x‖ ^ 2)) := by
  refine (K_le p x).trans (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_left (dist_decay x) (mul_nonneg hp (sub_nonneg.2 hp1))
  linarith

/-- A large product forces small distances. -/
lemma distances_small {M : ℕ} {p b : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hb : 0 < b) (y : Fin M → T)
    (h : b < ∏ i, K p (y i)) : 8 * (p * (1 - p)) * ∑ i, ‖y i‖ ^ 2 ≤ -Real.log b := by
  have : b ≤ Real.exp (-(8 * (p * (1 - p)) * ∑ i, ‖y i‖ ^ 2)) := by
    calc b ≤ _ := h.le
      _ ≤ ∏ i, Real.exp (-(8 * (p * (1 - p)) * ‖y i‖ ^ 2)) :=
          prod_le_prod₀ (fun _ _ => K_nonneg _ _) fun _ _ => K_decay hp hp1 _
      _ = _ := by rw [← Real.exp_sum, sum_neg_distrib, mul_sum]
  have := (Real.log_le_iff_le_exp hb).2 this
  linarith

/-- Two different large products contradict separation of their phases. -/
lemma one_large {M : ℕ} {p b S : ℝ} (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b)
    (θ θ' : Fin M → T) (sep : ∀ u : T, S ≤ ∑ i, ‖θ i - θ' i + u‖ ^ 2)
    (big : -Real.log b * 4 < 8 * (p * (1 - p)) * S) (y : Fin M → T) (u u' : T)
    (h : b < ∏ i, K p (y i + u + θ i)) (h' : b < ∏ i, K p (y i + u' + θ' i)) : False := by
  have a1 := distances_small hp.le hp1.le hb _ h
  have a2 := distances_small hp.le hp1.le hb _ h'
  have q : 0 < 8 * (p * (1 - p)) := by have := sub_pos.2 hp1; positivity
  have tri : ∑ i, ‖θ i - θ' i + (u - u')‖ ^ 2 ≤
      2 * ∑ i, ‖y i + u + θ i‖ ^ 2 + 2 * ∑ i, ‖y i + u' + θ' i‖ ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have e : θ i - θ' i + (u - u') = (y i + u + θ i) - (y i + u' + θ' i) := by abel
    rw [e]
    have := norm_sub_le (y i + u + θ i) (y i + u' + θ' i)
    nlinarith [norm_nonneg ((y i + u + θ i) - (y i + u' + θ' i)),
      sq_nonneg (‖y i + u + θ i‖ - ‖y i + u' + θ' i‖), norm_nonneg (y i + u + θ i),
      norm_nonneg (y i + u' + θ' i)]
  have := mul_le_mul_of_nonneg_left ((sep (u - u')).trans tri) q.le
  linarith

/-- The probability of one system, in terms of the phase integral. -/
theorem system_core {M n : ℕ} {Z : Type*} [Fintype Z] [Nonempty Z] {p b : ℝ} (hb : 0 ≤ b)
    (θ : Z → Fin M → T) (w : Fin n → (Fin M → Bool) → ℝ)
    (good : ∀ (j : Fin n) (y : Fin M → T), ∃ z, Fintype.card Z * ‖transform (w j) y‖ ≤ ∏ i, K p (y i + θ z i) + b)
    (one : ∀ (y : Fin M → T) (u u' : T) (z z' : Z), z ≠ z' → ¬ (b < ∏ i, K p (y i + u + θ z i) ∧
      b < ∏ i, K p (y i + u' + θ z' i)))
    (r : Fin M → ℕ) (t : Fin n → ℕ) :
    (Fintype.card Z : ℝ) ^ n * restricted w r t ≤
      Fintype.card Z * ∫ y : Fin M → T, (Psi p y + 2 * b) ^ n := by
  set g : ℝ := (Fintype.card Z : ℝ) with hg
  have g0 : 0 ≤ g := Nat.cast_nonneg _
  have contP : Continuous fun y : Fin M → T => Psi p y := continuous_Psi p
  have cont : ∀ j, Continuous fun y : Fin M → T => ∫ u : T, ‖transform (w j) (fun i => y i + u)‖ := by
    intro j
    have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure T))
      (f := fun (y : Fin M → T) (u : T) => ‖transform (w j) (fun i => y i + u)‖) (s := Set.univ)
      (by simp only [Function.uncurry_def]; fun_prop) isCompact_univ
    rw [Measure.restrict_univ] at h
    exact h
  have pt : ∀ y : Fin M → T, g ^ n * ∏ j, ∫ u : T, ‖transform (w j) (fun i => y i + u)‖ ≤
      ∑ z, (Psi p (fun i => y i + θ z i) + 2 * b) ^ n := by
    intro y
    obtain ⟨z₀, hz⟩ : ∃ z₀, ∀ u z, z ≠ z₀ → ∏ i, K p (y i + u + θ z i) ≤ b := by
      by_cases h : ∃ z u, b < ∏ i, K p (y i + u + θ z i)
      · obtain ⟨z₀, u₀, h0⟩ := h
        exact ⟨z₀, fun u z hne => not_lt.1 fun h => one y u u₀ z z₀ hne ⟨h, h0⟩⟩
      · push Not at h
        exact ⟨Classical.arbitrary _, fun u z _ => h z u⟩
    have col : ∀ j, g * ∫ u : T, ‖transform (w j) (fun i => y i + u)‖ ≤
        Psi p (fun i => y i + θ z₀ i) + 2 * b := by
      intro j
      rw [← integral_const_mul]
      calc _ ≤ ∫ u : T, (∏ i, K p (y i + θ z₀ i + u) + 2 * b) := by
            apply integral_mono (integrable_of_continuous (by fun_prop))
              (integrable_of_continuous (by fun_prop))
            intro u
            obtain ⟨z, h⟩ := good j (fun i => y i + u)
            have re : ∏ i, K p (y i + θ z₀ i + u) = ∏ i, K p (y i + u + θ z₀ i) :=
              prod_congr rfl fun i _ => by rw [add_right_comm]
            have P0 : 0 ≤ ∏ i, K p (y i + u + θ z₀ i) := prod_nonneg fun _ _ => K_nonneg _ _
            show g * ‖transform (w j) (fun i => y i + u)‖ ≤ ∏ i, K p (y i + θ z₀ i + u) + 2 * b
            rw [re]
            refine h.trans ?_
            by_cases e : z = z₀
            · subst e; linarith
            · have := hz u z e; linarith
        _ = _ := by
            rw [integral_add (integrable_of_continuous (by fun_prop))
              (integrable_const _)]
            simp [Psi]
    calc _ = ∏ j : Fin n, (g * ∫ u : T, ‖transform (w j) (fun i => y i + u)‖) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      _ ≤ ∏ _j : Fin n, (Psi p (fun i => y i + θ z₀ i) + 2 * b) :=
          prod_le_prod₀ (fun j _ => mul_nonneg g0 (integral_nonneg fun _ => norm_nonneg _))
            fun j _ => col j
      _ = (Psi p (fun i => y i + θ z₀ i) + 2 * b) ^ n := by rw [prod_const, card_univ, Fintype.card_fin]
      _ ≤ _ := single_le_sum (f := fun z => (Psi p (fun i => y i + θ z i) + 2 * b) ^ n)
          (fun z _ => pow_nonneg (by have := Psi_nonneg p (fun i => y i + θ z i); linarith) _)
          (mem_univ z₀)
  calc _ ≤ g ^ n * ∫ y : Fin M → T, ∏ j, ∫ u : T, ‖transform (w j) (fun i => y i + u)‖ := by
        gcongr; exact inversion_le w r t
    _ = ∫ y : Fin M → T, g ^ n * ∏ j, ∫ u : T, ‖transform (w j) (fun i => y i + u)‖ :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ y : Fin M → T, ∑ z, (Psi p (fun i => y i + θ z i) + 2 * b) ^ n :=
        integral_mono (integrable_of_continuous (by fun_prop))
          (integrable_of_continuous (by fun_prop)) pt
    _ = ∑ z, ∫ y : Fin M → T, (Psi p (fun i => y i + θ z i) + 2 * b) ^ n :=
        integral_finsetSum _ fun z _ => integrable_of_continuous (by fun_prop)
    _ = ∑ _z : Z, ∫ y : Fin M → T, (Psi p y + 2 * b) ^ n := by
        apply sum_congr rfl
        intro z _
        exact integral_add_right_eq_self (μ := (volume : Measure (Fin M → T)))
          (fun y => (Psi p y + 2 * b) ^ n) (θ z)
    _ = _ := by simp [hg]

end MarginGood
