module

public import Review.ExpansionSuppProof.Threshold
public import Review.ExpansionProof.HexadGain
public import Review.ExpansionProof.Bias

@[expose] public section

/-! # The limit of one oriented space and of every retained mass -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Filter Topology Real Core Correction Window Place
open scoped Classical

variable {m n d j s : ℕ}

/-- No accepted word of a listed space has exactly one zero on the active set. -/
theorem gain_strict {V : Core.Space m} (hV : V ∈ strict m d) : gain V = 0 := by
  obtain ⟨P⟩ := exists_chart V
  have hc := (strict_iff_count.mp hV).2.2
  exact gain_eq_zero fun i hi =>
    P.forcedZero_empty (Chart.strict_ternary hc P) (strict_nonempty hV) hi

theorem strict_pos {V : Core.Space m} (hV : V ∈ strict m d) : 0 < fair V := by
  have : (0:ℝ) < (accepted V).card := by exact_mod_cast card_pos.mpr (strict_nonempty hV)
  unfold fair
  positivity

theorem square_sum (A : Finset (Fin m)) (x : Fin m → ℝ) :
    (∑ i ∈ A, x i)^2 = ∑ i ∈ A, x i ^ 2 + 2 * ∑ i ∈ A, ∑ j ∈ A with i < j, x i * x j := by
  have h1 : ∑ i ∈ A, ∑ j ∈ A with j < i, x i * x j = ∑ i ∈ A, ∑ j ∈ A with i < j, x i * x j := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [mul_comm]
  have h2 : ∑ i ∈ A, x i ^ 2 = ∑ i ∈ A, ∑ j ∈ A, if i = j then x i * x j else 0 := by
    refine sum_congr rfl fun i hi => ?_
    rw [sum_ite_eq, ite_eq_left hi, pow_two]
  rw [pow_two, sum_mul_sum, two_mul]
  nth_rw 1 [← h1]
  rw [h2]
  simp only [sum_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

/-- The coefficient of the bias, twice the conditional mean of the squared sum less s. -/
def tiltV (V : Core.Space m) : ℝ :=
  2 * ((∑ y ∈ accepted V, ((∑ i ∈ active V, signs y i)^2 - (active V).card)) / (accepted V).card)

theorem tilt_sigma (V : Core.Space m) : tiltV V = sigma V := by
  have h (y : Fin m → Bool) : (∑ i ∈ active V, signs y i)^2 - (active V).card =
      2 * ∑ i ∈ active V, ∑ j ∈ active V with i < j, signs y i * signs y j := by
    have h1 : ∑ i ∈ active V, signs y i ^ 2 = (active V).card := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      change sign (y i) ^ 2 = _
      rw [pow_two, Core.sign_mul_self, Nat.cast_one]
    rw [square_sum, h1]
    ring
  rw [tiltV, sigma, sum_congr rfl fun y _ => h y, ← mul_sum]
  ring

/-- The joint window. -/
structure Joint (ρ δ : ℕ → ℝ) (y t : ℝ) : Prop where
  prob : ∀ n, 0 ≤ ρ n ∧ ρ n ≤ 1 ∧ |δ n| ≤ 1/2
  zeros : Tendsto (fun n : ℕ => (n:ℝ) * ρ n - log n) atTop (𝓝 y)
  bias : Tendsto (fun n : ℕ => (n:ℝ) * δ n ^ 2) atTop (𝓝 t)

theorem Joint.regime {ρ δ : ℕ → ℝ} {y t : ℝ} (h : Joint ρ δ y t) : S.Regime ρ δ := by
  refine ⟨h.prob, ?_, ?_⟩
  · have h1 : Tendsto (fun n : ℕ => log (n:ℝ) / n) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      exact h0.congr fun n => by simp
    have h2 : Tendsto (fun n : ℕ => ((n:ℝ) * ρ n - log n) * (n:ℝ)⁻¹) atTop (𝓝 (y * 0)) :=
      h.zeros.mul tendsto_inv_atTop_nhds_zero_nat
    have h3 := h2.add h1
    rw [mul_zero, zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  · obtain ⟨T, hT⟩ := h.bias.bddAbove_range
    exact ⟨T, fun n => hT ⟨n, rfl⟩⟩

/-- Lemma C1 on the side of the allowed spaces. -/
theorem oriented {V : Core.Space m} (hV : V ∈ strict m d) {ρ δ : ℕ → ℝ} {y t : ℝ}
    (h : Joint ρ δ y t) :
    Tendsto (fun n : ℕ => (n:ℝ)^(active V).card * (actual (ρ n) (pos (ρ n) (δ n))
      (neg (ρ n) (δ n)) V / fair V)^n) atTop
      (𝓝 (exp (-y) ^ (active V).card * exp (tiltV V * t))) := by
  have hf : 0 < fair V := strict_pos hV
  have h1 := bias_centered (a := 1) hf (.of_forall fun n => (h.prob n).1)
    (by simpa only [one_mul] using h.zeros) h.bias
  rw [biasExponent, gain_strict hV, zero_sub, exp_add, ← tilt_sigma] at h1
  rw [← exp_nat_mul, mul_neg, ← neg_mul]
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [one_mul, rpow_neg hn'.le, rpow_natCast, div_pow]
  field_simp

/-! ## Placing the active labels -/

/-- Listed spaces of a fixed normalized mass which use all labels. -/
def level (s d : ℕ) (β : ℝ) : Finset (Core.Space s) :=
  (strict s d).filter fun V => active V = univ ∧ 2^d * fair V = β

theorem sum_level_fiber {ρ δ β : ℝ} {I : Finset (Fin m)} (h : I.card = s) (n : ℕ) :
    ∑ V ∈ (strict m d).filter (fun V => active V = I ∧ 2^d * fair V = β), power n ρ δ V =
      ∑ U ∈ level s d β, power n ρ δ U := by
  refine sum_bij' (fun V _ => shrink h V) (fun U _ => inflate h U) ?_ ?_ ?_ ?_ ?_
  · intro V hV
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hV
    have he := inflate_shrink h V h2.le
    refine mem_filter.mpr ⟨(strict_inflate h _).mp (by rwa [he]), active_shrink h V h2, ?_⟩
    rw [← fair_inflate h, he, h3]
  · intro U hU
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hU
    exact mem_filter.mpr ⟨(strict_inflate h _).mpr h1, (active_inflate h _).mpr h2,
      by rw [fair_inflate, h3]⟩
  · exact fun V hV => inflate_shrink h V (mem_filter.mp hV).2.1.le
  · exact fun U _ => shrink_inflate h U
  · intro V hV
    have he := inflate_shrink h V (mem_filter.mp hV).2.1.le
    have hl : ρ + pos ρ δ + neg ρ δ = 1 := by
      unfold pos neg
      ring
    unfold power
    nth_rw 1 [← he]
    rw [actual_inflate h hl]

theorem sum_level_size {ρ δ β : ℝ} (n : ℕ) :
    ∑ V ∈ (strict m d).filter (fun V => (active V).card = s ∧ 2^d * fair V = β), power n ρ δ V =
      (m.choose s : ℝ) * ∑ U ∈ level s d β, power n ρ δ U := by
  let F := (strict m d).filter (fun V => (active V).card = s ∧ 2^d * fair V = β)
  let T := powersetCard s (univ : Finset (Fin m))
  have ht : ∀ V ∈ F, active V ∈ T :=
    fun V hV => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hV).2.1⟩
  have hc : T.card = m.choose s := by rw [show T = _ from rfl, card_powersetCard, card_fin]
  rw [← sum_fiberwise_of_maps_to ht, ← hc, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun I hI => ?_
  have h := (mem_powersetCard.mp hI).2
  rw [← sum_level_fiber h]
  refine sum_congr ?_ fun _ _ => rfl
  ext V
  simp only [F, mem_filter]
  constructor
  · exact fun ⟨⟨h1, _, h3⟩, h4⟩ => ⟨h1, h4, h3⟩
  · exact fun ⟨h1, h4, h3⟩ => ⟨⟨h1, by rw [h4, h], h3⟩, h4⟩

theorem sum_equal {ρ δ β : ℝ} (n : ℕ) :
    ∑ V ∈ (strict m d).filter (fun V => 2^d * fair V = β), power n ρ δ V =
      ∑ s ∈ range (2*d+7), (m.choose s : ℝ) * ∑ U ∈ level s d β, power n ρ δ U := by
  have ht : ∀ V ∈ (strict m d).filter (fun V => 2^d * fair V = β),
      (active V).card ∈ range (2*d+7) := fun V hV =>
    mem_range.mpr (Nat.lt_succ_of_le (strict_active_le (mem_filter.mp hV).1))
  rw [← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_level_size, filter_filter]
  exact sum_congr (filter_congr fun _ _ => and_comm) fun _ _ => rfl

/-- The sum over one retained mass, scaled by its power. -/
theorem equal_limit {β : ℝ} (hβ : 0 < β) {ρ δ : ℕ → ℝ} {y t : ℝ} (h : Joint ρ δ y t) (j : ℕ) :
    Tendsto (fun n : ℕ => (∑ V ∈ (strict (n-j) d).filter (fun V => 2^d * fair V = β),
      power n (ρ n) (δ n) V) / (β / 2^d)^n) atTop
      (𝓝 (∑ s ∈ range (2*d+7), exp (-y)^s / s.factorial *
        ∑ U ∈ level s d β, exp (tiltV U * t))) := by
  simp_rw [sum_equal, sum_div, mul_sum, sum_div]
  refine tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun U hU => ?_
  obtain ⟨h1, h2, h3⟩ := mem_filter.mp hU
  have h4 := oriented h1 h
  rw [h2, card_univ, Fintype.card_fin] at h4
  have h5 := (shifted (Partition.leading_choose s) j).mul h4
  have hf : fair U = β / 2^d := by rw [← h3, mul_div_cancel_left₀ _ (by positivity)]
  rw [show exp (-y)^s / s.factorial * exp (tiltV U * t) =
    1 / s.factorial * (exp (-y)^s * exp (tiltV U * t)) by ring]
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hf, div_pow]
  unfold power
  field_simp

end FiniteMath.Boundary.Expansion.Supp
end
