module

public import Review.ExpansionSuppMoreProof.Lower
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Comparing the bounds for overlaps and for missed matrices -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore.B

open Module Finset Filter Topology
open scoped Classical

variable {n d j : ℕ}

theorem copySum_eq (d n : ℕ) (l : ℝ) :
    V.copySum d n l = ∑ s ∈ Icc (d+2) (2*d+2), (n * Real.exp (-l)) ^ s := by
  refine sum_congr rfl fun s _ => ?_
  rw [mul_pow, ← Real.exp_natCast_mul]
  congr 2
  ring

theorem card_range (d : ℕ) : ((Icc (d+2) (2*d+2)).card : ℝ) = d + 1 := by
  rw [Nat.card_Icc, show 2*d+2+1-(d+2) = d+1 by omega]
  push_cast
  ring

theorem compare (hn : 1 ≤ n) (l : ℝ) :
    (l ≤ Real.log n → V.copySum d n l ≤ (d+1) * (n * Real.exp (-l)) ^ (2*d+2)) ∧
    (Real.log n ≤ l → V.copySum d n l ≤ (d+1) * (n * Real.exp (-l)) ^ (d+2)) ∧
    (n:ℝ) ^ (2*d+3) * Real.exp (-(((2*d+3 : ℕ) - 3/2 : ℝ) * l)) =
      (n * Real.exp (-l)) ^ (2*d+2) * (n * Real.exp (l/2)) ∧
    (n:ℝ) ^ (d+2) * Real.exp (-(((d+2 : ℕ) - 2 : ℝ) * l)) =
      (n * Real.exp (-l)) ^ (d+2) * Real.exp (2*l) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (n:ℝ) * Real.exp (-l) = Real.exp (Real.log n - l) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hn']
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩
  · have h1 : 1 ≤ (n:ℝ) * Real.exp (-l) := by rw [ht]; exact Real.one_le_exp (by linarith)
    have := sum_le_card_nsmul (Icc (d+2) (2*d+2)) _ _ fun s hs =>
      pow_le_pow_right₀ h1 (mem_Icc.mp hs).2
    rwa [nsmul_eq_mul, card_range, ← copySum_eq] at this
  · have h1 : (n:ℝ) * Real.exp (-l) ≤ 1 := by rw [ht]; exact Real.exp_le_one_iff.mpr (by linarith)
    have := sum_le_card_nsmul (Icc (d+2) (2*d+2)) _ _ fun s hs =>
      pow_le_pow_of_le_one (show 0 ≤ (n:ℝ) * Real.exp (-l) by positivity) h1 (mem_Icc.mp hs).1
    rwa [nsmul_eq_mul, card_range, ← copySum_eq] at this
  · rw [mul_pow, ← Real.exp_natCast_mul, pow_succ (n:ℝ) (2*d+2), mul_assoc, mul_assoc,
      mul_left_comm (Real.exp _) (n:ℝ), ← Real.exp_add]
    congr 3
    push_cast
    ring
  · rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

theorem bound_pos {s : ℕ} {g c C ρ : ℝ} (hn : 1 ≤ n) (hc : 0 < c) : 0 < V.bound d n s g c C ρ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold V.bound
  positivity

theorem switched_pos {c C ρ : ℝ} (hn : 1 ≤ n) (hc : 0 < c) : 0 < V.switched d n c C ρ := by
  unfold V.switched
  split <;> exact bound_pos hn hc

variable {ρ : ℕ → ℝ}

theorem small_square (h0 : ∀ n, 0 ≤ ρ n) (hn : 1 ≤ n) (h : n * ρ n ≤ Real.log n) :
    n * ρ n ^ 2 ≤ Real.log n ^ 2 / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn']
  have := pow_le_pow_left₀ (mul_nonneg hn'.le (h0 n)) h 2
  linarith

theorem log_sq_div : Tendsto (fun n : ℕ => Real.log n ^ 2 / n) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  exact h.comp tendsto_natCast_atTop_atTop

/-- Both quotients are eventually at least `n exp(-2|C|)`. -/
theorem quotient (h0 : ∀ n, 0 ≤ ρ n) (hρ : Tendsto ρ atTop (𝓝 0)) (C : ℝ) :
    Tendsto (fun n : ℕ => if n * ρ n ≤ Real.log n
      then n * Real.exp (n * ρ n / 2 - C * (1 + n * ρ n ^ 2))
      else Real.exp (2 * (n * ρ n) - C * (1 + n * ρ n ^ 2))) atTop atTop := by
  have hlow : Tendsto (fun n : ℕ => (n:ℝ) * Real.exp (-(2*|C|))) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (Real.exp_pos _)
  refine tendsto_atTop_mono' _ ?_ hlow
  have hr : ∀ᶠ n in atTop, |C| * ρ n ≤ 1 := by
    have := hρ.const_mul |C|
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds one_pos)
  filter_upwards [log_sq_div.eventually (ge_mem_nhds one_pos), hr, eventually_ge_atTop 1] with n h1 h2 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ (n:ℝ) * ρ n := mul_nonneg hn'.le (h0 n)
  have hq : 0 ≤ (n:ℝ) * ρ n ^ 2 := by positivity
  have hC : C * (1 + n * ρ n ^ 2) ≤ |C| * (1 + n * ρ n ^ 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  split
  · rename_i h
    have h3 := (small_square h0 hn h).trans h1
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hn'.le
    have : |C| * (1 + n * ρ n ^ 2) ≤ |C| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    linarith
  · rename_i h
    have h := not_le.mp h
    calc (n:ℝ) * Real.exp (-(2*|C|)) = Real.exp (Real.log n + -(2*|C|)) := by
          rw [Real.exp_add, Real.exp_log hn']
      _ ≤ _ := Real.exp_le_exp.mpr ?_
    have h4 : |C| * (n * ρ n ^ 2) ≤ n * ρ n := by
      calc _ = (|C| * ρ n) * (n * ρ n) := by ring
        _ ≤ 1 * (n * ρ n) := mul_le_mul_of_nonneg_right h2 hl
        _ = _ := one_mul _
    have := abs_nonneg C
    linarith

theorem bound_rate (hρ : Tendsto ρ atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) (C g : ℝ) (s : ℕ) :
    Tendsto (fun n : ℕ => V.bound d n s g c C (ρ n) ^ (1/(n:ℝ))) atTop (𝓝 ((1/2)^(d+1))) := by
  have hi : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => c ^ (1/(n:ℝ))) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := c)).rpow hi (Or.inl hc.ne')
    rwa [Real.rpow_zero] at this
  have h2 : Tendsto (fun n : ℕ => ((n:ℝ) ^ (1/(n:ℝ))) ^ s) atTop (𝓝 1) := by
    have := (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).pow s
    rwa [one_pow] at this
  have h3 : Tendsto (fun n : ℕ => Real.exp (-((s-g) * ρ n) - C * (1/(n:ℝ) + ρ n ^ 2))) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => -((s-g) * ρ n) - C * (1/(n:ℝ) + ρ n ^ 2)) atTop (𝓝 0) := by
      have := ((hρ.const_mul (s-g)).neg).sub ((hi.add (hρ.pow 2)).const_mul C)
      simpa using this
    have := (Real.continuous_exp.tendsto 0).comp this
    rwa [Real.exp_zero] at this
  have h := ((h1.mul_const (((1/2:ℝ))^(d+1))).mul h2).mul h3
  rw [one_mul, mul_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold V.bound
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hc.le (by positivity), one_div (n:ℝ),
    Real.pow_rpow_inv_natCast (by positivity) (by omega), ← Real.exp_mul]
  congr 1
  · congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_mul hn'.le, mul_comm]
  · congr 1
    field_simp

theorem switched_rate (hρ : Tendsto ρ atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun n : ℕ => V.switched d n c C (ρ n) ^ (1/(n:ℝ))) atTop (𝓝 ((1/2)^(d+1))) := by
  have h := (bound_rate (d := d) hρ hc C (3/2) (2*d+3)).if' (p := fun n : ℕ => n * ρ n ≤ Real.log n)
    (bound_rate (d := d) hρ hc C 2 (d+2))
  refine h.congr fun n => ?_
  unfold V.switched
  split <;> rfl

theorem diverge (h0 : ∀ n, 0 ≤ ρ n) (hρ : Tendsto ρ atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    (∀ n : ℕ, 1 ≤ n → n * ρ n ≤ Real.log n → n * ρ n ^ 2 ≤ Real.log n ^ 2 / n) ∧
    Tendsto (fun n : ℕ => if n * ρ n ≤ Real.log n
      then n * Real.exp (n * ρ n / 2 - C * (1 + n * ρ n ^ 2))
      else Real.exp (2 * (n * ρ n) - C * (1 + n * ρ n ^ 2))) atTop atTop ∧
    Tendsto (fun n : ℕ => V.switched d n c C (ρ n) ^ (1/(n:ℝ))) atTop (𝓝 ((1/2)^(d+1))) ∧
    ∀ b', 0 < b' → b' < (1/2)^(d+1) →
      Tendsto (fun n : ℕ => b' ^ n / V.switched d n c C (ρ n)) atTop (𝓝 0) := by
  refine ⟨fun n => small_square h0, quotient h0 hρ C, switched_rate hρ hc C, fun b' hb hb' => ?_⟩
  obtain ⟨q, h1, h2⟩ := exists_between hb'
  have hq : 0 < q := hb.trans h1
  have hz : Tendsto (fun n : ℕ => (b'/q)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hq).mpr h1)
  refine squeeze_zero' ?_ ?_ hz
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (by positivity) (switched_pos hn hc).le
  · filter_upwards [(switched_rate (d := d) hρ hc C).eventually (lt_mem_nhds h2), eventually_ge_atTop 1]
      with n h hn
    have hs := switched_pos (d := d) (C := C) (ρ := ρ n) hn hc
    have := pow_le_pow_left₀ hq.le h.le n
    rw [one_div, Real.rpow_inv_natCast_pow hs.le (by omega)] at this
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) this

theorem closing (hd : 1 ≤ d) (hj : 2 ≤ d+j) {ρ δ : ℕ → ℝ} (R : V.Regime ρ δ) :
    ∃ c C : ℝ, 0 < c ∧ (∀ᶠ n : ℕ in atTop, ∀ point,
        0 < V.switched d n c C (ρ n) ∧
        V.switched d n c C (ρ n) ≤ V.missed point d j n (ρ n) (δ n)) ∧
      Tendsto (fun n => V.overlap d j n (ρ n) (δ n) / V.switched d n c C (ρ n)) atTop (𝓝 0) := by
  obtain ⟨T, hT⟩ := R.bias
  have h0 : ∀ n, 0 ≤ ρ n := fun n => (R.prob n).1
  obtain ⟨C₁, b', w₁, hC₁, hb, hb', hw₁, h₁⟩ := upper hd hj T
  obtain ⟨c, C₂, w₂, hc, hC₂, hw₂, h₂⟩ := lower hd hj T
  obtain ⟨-, hdiv, -, hsmall⟩ := diverge (d := d) h0 R.zero hc C₂
  have hdiv := quotient h0 R.zero (C₁ + C₂)
  refine ⟨c, C₂, hc, ?_, ?_⟩
  · filter_upwards [h₂, R.zero.eventually (ge_mem_nhds hw₂), eventually_ge_atTop 1] with n g hw hn point
    refine ⟨switched_pos hn hc, ?_⟩
    obtain ⟨a, b⟩ := g (ρ n) (δ n) (h0 n) hw (hT n) point
    unfold V.switched
    split
    · exact a
    · exact b
  · have hlim : Tendsto (fun n : ℕ => C₁ * (d+1) / c * (if n * ρ n ≤ Real.log n
        then n * Real.exp (n * ρ n / 2 - (C₁ + C₂) * (1 + n * ρ n ^ 2))
        else Real.exp (2 * (n * ρ n) - (C₁ + C₂) * (1 + n * ρ n ^ 2)))⁻¹ +
        C₁ * (b' ^ n / V.switched d n c C₂ (ρ n))) atTop (𝓝 0) := by
      have := (hdiv.inv_tendsto_atTop.const_mul (C₁ * (d+1) / c)).add ((hsmall b' hb hb').const_mul C₁)
      simpa using this
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨p0, p1, p2⟩ := R.prob n
      have he := Supp.S.excess (d := d) (j := j) hn p0 p1 p2 false
      exact div_nonneg (he.1.trans he.2) (switched_pos hn hc).le
    · filter_upwards [h₁, R.zero.eventually (ge_mem_nhds hw₁), eventually_ge_atTop 1] with n g hw hn
      have hs := switched_pos (d := d) (C := C₂) (ρ := ρ n) hn hc
      have hu := g (ρ n) (δ n) (h0 n) hw (hT n)
      refine (div_le_div_of_nonneg_right hu hs.le).trans ?_
      rw [add_div, mul_div_assoc C₁ (b'^n)]
      refine add_le_add ?_ le_rfl
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      obtain ⟨c1, c2, c3, c4⟩ := compare (d := d) hn (n * ρ n)
      set E₁ := Real.exp (C₁ * (1 + n * ρ n ^ 2))
      set E₂ := Real.exp (C₂ * (1 + n * ρ n ^ 2))
      set B := ((1/2:ℝ)^(d+1))^n
      have hB : 0 < B := by positivity
      have hE₁ : 0 < E₁ := Real.exp_pos _
      have hE₂ : 0 < E₂ := Real.exp_pos _
      have key : ∀ {t q S : ℝ}, 0 < t → 0 < q → S ≤ (d+1) * t →
          C₁ * B * E₁ * S / (c * B * (t * q) * E₂⁻¹) ≤ C₁ * (d+1) / c * (q * (E₁⁻¹ * E₂⁻¹))⁻¹ := by
        intro t q S ht hq hS
        rw [div_le_iff₀ (by positivity)]
        refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans (le_of_eq ?_)
        field_simp
      have hexp : ∀ x : ℝ, Real.exp (x - (C₁ + C₂) * (1 + n * ρ n ^ 2)) = Real.exp x * (E₁⁻¹ * E₂⁻¹) := by
        intro x
        rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hbd : ∀ (s : ℕ) (g : ℝ), V.bound d n s g c C₂ (ρ n) =
          c * B * ((n:ℝ)^s * Real.exp (-((s - g) * (n * ρ n)))) * E₂⁻¹ := by
        intro s g
        unfold V.bound
        rw [sub_eq_add_neg (-((s - g) * (n * ρ n))), Real.exp_add, Real.exp_neg (C₂ * _)]
        ring
      have ht : 0 < (n:ℝ) * Real.exp (-(n * ρ n)) := by positivity
      by_cases h : n * ρ n ≤ Real.log n
      · unfold V.switched
        rw [ite_eq_left h, ite_eq_left h, hbd, c3, hexp, ← mul_assoc (n:ℝ)]
        exact key (pow_pos ht _) (by positivity) (c1 h)
      · unfold V.switched
        rw [ite_eq_right h, ite_eq_right h, hbd, c4, hexp]
        exact key (pow_pos ht _) (by positivity) (c2 (not_le.mp h).le)

end FiniteMath.Boundary.Expansion.SuppMore.B
end
