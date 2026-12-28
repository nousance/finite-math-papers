module

public import Review.BlocksFitProof.Select

set_option linter.unusedSectionVars false
@[expose] public section

/-! # One estimator for all numbers of types -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Fit

theorem rpow_le_self' {x a : ℝ} (hx : 1 ≤ x) (ha : a ≤ 1) : x ^ a ≤ x := by
  simpa using Real.rpow_le_rpow_of_exponent_le hx ha

/-- The numbers s (mean error) and t (tolerance). -/
theorem scales {n N : ℕ} (hN : 1 ≤ N) : ∃ s t : ℝ, 0 < s ∧ s ≤ t ∧
    s = (N:ℝ)^(-(1/2:ℝ)) ∧ t = (N:ℝ)^(-((n:ℝ)/(2*(n+1)))) ∧ √N * s = 1 ∧
      1 ≤ ((n+1).factorial : ℝ) * Real.exp (√N * t) * s := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have n0 : (0:ℝ) < n+1 := by positivity
  have r1 : √N * (N:ℝ)^(-(1/2:ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add N0]; norm_num
  refine ⟨_, _, Real.rpow_pos_of_pos N0 _, Real.rpow_le_rpow_of_exponent_le N1 ?_, rfl, rfl, r1, ?_⟩
  · rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · set x := √N * (N:ℝ)^(-((n:ℝ)/(2*(n+1)))) with hx
    have xe : x = (N:ℝ)^(1/(2*((n:ℝ)+1))) := by
      rw [hx, Real.sqrt_eq_rpow, ← Real.rpow_add N0]
      congr 1; field_simp; ring
    have xp : x^(n+1) = √N := by
      rw [xe, ← Real.rpow_natCast, ← Real.rpow_mul N0.le, Real.sqrt_eq_rpow]
      congr 1; push_cast; field_simp
    have x0 : 0 ≤ x := by rw [xe]; positivity
    have k := Real.pow_div_factorial_le_exp x x0 (n+1)
    rw [xp, div_le_iff₀ (by positivity)] at k
    calc (1:ℝ) = √N * (N:ℝ)^(-(1/2:ℝ)) := r1.symm
      _ ≤ (Real.exp x * ((n+1).factorial : ℝ)) * (N:ℝ)^(-(1/2:ℝ)) :=
          mul_le_mul_of_nonneg_right k (by positivity)
      _ = _ := by ring

theorem unknown (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) (n : ℕ) (_ : 1 ≤ n) : ∃ C : ℝ,
    ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ N, 1 ≤ N →
      ∃ T : Data (Fin m) b n N → Measure (Fin m → ℝ), estimator R T ∧
        ∀ h, 1 ≤ h → h ≤ min ((n+1)/2) (bound m b / 2 - 1) → ∀ μ, isLaw μ → atMost h μ →
          error T μ ≤ ENNReal.ofReal (C * (N:ℝ)^(-(1/((4*h-2 : ℕ):ℝ)))) := by
  have h2 (h : ℕ) : ∃ C : ℝ, 1 ≤ h → 2*h < bound m b → ∀ R : Kind (Fin m), R = lost ∨ R = pooled →
      ∀ n, 2*h-1 ≤ n → ∀ μ ν : Measure (Fin m → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
        Rates.wasserstein μ ν ≤ ENNReal.ofReal (C * worst R b n μ ν ^ (1/((2*h-1 : ℕ):ℝ))) := by
    by_cases c : 1 ≤ h ∧ 2*h < bound m b
    · obtain ⟨C, hC⟩ := Rates.rates_two m b hb hm h c.1 c.2
      exact ⟨C, fun _ _ => hC⟩
    · exact ⟨0, fun a a' => absurd ⟨a, a'⟩ c⟩
  have h3 (h : ℕ) : ∃ C : ℝ, 1 ≤ h → 2*h < bound m b → ∀ R : Kind (Fin m), R = lost ∨ R = pooled →
      ∀ n, 2*h ≤ n → ∀ μ ν : Measure (Fin m → ℝ), isLaw μ → isLaw ν → atMost h μ →
        Rates.wasserstein μ ν ≤ ENNReal.ofReal (C * worst R b n μ ν ^ (1/((2*h : ℕ):ℝ))) := by
    by_cases c : 1 ≤ h ∧ 2*h < bound m b
    · obtain ⟨C, hC⟩ := Rates.rates_any m b hb hm h c.1 c.2
      exact ⟨C, fun _ _ => hC⟩
    · exact ⟨0, fun a a' => absurd ⟨a, a'⟩ c⟩
  choose C2 hC2 using h2
  choose C3 hC3 using h3
  let A : ℝ := ∑ k ∈ range (n+2), (2*|C2 k| + 3*|C3 k|) + (n+1).factorial
  have A2 (k) (hk : k < n+2) : 2*|C2 k| + 3*|C3 k| ≤ A := by
    have := Finset.single_le_sum (f := fun k => 2*|C2 k| + 3*|C3 k|)
      (fun k _ => by positivity) (Finset.mem_range.mpr hk)
    have f0 : (0:ℝ) ≤ (n+1).factorial := by positivity
    simp only [A]; linarith
  have A1 : ((n+1).factorial : ℝ) ≤ A := by
    have : 0 ≤ ∑ k ∈ range (n+2), (2*|C2 k| + 3*|C3 k|) := Finset.sum_nonneg fun k _ => by positivity
    simp only [A]; linarith
  have A0 : 0 ≤ A := le_trans (by positivity) A1
  refine ⟨A * (1 + terms (Fin m) b n), fun R hR N hN => ?_⟩
  obtain ⟨s, t, s0, st, es, et, ss, big⟩ := scales (n := n) hN
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have t0 : 0 < t := s0.trans_le st
  have ne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨B0, hB0⟩ : ∃ B : Finset (Fin m), B.card = b := by
    obtain ⟨B, _, h⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := b)
      (by simpa using hm.le)
    exact ⟨B, h⟩
  have F0 (d : Data (Fin m) b n N) (ν : Measure (Fin m → ℝ)) (r : ℝ) (h : fits R d ν r) : 0 ≤ r := by
    have := h ⟨B0, hB0⟩ ∅ fun x y _ => by simp
    rwa [empty_event, abs_zero] at this
  have Fm (d : Data (Fin m) b n N) (ν : Measure (Fin m → ℝ)) (r r' : ℝ) (l : r ≤ r')
      (h : fits R d ν r) : fits R d ν r' := fun B E hE => (h B E hE).trans l
  refine ⟨fun d => select (fits R d) s t, ⟨fun d => (select_best (F0 d) (Fm d) s0 t).1,
    fun d e h => congrArg (fun F => select F s t) (fits_congr h)⟩, fun h h1 hH μ lμ aμ => ?_⟩
  have hn2 : 2*h-1 ≤ n := by have := (le_min_iff.mp hH).1; omega
  have hF : 2*h < bound m b := by have := (le_min_iff.mp hH).2; omega
  set τ := (N:ℝ)^(-(1/((4*h-2 : ℕ):ℝ))) with hτ
  have c4 : ((4*h-2 : ℕ):ℝ) = 4*h-2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : ((2*h-1 : ℕ):ℝ) = 2*h-1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hR1 : (1:ℝ) ≤ h := by exact_mod_cast h1
  have τ0 : 0 < τ := Real.rpow_pos_of_pos N0 _
  have sτ : s ≤ τ := by
    rw [es, hτ]
    refine Real.rpow_le_rpow_of_exponent_le N1 (neg_le_neg ?_)
    rw [c4]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have goal := error_le lμ hN (b := b) (n := n) (T := fun d => select (fits R d) s t) (A := A*τ)
    (by positivity) fun d => ?_
  · refine goal.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  have G0 : 0 ≤ noise μ d := noise_nonneg d
  by_cases c : ∀ B, ∀ E : Finset (Fin n → Fin m), |off μ E (d B)| ≤ t
  · have f1 : fits R d μ t := fun B E _ => c B E
    have f2 : fits R d μ (s * noise μ d) := fun B E _ => by
      have := (both_ge (μ := μ) E (d B)).1.trans (both_le_noise d B E)
      calc |off μ E (d B)| = s * (√N * |off μ E (d B)|) := by
            rw [← mul_assoc, mul_comm s, ss, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left this s0.le
    obtain ⟨k, k1, kh, lT, aT, fT, eT⟩ := select_spec (F0 d) (Fm d) s0 h1 lμ aμ f1
    rcases kh.eq_or_lt with rfl | lt
    · have w := worst_of_fits (eT rfl _ f2) f2 (by positivity)
      refine (hC2 k h1 hF R hR n hn2 _ _ lT lμ aT aμ).trans (ENNReal.ofReal_le_ofReal ?_)
      have a0 : (0:ℝ) ≤ 1/((2*k-1 : ℕ):ℝ) := by positivity
      have a1 : 1/((2*k-1 : ℕ):ℝ) ≤ 1 := by
        rw [c2, div_le_one (by linarith)]; linarith
      have step : worst R b n (select (fits R d) s t) μ ^ (1/((2*k-1 : ℕ):ℝ)) ≤
          2*(1 + noise μ d) * τ := by
        have le : worst R b n (select (fits R d) s t) μ ≤ 2*(1 + noise μ d) * s := by linarith
        refine (Real.rpow_le_rpow (worst_nonneg _ _ _) le a0).trans ?_
        rw [Real.mul_rpow (by positivity) s0.le]
        have : s ^ (1/((2*k-1 : ℕ):ℝ)) = τ := by
          rw [es, hτ, ← Real.rpow_mul N0.le, c2, c4]
          congr 1
          have : (2*(k:ℝ)-1) ≠ 0 := by linarith
          rw [show 4*(k:ℝ)-2 = 2*(2*(k:ℝ)-1) by ring]
          field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_right (rpow_le_self' (by linarith) a1) τ0.le
      have x0 := Real.rpow_nonneg (worst_nonneg (μ := select (fits R d) s t) (ν := μ) R b n)
        (1/((2*k-1 : ℕ):ℝ))
      calc _ ≤ |C2 k| * (2*(1 + noise μ d) * τ) :=
            (mul_le_mul_of_nonneg_right (le_abs_self _) x0).trans
              (mul_le_mul_of_nonneg_left step (abs_nonneg _))
        _ = (2*|C2 k|) * τ * (1 + noise μ d) := by ring
        _ ≤ _ := by
            have := A2 k (by omega)
            have : 2*|C2 k| ≤ A := by linarith [abs_nonneg (C3 k)]
            gcongr
    · have w := worst_of_fits fT f1 (by positivity)
      refine (hC3 k k1 (by omega) R hR n (by omega) _ _ lT lμ aT).trans (ENNReal.ofReal_le_ofReal ?_)
      have kR : (1:ℝ) ≤ k := by exact_mod_cast k1
      have a0 : (0:ℝ) ≤ 1/((2*k : ℕ):ℝ) := by positivity
      have a1 : 1/((2*k : ℕ):ℝ) ≤ 1 := by
        push_cast; rw [div_le_one (by linarith)]; linarith
      have step : worst R b n (select (fits R d) s t) μ ^ (1/((2*k : ℕ):ℝ)) ≤ 3 * τ := by
        have le : worst R b n (select (fits R d) s t) μ ≤ 3 * t := by linarith
        refine (Real.rpow_le_rpow (worst_nonneg _ _ _) le a0).trans ?_
        rw [Real.mul_rpow (by norm_num) t0.le]
        refine mul_le_mul (rpow_le_self' (by norm_num) a1) ?_ (by positivity) (by norm_num)
        rw [et, hτ, ← Real.rpow_mul N0.le]
        refine Real.rpow_le_rpow_of_exponent_le N1 ?_
        rw [neg_mul, neg_le_neg_iff, c4]
        push_cast
        rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by linarith) (by positivity)]
        have q1 : (k:ℝ) + 1 ≤ h := by exact_mod_cast lt
        have q2 : 2*(h:ℝ) - 1 ≤ n := by rw [← c2]; exact_mod_cast hn2
        have n0 : (0:ℝ) ≤ n := by positivity
        nlinarith [mul_le_mul_of_nonneg_left q1 (by linarith : (0:ℝ) ≤ n+1)]
      have x0 := Real.rpow_nonneg (worst_nonneg (μ := select (fits R d) s t) (ν := μ) R b n)
        (1/((2*k : ℕ):ℝ))
      calc _ ≤ |C3 k| * (3 * τ) :=
            (mul_le_mul_of_nonneg_right (le_abs_self _) x0).trans
              (mul_le_mul_of_nonneg_left step (abs_nonneg _))
        _ = (3*|C3 k|) * τ * 1 := by ring
        _ ≤ _ := by
            have := A2 k (by omega)
            have : 3*|C3 k| ≤ A := by linarith [abs_nonneg (C2 k)]
            have : 1 ≤ 1 + noise μ d := by linarith
            gcongr
  · push Not at c
    obtain ⟨B, E, lt⟩ := c
    refine (wasserstein_le_one (select_best (F0 d) (Fm d) s0 t).1 lμ).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (big.trans ?_)
    have e1 : Real.exp (√N * t) ≤ 1 + noise μ d := by
      have := (both_ge (μ := μ) E (d B)).2.trans (both_le_noise d B E)
      have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left lt.le (Real.sqrt_nonneg N))
      linarith
    calc ((n+1).factorial : ℝ) * Real.exp (√N * t) * s
        ≤ A * (1 + noise μ d) * τ := by gcongr
      _ = _ := by ring

end Fit
end ChangingBlocks
