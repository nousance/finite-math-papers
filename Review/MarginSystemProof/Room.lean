module

public import Review.MarginSystemProof.Scales

@[expose] public section

/-! # The small factors of Lemma 5.1 -/

noncomputable section
namespace MarginSystem
open Finset MarginCost MarginSystem.Answer
open MarginGood hiding rho

lemma log_root {n : ℕ} (hn : 1 ≤ n) : ∃ N : ℝ, 1 ≤ N ∧ (n : ℝ) = N ^ 32 ∧ Real.log n ≤ 32 * N := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨(n : ℝ) ^ (1 / 32 : ℝ), Real.one_le_rpow n1 (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), show (1 / 32 : ℝ) * ((32 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
  · have := Real.log_le_rpow_div (x := n) (by linarith) (show (0 : ℝ) < 1 / 32 by norm_num)
    linarith

theorem system_scales {ξ ε : ℝ} (hξ : 0 < ξ) (hε : 0 < ε) (M₀ : ℕ) :
    ∃ θ > (0 : ℝ), ∀ m n k k₁ s : ℕ, m ≤ n → 1 ≤ k → (k : ℝ) ≤ θ * m → k₁ ≤ k →
      ((k : ℝ) ≤ Real.log m → s ≤ k₁ * weight k m) → (Real.log m < k → s = k₁) →
        0 < n ∧ M₀ + s ≤ m ∧ (n : ℝ) * (s / (m - s : ℝ)) ≤ ε / 4 * (n * k) ∧
        (n : ℝ) ^ s ≤ Real.exp (ε / 4 * (n * k)) ∧
        (Real.log m < k → ((k₁ : ℝ) + 1) ^ n ≤ Real.exp (ε / 4 * (n * k))) ∧
        (s : ℝ) + 2 * k ≤ 2 * ξ * m := by
  obtain ⟨k₀, hk₀⟩ := log_small (show 0 < ε / 4 by positivity)
  obtain ⟨V, V2, h1, h2, h3, h4⟩ : ∃ V : ℝ, 128 ≤ V ∧ 2 * (M₀ : ℝ) ≤ V ∧ 8192 / ε ≤ V ∧ 64 / ξ ≤ V ∧
      Real.exp k₀ ≤ V :=
    ⟨max (max 128 (2 * (M₀ : ℝ))) (max (8192 / ε) (max (64 / ξ) (Real.exp k₀))),
      by simp, by simp, by simp, by simp, by simp⟩
  refine ⟨(V ^ 32)⁻¹, by positivity, fun m n k k₁ s mn hk hm kk hs1 hs2 => ?_⟩
  obtain ⟨u, Vu, hu⟩ := root (by linarith) hk hm
  have u2 : 128 ≤ u := V2.trans Vu
  have u1 : 1 ≤ u := by linarith
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have kk' : (k₁ : ℝ) ≤ k := by exact_mod_cast kk
  obtain ⟨-, W1⟩ := weight_pow (by linarith) hk hu
  obtain ⟨-, -, -, -, c1, c2⟩ := rho_pow (by linarith) hk hu
  rw [div_le_iff₀ (by positivity)] at h2 h3
  have mono : ∀ j, j ≠ 0 → V ≤ u ^ j := fun j hj => Vu.trans (le_self_pow₀ u1 hj)
  have m0 : (0 : ℝ) < m := by rw [hu]; positivity
  have n0 : 0 < n := by have : 0 < m := by exact_mod_cast m0
                        omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have mnr : (m : ℝ) ≤ n := by exact_mod_cast mn
  have S : (s : ℝ) ≤ 64 * k * u ^ 9 := by
    by_cases h : (k : ℝ) ≤ Real.log m
    · calc (s : ℝ) ≤ k₁ * weight k m := by exact_mod_cast hs1 h
        _ ≤ (64 * u) * (k * u ^ 8) := by gcongr; exact kk'.trans (c1 h)
        _ = _ := by ring
    · rw [hs2 (not_le.1 h)]
      calc (k₁ : ℝ) ≤ 1 * k * 1 := by linarith
        _ ≤ _ := by gcongr <;> [norm_num; exact one_le_pow₀ u1]
  have half : (s : ℝ) ≤ m / 2 := by
    rw [hu]
    have : 128 ≤ u ^ 23 := u2.trans (le_self_pow₀ u1 (by norm_num))
    have p : 0 ≤ (k : ℝ) * u ^ 9 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this p]
  have mu : u ≤ m := by
    rw [hu]
    calc u ≤ 1 * u ^ 32 := by rw [one_mul]; exact le_self_pow₀ u1 (by norm_num)
      _ ≤ _ := by gcongr
  refine ⟨n0, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((M₀ + s : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  · have d0 : (0 : ℝ) < m - s := by linarith
    have : (s : ℝ) / (m - s) ≤ ε / 4 * 1 := by
      rw [div_le_iff₀ d0]
      have e1 : 8192 ≤ u ^ 23 * ε := h2.trans (by gcongr; exact mono 23 (by norm_num))
      have p : 0 ≤ (k : ℝ) * u ^ 9 := by positivity
      have : 512 * (k * u ^ 9) ≤ ε * m := by
        rw [hu]; nlinarith [mul_le_mul_of_nonneg_right e1 p]
      nlinarith
    calc _ ≤ (n : ℝ) * (ε / 4 * k) := by
          gcongr; exact this.trans (by gcongr)
      _ = _ := by ring
  · obtain ⟨N, N1, hN, lN⟩ := log_root n0
    have uN : u ≤ N := by
      apply le_of_pow_le_pow_left₀ (n := 32) (by norm_num) (by linarith)
      rw [← hN]
      refine le_trans ?_ mnr
      rw [hu]; exact le_mul_of_one_le_left (by positivity) kr
    rw [← Real.exp_log nr, ← Real.exp_natCast_mul, Real.exp_log nr]
    apply Real.exp_le_exp.2
    have e1 : 8192 ≤ N ^ 22 * ε := h2.trans (by
      gcongr; exact (Vu.trans uN).trans (le_self_pow₀ N1 (by norm_num)))
    have p : 0 ≤ (k : ℝ) * N ^ 10 := by positivity
    calc (s : ℝ) * Real.log n ≤ (64 * k * N ^ 9) * (32 * N) := by
          apply mul_le_mul (S.trans (by gcongr)) lN (Real.log_natCast_nonneg _) (by positivity)
      _ = 8192 * (k * N ^ 10) / 4 := by ring
      _ ≤ (N ^ 22 * ε) * (k * N ^ 10) / 4 := by gcongr
      _ = _ := by rw [hN]; ring
  · intro h
    have k0 : k₀ ≤ k := by
      have : Real.log (Real.exp k₀) ≤ Real.log u := Real.log_le_log (Real.exp_pos _) (h4.trans Vu)
      rw [Real.log_exp] at this
      have l0 : 0 ≤ Real.log u := Real.log_nonneg u1
      have : (k₀ : ℝ) ≤ k := by linarith
      exact_mod_cast this
    have a := hk₀ k k0
    have b : (k₁ : ℝ) + 1 ≤ Real.exp (ε / 4 * k) := by
      calc (k₁ : ℝ) + 1 ≤ 2 * k := by linarith
        _ ≤ Real.exp 1 * k := by gcongr; have := Real.add_one_le_exp (1 : ℝ); linarith
        _ = Real.exp (1 + Real.log k) := by rw [Real.exp_add, Real.exp_log (by linarith)]
        _ ≤ _ := Real.exp_le_exp.2 a
    calc _ ≤ Real.exp (ε / 4 * k) ^ n := by gcongr
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  · have e1 : 64 ≤ u ^ 23 * ξ := h3.trans (by gcongr; exact mono 23 (by norm_num))
    have e2 : 64 ≤ u ^ 32 * ξ := h3.trans (by gcongr; exact mono 32 (by norm_num))
    have p : 0 ≤ (k : ℝ) * u ^ 9 := by positivity
    have := mul_le_mul_of_nonneg_right e1 p
    have := mul_le_mul_of_nonneg_right e2 (show (0 : ℝ) ≤ k by linarith)
    rw [hu]; nlinarith

end MarginSystem
