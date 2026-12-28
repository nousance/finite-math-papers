module

public import Review.MarginSystemProof.Words

@[expose] public section

/-! # The scales as powers of one number u -/

noncomputable section
namespace MarginSystem
open MarginSystem.Answer

lemma precision_pow {u : ℝ} (hu : 2 ≤ u) {k m : ℕ} (hk : 1 ≤ k) (hm : (m : ℝ) = k * u ^ 32) :
    1 ≤ precision k m ∧ (precision k m : ℝ) ≤ 3 * u ∧ (4 : ℝ) ^ precision k m ≤ u ^ 4 := by
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have u0 : 0 < u := by linarith
  have e : (m : ℝ) / k = u ^ 32 := by rw [hm]; field_simp
  have e2 : Real.logb 2 ((m : ℝ) / k) / 16 = Real.logb 2 (u ^ 2) := by
    rw [e, Real.logb_pow, Real.logb_pow]; push_cast; ring
  have low : 1 ≤ Real.logb 2 (u ^ 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]; nlinarith
  have P : (precision k m : ℝ) ≤ Real.logb 2 (u ^ 2) := by
    unfold precision; rw [e2]; exact Nat.floor_le (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · unfold precision; rw [e2]; exact Nat.le_floor (by simpa using low)
  · refine P.trans ?_
    rw [Real.logb_pow, Real.logb]
    have l2 : 2 / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have := Real.log_le_sub_one_of_pos u0
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    push_cast; nlinarith
  · have h := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity : 0 < u ^ 2)).1 P
    rw [Real.rpow_natCast] at h
    calc (4 : ℝ) ^ precision k m = (2 ^ precision k m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (u ^ 2) ^ 2 := by gcongr
      _ = _ := by ring

lemma weight_pow {u : ℝ} (hu : 2 ≤ u) {k m : ℕ} (hk : 1 ≤ k) (hm : (m : ℝ) = k * u ^ 32) :
    k * u ^ 8 / 2 ≤ (weight k m : ℝ) ∧ (weight k m : ℝ) ≤ k * u ^ 8 := by
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have u0 : 0 < u := by linarith
  have e : (k : ℝ) * ((m : ℝ) / k) ^ (1 / 4 : ℝ) = k * u ^ 8 := by
    have : (m : ℝ) / k = u ^ 32 := by rw [hm]; field_simp
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul u0.le, ← Real.rpow_natCast]; norm_num
  have big : 2 ≤ k * u ^ 8 := by
    calc (2 : ℝ) ≤ 1 * 2 ^ 8 := by norm_num
      _ ≤ _ := by gcongr
  unfold weight
  rw [e]
  refine ⟨?_, Nat.floor_le (by positivity)⟩
  have := Nat.lt_floor_add_one ((k : ℝ) * u ^ 8)
  linarith

lemma rho_pow {u : ℝ} (hu : 2 ≤ u) {k m : ℕ} (hk : 1 ≤ k) (hm : (m : ℝ) = k * u ^ 32) :
    1 ≤ rho k m ∧ Real.log m ≤ rho k m ∧ (k : ℝ) ≤ rho k m ∧ rho k m ≤ 34 * k * u ∧
      ((k : ℝ) ≤ Real.log m → (k : ℝ) ≤ 64 * u) ∧ (32 * Real.log u ≤ Real.log m) := by
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have u0 : 0 < u := by linarith
  have e : Real.log m = Real.log k + 32 * Real.log u := by
    rw [hm, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
  have lu := Real.log_le_sub_one_of_pos u0
  have lk := Real.log_nonneg kr
  have lu0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have lk' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by linarith)
  have half : Real.log k ≤ k / 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k / 2 by linarith)
    rw [Real.log_div (by positivity) (by norm_num)] at this
    have := Real.log_two_lt_d9
    linarith
  unfold rho
  refine ⟨by linarith, by linarith, by linarith, ?_, fun h => by linarith, by linarith⟩
  nlinarith

lemma root {U : ℝ} (hU : 1 ≤ U) {k m : ℕ} (hk : 1 ≤ k) (h : (k : ℝ) ≤ (U ^ 32)⁻¹ * m) :
    ∃ u, U ≤ u ∧ (m : ℝ) = k * u ^ 32 := by
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : U ^ 32 ≤ (m : ℝ) / k := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
    rw [le_div_iff₀ (by linarith)]; linarith
  have p0 : 0 ≤ (m : ℝ) / k := by positivity
  refine ⟨((m : ℝ) / k) ^ (1 / 32 : ℝ), ?_, ?_⟩
  · have := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 32 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), show ((32 : ℕ) : ℝ) * (1 / 32) = 1 by norm_num,
      Real.rpow_one] at this
  · rw [← Real.rpow_natCast, ← Real.rpow_mul p0, show (1 / 32 : ℝ) * ((32 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
    field_simp

end MarginSystem
