module

public import Review.MarginGoodProof.Most
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone

@[expose] public section

/-! # The scales in the two ranges of k -/

noncomputable section
namespace MarginGood
open Finset Filter
open scoped Topology

lemma log_sq_small {κ : ℝ} (hκ : 0 < κ) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → Real.log m ^ 2 ≤ κ * m := by
  have h1 : Tendsto (fun m : ℕ => Real.log m ^ 2 / m) atTop (𝓝 0) :=
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  obtain ⟨m₀, h⟩ := eventually_atTop.1 ((h1.eventually_lt_const hκ).and (eventually_ge_atTop 1))
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨a, c⟩ := h m hm
  have m0 : (0 : ℝ) < m := by exact_mod_cast c
  rw [div_lt_iff₀ m0] at a
  exact a.le

/-- The first range: k is bounded and W = α m / log m. -/
lemma scale_first {ε ν C₁ : ℝ} (hε : 0 < ε) (hν : 0 < ν) (hC : 0 < C₁) (K₀ : ℕ) :
    ∃ α > (0 : ℝ), ∃ m₀ : ℕ, ∀ m n k k₁ s M W : ℕ, m₀ ≤ m → m ≤ n → 1 ≤ k → k ≤ K₀ → k₁ ≤ k →
      W = ⌊α * m / Real.log m⌋₊ → s ≤ k₁ * W → M + s = m →
      C₁ * rho k m ≤ W ∧ (W : ℝ) ≤ m / 2 ∧ (k + 1) * W < m ∧ ((k * W : ℕ) : ℝ) ≤ ν * m ∧
        Real.exp (n * (s / M : ℝ)) * (n : ℝ) ^ s ≤ Real.exp (ε * n * k) := by
  obtain ⟨α, hα⟩ : ∃ x, x = min (ε / 3) (min (ν / (K₀ + 1)) (1 / (2 * (K₀ + 1)))) := ⟨_, rfl⟩
  have K0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have α0 : 0 < α := by rw [hα]; positivity
  have α1 : α ≤ ε / 3 := by rw [hα]; exact min_le_left _ _
  have α2 : α * (K₀ + 1) ≤ ν := by
    rw [← le_div_iff₀ (by positivity), hα]; exact (min_le_right _ _).trans (min_le_left _ _)
  have α3 : α * (K₀ + 1) ≤ 1 / 2 := by
    rw [← le_div_iff₀ (by positivity), hα]
    refine ((min_le_right _ _).trans (min_le_right _ _)).trans (le_of_eq (by field_simp))
  obtain ⟨m₁, h1⟩ := log_sq_small (show 0 < α / (C₁ * (K₀ + 1) + 1) by positivity)
  refine ⟨α, α0, max m₁ 3, fun m n k k₁ s M W hm mn k1 kK kk hW hs hM => ?_⟩
  have m3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
  have m0 : (0 : ℝ) < m := by linarith
  have nr : (m : ℝ) ≤ n := by exact_mod_cast mn
  have l1 : 1 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le m0]; linarith [Real.exp_one_lt_d9]
  have kr : (k : ℝ) ≤ K₀ := by exact_mod_cast kK
  have k1r : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have W1 : (W : ℝ) ≤ α * m / Real.log m := by rw [hW]; exact Nat.floor_le (by positivity)
  have W2 : (W : ℝ) * Real.log m ≤ α * m := by rwa [le_div_iff₀ (by linarith)] at W1
  have W3 : (W : ℝ) ≤ α * m := (le_mul_of_one_le_right (Nat.cast_nonneg _) l1).trans W2
  have kW : ((k : ℝ) + 1) * W ≤ m / 2 := by
    calc _ ≤ ((K₀ : ℝ) + 1) * (α * m) := by gcongr
      _ = α * (K₀ + 1) * m := by ring
      _ ≤ 1 / 2 * m := by gcongr
      _ = _ := by ring
  have W0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have W4 : (W : ℝ) ≤ m / 2 := by
    have : 0 ≤ (k : ℝ) * W := by positivity
    linarith
  have hsr : (s : ℝ) ≤ k * W := by
    have : s ≤ k * W := hs.trans (Nat.mul_le_mul_right _ kk)
    exact_mod_cast this
  refine ⟨?_, W4, ?_, ?_, ?_⟩
  · have := h1 m (by omega)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
    have w : (C₁ * (K₀ + 1) + 1) * Real.log m ≤ α * m / Real.log m := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have : α * m / Real.log m < W + 1 := by rw [hW]; exact Nat.lt_floor_add_one _
    have r1 : rho k m ≤ (K₀ + 1) * Real.log m := by
      have : (K₀ : ℝ) * 1 ≤ K₀ * Real.log m := by gcongr
      unfold rho; linarith
    have : C₁ * rho k m ≤ C₁ * ((K₀ + 1) * Real.log m) := by gcongr
    linarith
  · have : (((k + 1) * W : ℕ) : ℝ) < m := by push_cast; linarith
    exact_mod_cast this
  · push_cast
    calc (k : ℝ) * W ≤ (K₀ + 1) * (α * m) := by gcongr; linarith
      _ = α * (K₀ + 1) * m := by ring
      _ ≤ _ := by gcongr
  · have hMr : (M : ℝ) + s = m := by exact_mod_cast hM
    have M1 : (m : ℝ) / 2 ≤ M := by linarith
    have n0 : (0 : ℝ) < n := by linarith
    have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have e1 : (n : ℝ) * (s / M) ≤ 2 * α * n * k := by
      calc (n : ℝ) * (s / M) ≤ n * (k * (α * m) / (m / 2)) := by
            gcongr; exact hsr.trans (by gcongr)
        _ = _ := by field_simp
    have anti : Real.log n / n ≤ Real.log m / m := by
      apply Real.log_div_self_antitoneOn
      · exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans m3
      · exact ((Real.exp_one_lt_d9.le.trans (by norm_num)).trans m3).trans nr
      · exact nr
    have e2 : (s : ℝ) * Real.log n ≤ α * n * k := by
      have : Real.log n ≤ Real.log m / m * n := by rwa [div_le_iff₀ n0] at anti
      calc (s : ℝ) * Real.log n ≤ (k * W) * (Real.log m / m * n) := by gcongr
        _ = (W * Real.log m) * (k * n / m) := by ring
        _ ≤ (α * m) * (k * n / m) := by gcongr
        _ = _ := by field_simp
    have en : (n : ℝ) ^ s = Real.exp (s * Real.log n) := by rw [Real.exp_natCast_mul, Real.exp_log n0]
    rw [en, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : α * n * k ≤ ε / 3 * n * k := by gcongr
    linarith

/-- The second range: k is large, W is a fraction of m. -/
lemma scale_second {ε ν C₁ : ℝ} (hε : 0 < ε) (hν : 0 < ν) (hν1 : ν ≤ 1 / 2) (hC : 0 < C₁) :
    ∃ K₀ : ℕ, ∃ c₁ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m n k k₁ M W : ℕ, m₀ ≤ m → m ≤ n → K₀ < k → (k : ℝ) ≤ c₁ * m → k₁ ≤ k →
      W = ⌊ν * m⌋₊ → M + k₁ = m →
      C₁ * rho k m ≤ W ∧ (W : ℝ) ≤ m / 2 ∧ (W : ℝ) ≤ ν * m ∧
        Real.exp (n * (k₁ / M : ℝ)) * (n : ℝ) ^ k₁ * ((k₁ + 1) ^ n : ℕ) ≤ Real.exp (ε * n * k) := by
  obtain ⟨K₀, hK⟩ := log_small (show 0 < ε / 4 by positivity)
  obtain ⟨m₁, h1⟩ := log_small (show 0 < min (ν / (4 * C₁)) (ε / 4) by positivity)
  refine ⟨K₀, min (ν / (4 * C₁)) (1 / 2), by positivity, max m₁ (max ⌈2 / ν⌉₊ (max ⌈8 / ε⌉₊ 1)), ?_⟩
  intro m n k k₁ M W hm mn hk kc kk hW hM
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have m0 : (0 : ℝ) < m := by linarith
  have nr : (m : ℝ) ≤ n := by exact_mod_cast mn
  have n0 : (0 : ℝ) < n := by linarith
  have k0 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have k1r : (k₁ : ℝ) ≤ k := by exact_mod_cast kk
  have kc1 : (k : ℝ) ≤ ν / (4 * C₁) * m := kc.trans (by gcongr; exact min_le_left _ _)
  have kc2 : (k : ℝ) ≤ 1 / 2 * m := kc.trans (by gcongr; exact min_le_right _ _)
  have a1 : 2 ≤ ν * m := by
    have : (⌈2 / ν⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈2 / ν⌉₊ ≤ m)
    have := (Nat.le_ceil (2 / ν)).trans this
    rw [div_le_iff₀ hν] at this; linarith
  have a2 : 8 ≤ ε * m := by
    have : (⌈8 / ε⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈8 / ε⌉₊ ≤ m)
    have := (Nat.le_ceil (8 / ε)).trans this
    rw [div_le_iff₀ hε] at this; linarith
  have W1 : (W : ℝ) ≤ ν * m := by rw [hW]; exact Nat.floor_le (by positivity)
  have W2 : ν * m < W + 1 := by rw [hW]; exact Nat.lt_floor_add_one _
  refine ⟨?_, W1.trans (by have : ν * m ≤ 1 / 2 * m := by gcongr
                           linarith), W1, ?_⟩
  · have l1 : 1 + Real.log m ≤ ν / (4 * C₁) * m := (h1 m (by omega)).trans (by gcongr; exact min_le_left _ _)
    have : C₁ * rho k m ≤ C₁ * (ν / (4 * C₁) * m + ν / (4 * C₁) * m) := by
      unfold rho; gcongr; linarith
    have e : C₁ * (ν / (4 * C₁) * m + ν / (4 * C₁) * m) = ν * m / 2 := by field_simp; ring
    linarith
  · have hMr : (M : ℝ) + k₁ = m := by exact_mod_cast hM
    have M1 : (m : ℝ) / 2 ≤ M := by linarith
    have e1 : (n : ℝ) * (k₁ / M) ≤ ε / 4 * n * k := by
      calc (n : ℝ) * (k₁ / M) ≤ n * (k / (m / 2)) := by gcongr
        _ = 8 * (n * k / (4 * m)) := by field_simp; ring
        _ ≤ (ε * m) * (n * k / (4 * m)) := by gcongr
        _ = _ := by field_simp
    have l2 : 1 + Real.log n ≤ ε / 4 * n := (h1 n (by omega)).trans (by gcongr; exact min_le_right _ _)
    have ln0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have e2 : (k₁ : ℝ) * Real.log n ≤ ε / 4 * n * k := by
      calc (k₁ : ℝ) * Real.log n ≤ k * (ε / 4 * n) := by gcongr; linarith
        _ = _ := by ring
    have l3 : Real.log (k₁ + 1) ≤ ε / 4 * k := by
      refine le_trans ?_ (hK k (by omega))
      calc Real.log (k₁ + 1) ≤ Real.log (Real.exp 1 * k) := by
            apply Real.log_le_log (by positivity)
            have : 2 * (k : ℝ) ≤ Real.exp 1 * k := by gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
            linarith
        _ = _ := by rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    have en : (n : ℝ) ^ k₁ = Real.exp (k₁ * Real.log n) := by rw [Real.exp_natCast_mul, Real.exp_log n0]
    have ek : (((k₁ + 1) ^ n : ℕ) : ℝ) = Real.exp (n * Real.log (k₁ + 1)) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]; push_cast; rfl
    rw [en, ek, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have e3 : (n : ℝ) * Real.log (k₁ + 1) ≤ n * (ε / 4 * k) := by gcongr
    have : 0 ≤ ε * n * k := by positivity
    linarith

end MarginGood
