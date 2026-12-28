module

public import Review.ExpansionProof.LocalDefs
public import Review.ExpansionProof.SquareRates

@[expose] public section

/-! # Uniform error estimates for deleting one line -/

noncomputable section
namespace FiniteMath.Boundary.LocalProb

open Filter

/-- Any constant greater than 1/2 eventually bounds every single entry mass
under the bias hypothesis. The same threshold works for all admissible laws. -/
theorem eventually_entry_bound (T : ℝ) {q : ℝ} (hq : 1/2 < q) :
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1/2 → (t : ℝ)*δ^2 ≤ T →
      0 ≤ pos ρ δ ∧ 0 ≤ neg ρ δ ∧ ∀ i : Fin 3, ![ρ, pos ρ δ, neg ρ δ] i ≤ q := by
  have hq' : 0 < q-1/2 := sub_pos.mpr hq
  filter_upwards [Square.eventually_bias_small T,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (T / (q-1/2)^2)]
    with t hb ht ρ δ hρ hρ' hδ
  have hd := hb δ hδ
  have hd' : |δ| ≤ q-1/2 := by
    apply abs_le_of_sq_le_sq _ hq'.le
    by_contra! h
    have h₁ := (div_lt_iff₀ (sq_pos_of_pos hq')).mp ht
    exact h₁.not_ge ((mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg t)).trans hδ)
  have hρ1 : ρ ≤ 1 := by linarith
  refine ⟨pos_nonneg hρ1 hd, neg_nonneg hρ1 hd, ?_⟩
  have h₀ := abs_le.mp hd
  have h₁ := abs_le.mp hd'
  intro i
  fin_cases i
  · exact hρ'.trans hq.le
  · change (1-ρ)*(1/2+δ) ≤ q
    exact (mul_le_of_le_one_left (by linarith) (by linarith)).trans (by linarith)
  · change (1-ρ)*(1/2-δ) ≤ q
    exact (mul_le_of_le_one_left (by linarith) (by linarith)).trans (by linarith)

/-- Once the coefficient per column times the retained base is strictly
below d, the polynomially many choices of a predictor fit under d^t. -/
theorem eventually_forecast_bound {q c d : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hc : 0 ≤ c) (hgap : q*c < d) (a b s : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      ((t+a:ℕ) : ℝ)^(s+1) * 3^(3^s : ℕ) * (q^(t+b) * c^t) ≤ d^t := by
  filter_upwards [eventually_ge_atTop a,
    Square.eventually_poly_mul_pow (mul_nonneg hq hc) hgap
      (2^(s+1) * 3^(3^s : ℕ)) (s+1)] with t ht h
  have hta : ((t+a:ℕ) : ℝ) ≤ 2*t := by
    have h' : (a:ℝ) ≤ t := by exact_mod_cast ht
    rw [Nat.cast_add]
    linarith
  have hqpow : q^(t+b) ≤ q^t := pow_le_pow_of_le_one hq hq' (Nat.le_add_right _ _)
  calc
    _ ≤ (2*(t:ℝ))^(s+1) * 3^(3^s : ℕ) * (q^t * c^t) := by gcongr
    _ = 2^(s+1) * 3^(3^s : ℕ) * (t:ℝ)^(s+1) * (q*c)^t := by
      rw [mul_pow, mul_pow]
      ring
    _ ≤ _ := h.le

theorem merge_rates {x y z B : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxB : x < B) (hyB : y < B) (hzB : z < B) :
    ∃ d : ℝ, 0 < d ∧ d < B ∧ ∀ᶠ t : ℕ in atTop, x^t + (y^t + z^t) ≤ d^t := by
  let C := max x (max y z)
  have hC : C < B := max_lt hxB (max_lt hyB hzB)
  have hxC : x ≤ C := le_max_left _ _
  have hyC : y ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hzC : z ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨d, hd, hd'⟩ := exists_between hC
  refine ⟨d, (hx.trans_le hxC).trans hd, hd', ?_⟩
  filter_upwards [Square.eventually_poly_mul_pow (hx.le.trans hxC) hd 3 0] with t ht
  rw [pow_zero, mul_one] at ht
  calc
    _ ≤ C^t + (C^t + C^t) := by gcongr
    _ = 3 * C^t := by ring
    _ ≤ _ := ht.le

end FiniteMath.Boundary.LocalProb
end
