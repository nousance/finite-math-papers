module

public import Review.ExpansionProof.SquareRates

@[expose] public section

/-!
# Conditional probabilities from a common exponential scale

The coefficient of the denominator may depend on the dimensions.
Only the lower bound one and the ordering of the two coefficients
enter the error bound.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Filter

/-- Divide two leading terms with additive errors of a smaller base.
The final base and threshold are independent of all four quantities. -/
theorem ratio_errors {q γ : ℝ} (hγ : 0 < γ) (hγq : γ < q) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ D N P Q : ℝ,
      0 ≤ P → P ≤ Q → 1 ≤ Q →
      |D - Q*q^n| ≤ γ^n → |N - P*q^n| ≤ γ^n → 0 < D ∧ |N/D - P/Q| ≤ r^n := by
  have hq := hγ.trans hγq
  obtain ⟨r,hr,hr'⟩ := exists_between ((div_lt_one hq).mpr hγq)
  have hr₀ := (div_pos hγ hq).trans hr
  refine ⟨r,hr₀,hr',?_⟩
  filter_upwards [Square.eventually_poly_mul_pow hγ.le ((div_lt_iff₀ hq).mp hr) 4 0]
    with n hn D N P Q hP hPQ hQ hD hN
  rw [pow_zero,mul_one,mul_pow] at hn
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hD' : q^n / 2 ≤ D := by
    have ha : r^n * q^n ≤ q^n :=
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr₀.le hr'.le)
    have hb : q^n ≤ Q*q^n := le_mul_of_one_le_left (by positivity) hQ
    linarith only [hn,ha,hb,(abs_le.mp hD).1,pow_pos hq n]
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD'
  have he : |P/Q * (D-Q*q^n)| ≤ γ^n := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hP hQ₀.le)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hQ₀).mpr hPQ)).trans hD
  have hu := (abs_sub _ _).trans (add_le_add hN he)
  have hi : N/D - P/Q = ((N-P*q^n) - P/Q * (D-Q*q^n)) / D := by
    field_simp
    ring
  refine ⟨hd,?_⟩
  rw [hi,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact hu.trans (by linarith only [hn,mul_le_mul_of_nonneg_left hD' (pow_pos hr₀ n).le])

end FiniteMath.Boundary.Links
end
