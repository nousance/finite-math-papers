module

public import Review.BlocksFitProof.Upper
public import Review.BlocksFitProof.Lower

@[expose] public section

/-! # The minimax rate -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Fit

/-- The bound F(m, b) is even. -/
theorem half_bound {m b h : ℕ} (hb : 2 ≤ b) (hm : b < m) (hh : 2 * h < bound m b) :
    h ≤ bound m b / 2 - 1 := by
  have ev : 2 ∣ bound m b := by
    unfold bound
    have k : b-2 ∈ Finset.range (b-1) := by simp; omega
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ k)
    refine Nat.dvd_factorial (by norm_num) ?_
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  omega

theorem known (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) (h : ℕ) (h0 : 1 ≤ h) (hh : 2 * h < bound m b)
    (n : ℕ) (hn : 2*h-1 ≤ n) : ∃ C c : ℝ, 0 < c ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled →
      ∀ N, 1 ≤ N →
        (∃ T : Data (Fin m) b n N → Measure (Fin m → ℝ), estimator R T ∧
          ∀ μ, isLaw μ → atMost h μ →
            error T μ ≤ ENNReal.ofReal (C * (N:ℝ)^(-(1/((2*(2*h-1) : ℕ):ℝ))))) ∧
        ∀ T : Data (Fin m) b n N → Measure (Fin m → ℝ), estimator R T →
          ∃ μ, isLaw μ ∧ atMost h μ ∧
            ENNReal.ofReal (c * (N:ℝ)^(-(1/((2*(2*h-1) : ℕ):ℝ)))) ≤ error T μ := by
  obtain ⟨C, hC⟩ := unknown m b hb hm n (by omega)
  obtain ⟨a, a0, ha⟩ := lower_any m h (by omega) h0
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have K0 : (0:ℝ) < m.choose b := by exact_mod_cast Nat.choose_pos hm.le
  have e4 : 4*h-2 = 2*(2*h-1) := by omega
  refine ⟨C, a * ((n:ℝ)^(-(1/2:ℝ)) * (m.choose b:ℝ)^(-(1/((2*(2*h-1) : ℕ):ℝ)))), by positivity,
    fun R hR N hN => ⟨?_, fun T hT => ?_⟩⟩
  · obtain ⟨T, eT, hT⟩ := hC R hR N hN
    refine ⟨T, eT, fun μ lμ aμ => ?_⟩
    have := hT h h0 (le_min (by omega) (half_bound hb hm hh)) μ lμ aμ
    rwa [e4] at this
  · obtain ⟨μ, lμ, aμ, l⟩ := ha R (Rates.kept_kind hR) b n N hm.le hn hN T hT
    refine ⟨μ, lμ, aμ, (ENNReal.ofReal_le_ofReal ?_).trans l⟩
    have N0 : (0:ℝ) < N := by exact_mod_cast hN
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ a0.le
    rw [mul_assoc, ← Real.mul_rpow K0.le N0.le]
    unfold LostRisk.rate
    rw [one_mul, mul_one]
    push_cast
    split_ifs with h1
    · subst h1; norm_num
    · exact le_add_of_nonneg_left (by positivity)

end Fit
end ChangingBlocks
