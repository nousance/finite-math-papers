module

public import Review.ExpansionProof.WindowProfileMain
public import Review.ExpansionProof.ProfileScale

@[expose] public section

/-! # Relative size of the first discarded family at the second transition -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Filter Real Topology Correction

variable {ρ : ℕ → ℝ}

/-- The large denominator at the second transition includes contributions
from both the seven-label family and the six-label directions. -/
theorem main_critical_of_coeff (hp : Marked.coeff 2 6 = 2) (j : ℕ)
    (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n = (2/3)*log n) :
    Tendsto (fun n : ℕ => main 2 j n (ρ n) 0 / (c j * cutoff 2 ^ n) / (n:ℝ)^(10/3:ℝ))
      atTop (𝓝 (8/3)) := by
  have hm := main_profile (d := 2) (j := j) (by decide) (by omega)
    (critical_nonneg hρ) (hρ.mono fun _ h => h.le)
  refine Profile.transfer hm ?_
  refine (Profile.sharp_limit hp).congr' ?_
  filter_upwards [hρ] with n hn
  rw [hn]

theorem sharp_ratio_of_coeff (hp : Marked.coeff 2 6 = 2) (j : ℕ)
    (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n = (2/3)*log n) :
    Tendsto (fun n => (sharpTerm j n (ρ n) 0 / main 2 j n (ρ n) 0) /
      (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 1) := by
  have ht := (sharp_normalized j hρ).div (main_critical_of_coeff hp j hρ)
    (by norm_num : (8/3:ℝ) ≠ 0)
  rw [div_self (by norm_num : (8/3:ℝ) ≠ 0)] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : 0 < c j := by unfold c; split <;> norm_num
  have hb : 0 < cutoff 2 := by unfold cutoff; positivity
  have he : (n:ℝ)^(-(1/3):ℝ) = (n:ℝ)^3 / (n:ℝ)^(10/3:ℝ) := by
    rw [show (-(1/3):ℝ) = (3:ℕ) - (10/3:ℝ) by norm_num,
      Real.rpow_sub (by positivity : (0:ℝ) < n), Real.rpow_natCast]
  rw [Pi.div_apply, div_div_div_comm, div_div_div_cancel_right₀ (by positivity : c j * cutoff 2 ^ n ≠ 0), he]

end FiniteMath.Boundary.Expansion.Window
end
