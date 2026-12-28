module

public import Review.ExpansionProof.WindowProfileCritical
public import Review.ExpansionProof.Marked

@[expose] public section

/-! # The logarithmic transition profile and sharpness for the leading sum

Theorem `main_profile` gives (18.1) for the actual leading sum. The two
normalized quantities at the second transition have the same coefficient
8/3. Their powers differ by one third.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Filter Real Topology Correction

variable {ρ : ℕ → ℝ}

private theorem coeff_six : Marked.coeff 2 6 = 2 := by
  norm_num [Marked.coeff_top (d := 2) (by decide), Nat.factorial]

theorem main_critical (j : ℕ)
    (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n = (2/3)*log n) :
    Tendsto (fun n : ℕ => main 2 j n (ρ n) 0 / (c j * cutoff 2 ^ n) / (n:ℝ)^(10/3:ℝ))
      atTop (𝓝 (8/3)) :=
  main_critical_of_coeff coeff_six j hρ

theorem sharp_ratio (j : ℕ)
    (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n = (2/3)*log n) :
    Tendsto (fun n => (sharpTerm j n (ρ n) 0 / main 2 j n (ρ n) 0) /
      (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 1) :=
  sharp_ratio_of_coeff coeff_six j hρ

end FiniteMath.Boundary.Expansion.Window
end
