module

public import Review.ExpansionProof.ConverseRates

@[expose] public section

/-! # Errors smaller than every inverse power at a given exponential base -/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter

def Rapid (B : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ᶠ t : ℕ in atTop, (t:ℝ)^k * f t ≤ B^t

variable {f g : ℕ → ℝ} {B : ℝ}

theorem Below.rapid (hf : Below B f) : Rapid B f := by
  obtain ⟨c, hc, hc', h⟩ := hf
  intro k
  filter_upwards [h, Square.eventually_poly_mul_pow hc.le hc' 1 k] with t ht hp
  rw [one_mul] at hp
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans hp.le

theorem Rapid.mono (hf : Rapid B f) (h : ∀ᶠ t in atTop, g t ≤ f t) : Rapid B g := by
  intro k
  filter_upwards [hf k, h] with t ht he
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans ht

theorem Rapid.add (hf : Rapid B f) (hg : Rapid B g) (hB : 0 ≤ B) :
    Rapid B (fun t => f t + g t) := by
  intro k
  filter_upwards [hf (k+1), hg (k+1), eventually_ge_atTop 2] with t ht hu ht₂
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht₂
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (t:ℝ))
  rw [← mul_assoc, ← pow_succ', mul_add]
  exact (add_le_add ht hu).trans (by
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right ht' (pow_nonneg hB _))

end FiniteMath.Boundary.Converse
end
