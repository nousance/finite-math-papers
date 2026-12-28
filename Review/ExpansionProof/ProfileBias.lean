module

public import Review.ExpansionProof.ProfileWindow
public import Review.ExpansionProof.WindowProfileMain

@[expose] public section

/-! # Bounded bias in a sum over signed types

The correction exp(σ ξ) is taken separately for every oriented space.
A finite family may vary with n, and may even be empty. The uniform
bound on the number of active labels controls the entire sum.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Profile

open Finset Real Filter Topology Asymptotics Core Correction
open scoped Classical

variable {m j d S : ℕ} {ρ δ : ℕ → ℝ} {M T : ℝ}

def weight (n : ℕ) (r u : ℝ) (V : Space m) : ℝ :=
  fair V ^ n * exp ((gain V - (active V).card) * (n * r)) * exp (sigma V * (n * u^2))

theorem weight_eq (n : ℕ) (r u : ℝ) (V : Space m) :
    weight n r u V = fair V ^ n * exp (biasExponent V (n * r) (n * u^2)) := by
  rw [weight, mul_assoc, ← exp_add, biasExponent]

theorem weight_zero (n : ℕ) (r u : ℝ) (V : Space m) :
    weight n r u V = weight n r 0 V * exp (sigma V * (n * u^2)) := by
  simp [weight]

theorem weight_nonneg (n : ℕ) (r u : ℝ) (V : Space m) : 0 ≤ weight n r u V := by
  unfold weight fair
  positivity

/-- The sum of the orientation-dependent leading terms is an equivalent
before taking any averages over signs. -/
theorem weighted_sum (F : ∀ n : ℕ, Finset (Space (n-j)))
    (hF : ∀ n, ∀ V ∈ F n, (active V).card ≤ S ∧ 0 < fair V)
    (hr : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ M*log n)
    (hb : ∀ᶠ n : ℕ in atTop, (n:ℝ)*δ n^2 ≤ T) :
    (fun n => ∑ V ∈ F n, power n (ρ n) (δ n) V) ~[atTop]
    (fun n => ∑ V ∈ F n, weight n (ρ n) (δ n) V) := by
  rw [IsEquivalent, isLittleO_iff]
  intro ε hε
  filter_upwards [hr, hw, hb, bias_power_uniform S T M ε hε] with n hn hl hd hu
  change ‖(∑ V ∈ F n, power n (ρ n) (δ n) V) - ∑ V ∈ F n, weight n (ρ n) (δ n) V‖ ≤
    ε * ‖∑ V ∈ F n, weight n (ρ n) (δ n) V‖
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (sum_nonneg fun V _ => weight_nonneg n (ρ n) (δ n) V),
    ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun V hV => ?_)
  obtain ⟨hs, hf⟩ := hF n V hV
  have h : |power n (ρ n) (δ n) V / weight n (ρ n) (δ n) V - 1| ≤ ε := by
    rw [weight_eq]
    exact hu V hs hf _ _ hn hl hd
  have hp : 0 < weight n (ρ n) (δ n) V := by rw [weight_eq]; positivity
  rwa [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp] at h

private theorem weight_compare {n : ℕ} {V : Space m} (hs : (active V).card ≤ S)
    (hb : (n:ℝ)*δ n^2 ≤ T) (r : ℝ) :
    exp (-(4*(S:ℝ)^2*|T|)) * weight n r 0 V ≤ weight n r (δ n) V ∧
    weight n r (δ n) V ≤ exp (4*(S:ℝ)^2*|T|) * weight n r 0 V := by
  have h : |sigma V * (n * δ n^2)| ≤ 4*(S:ℝ)^2*|T| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*δ n^2)]
    exact mul_le_mul (sigma_bound hs) (hb.trans (le_abs_self _)) (by positivity) (by positivity)
  rw [weight_zero n r (δ n) V, mul_comm (weight n r 0 V)]
  exact ⟨mul_le_mul_of_nonneg_right (exp_le_exp.mpr (abs_le.mp h).1) (weight_nonneg ..),
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr (abs_le.mp h).2) (weight_nonneg ..)⟩

theorem family_theta (F : ∀ n : ℕ, Finset (Space (n-j)))
    (hF : ∀ n, ∀ V ∈ F n, (active V).card ≤ S ∧ 0 < fair V)
    (hr : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ M*log n)
    (hb : ∀ᶠ n : ℕ in atTop, (n:ℝ)*δ n^2 ≤ T) :
    (fun n => ∑ V ∈ F n, power n (ρ n) (δ n) V) =Θ[atTop]
    (fun n => ∑ V ∈ F n, power n (ρ n) 0 V) := by
  have h₁ := weighted_sum F hF hr hw hb
  have h₀ := weighted_sum F hF hr hw (δ := fun _ => 0) (T := 0) (by simp)
  refine h₁.isTheta.trans (IsTheta.trans ?_ h₀.isTheta.symm)
  refine theta_of_sandwich (b := exp (4*(S:ℝ)^2*|T|)) (exp_pos (-(4*(S:ℝ)^2*|T|)))
    (.of_forall fun _ => sum_nonneg fun _ _ => weight_nonneg ..) ?_
  filter_upwards [hb] with n hn
  rw [mul_sum, mul_sum]
  exact ⟨sum_le_sum fun V hv => (weight_compare (hF n V hv).1 hn (ρ n)).1,
    sum_le_sum fun V hv => (weight_compare (hF n V hv).1 hn (ρ n)).2⟩

/-- Flatten the marked sum using uniqueness of the copy parent. -/
def markedFamily (m d : ℕ) : Finset (Space m) :=
  (principal m d).filter fun V => signSpan V ≠ V ∧ gain V = 2

theorem marked_family_sum (m d n : ℕ) (r u : ℝ) :
    Expansion.Window.markedSum m d n r u = ∑ V ∈ markedFamily m d, power n r u V := by
  unfold Expansion.Window.markedSum Expansion.Window.marked markedFamily
  simp only [sum_filter]
  rw [Expansion.Window.sum_extra]
  simp only [sum_filter, ite_and]

theorem marked_family_bounds (m d : ℕ) (V : Space m) (hv : V ∈ markedFamily m d) :
    (active V).card ≤ 2*d+2 ∧ 0 < fair V := by
  obtain ⟨hp, hn, hg⟩ := mem_filter.mp hv
  have hW := copies_of_nonspanning hp hn
  have hV := Expansion.Window.mem_marked.mpr ⟨(extra_iff hW).mpr ⟨hp, hn, rfl⟩, hg⟩
  rw [Expansion.Window.marked_fair hW hV, cutoff]
  exact ⟨(Expansion.Window.marked_support hW hV).2, by positivity⟩

end FiniteMath.Boundary.Expansion.Profile
end
