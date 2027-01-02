module

public import Review.NearFair.Profiles.TransferBasic
public import Review.NearFair.Profiles.ProbabilityDefinitions
public import Review.NearFair.Profiles.LeadingFiniteLimit
public import Review.NearFair.General.LeadingAllN

@[expose] public section

namespace NearFair.Profiles
open Filter Topology
noncomputable section

/-- The explicit leading hyperbolic-cosine crossover for the actual real
corank probability, for every fixed corank at least two. -/
theorem leading_bounded_crossover {k : ℕ} (hk : 2 ≤ k) {δ : ℕ → ℝ} {t : ℝ}
    (hδ : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => signCorankProbability (1 / 2 + δ n) k n /
      ((n : ℝ) ^ (2 * k) * ((1 / 2 : ℝ) ^ k) ^ n))
      atTop (𝓝 (2 / (k.factorial : ℝ) * Real.cosh (4 * t) ^ k)) := by
  obtain ⟨w, C, c, hw, _, _, hc, he⟩ := General.theoremN_all_n_exponential hk
  have hp : Tendsto (fun n : ℕ => 1 / 2 + δ n) atTop (𝓝 (1 / 2)) := by
    simpa only [add_zero] using (tendsto_delta_zero hδ).const_add (1 / 2 : ℝ)
  apply tendsto_div_of_relative_exponential_error (C := C) hc
    (eventually_pos_scale (2 * k) (by positivity)) ?_ (tendsto_leadingMoment_bounded k hδ)
  filter_upwards [eventually_in_fair_window hp hw] with n hn
  exact he n (1 / 2 + δ n) hn

theorem corank_two_bounded_crossover {δ : ℕ → ℝ} {t : ℝ}
    (hδ : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => signCorankProbability (1 / 2 + δ n) 2 n /
      ((n : ℝ) ^ 4 * (1 / 4 : ℝ) ^ n)) atTop (𝓝 (Real.cosh (4 * t) ^ 2)) := by
  convert leading_bounded_crossover (k := 2) (by omega) hδ using 1 <;> norm_num

theorem leading_fair_crossover {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => signCorankProbability (1 / 2) k n /
      ((n : ℝ) ^ (2 * k) * ((1 / 2 : ℝ) ^ k) ^ n)) atTop (𝓝 (2 / (k.factorial : ℝ))) := by
  simpa using leading_bounded_crossover hk
    (δ := fun _ => 0) (t := 0) (by simp)

end
end NearFair.Profiles
