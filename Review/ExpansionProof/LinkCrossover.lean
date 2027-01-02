module

public import Review.ExpansionProof.LinkCrossoverCore

@[expose] public section

/-! # Conditional shares in the logarithmic rare-zero window -/

noncomputable section
namespace FiniteMath.Boundary.Links.Crossover

open Filter Topology
open scoped Classical

variable {ρ δ : ℕ → ℝ} {y t : ℝ}

/-- The comparison is between actual conditional probabilities, including
matrices carrying more than one explanation. -/
theorem shares (point : Bool)
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) :
    (∀ᶠ n : ℕ in atTop, 0 < total point n (ρ n) (δ n)) ∧
    Tendsto (fun n : ℕ => joint point (ρ n) (δ n) (n := n) (support 3) /
      total point n (ρ n) (δ n)) atTop (𝓝 (criticalQ t / (Real.exp (-y) + criticalQ t))) ∧
    Tendsto (fun n : ℕ => joint point (ρ n) (δ n) (n := n) (support 4) /
      total point n (ρ n) (δ n)) atTop (𝓝 (Real.exp (-y) / (Real.exp (-y) + criticalQ t))) ∧
    Tendsto (fun n : ℕ => joint point (ρ n) (δ n) (n := n)
      (fun x => support 3 x ∧ support 4 x) / total point n (ρ n) (δ n)) atTop (𝓝 0) := by
  obtain ⟨hM,hT,hP,hI⟩ := scaled point hw ht
  have hL := window_sum_pos y t
  have cancel (n : ℕ) (a b : ℝ) : (4:ℝ)^n * a / (4^n * b) = a / b :=
    mul_div_mul_left _ _ (by positivity)
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [hM.eventually (lt_mem_nhds hL)] with n hn
    exact pos_of_mul_pos_right hn (by positivity : (0 : ℝ) ≤ 4^n)
  · simpa only [Pi.div_def, cancel, triple_share] using hT.div hM hL.ne'
  · simpa only [Pi.div_def, cancel, pairs_share] using hP.div hM hL.ne'
  · simpa only [Pi.div_def, cancel, zero_div] using hI.div hM hL.ne'

/-- In the centered window with vanishing scaled bias, the two conditional probabilities
are 4/7 and 3/7. The two events can intersect at finite size. -/
theorem centered (point : Bool)
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 0))
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => joint point (ρ n) (δ n) (n := n) (support 3) /
      total point n (ρ n) (δ n)) atTop (𝓝 (4/7)) ∧
    Tendsto (fun n : ℕ => joint point (ρ n) (δ n) (n := n) (support 4) /
      total point n (ρ n) (δ n)) atTop (𝓝 (3/7)) := by
  obtain ⟨-,hT,hP,-⟩ := shares point hw ht
  rw [← triple_share, triple_share_zero] at hT
  rw [← pairs_share, pairs_share_zero] at hP
  exact ⟨hT,hP⟩

end FiniteMath.Boundary.Links.Crossover
end
