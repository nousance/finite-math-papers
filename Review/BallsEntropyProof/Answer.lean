module

public import Review.BallsEntropyProof.Gap

@[expose] public section

/-! The statements for words indexed by Fin m. -/

noncomputable section
namespace BallsEnt
open Finset Module
open scoped Classical

lemma bridge {m : ℕ} (U : Submodule ℝ (Fin m → ℝ)) (p : ℝ) :
    ∑ x : Fin m → Bool, (∏ i, if x i then p else 1 - p) *
      Real.log ((#{y : Fin m → Bool | (fun i => (if y i then (1 : ℝ) else 0) - if x i then (1 : ℝ) else 0) ∈ U} : ℕ) : ℝ) = meanLog U p := by
  unfold meanLog
  refine Finset.sum_congr (by ext; simp) fun x _ => ?_
  have : #{y : Fin m → Bool | (fun i => (if y i then (1 : ℝ) else 0) - if x i then (1 : ℝ) else 0) ∈ U} = num U x := by
    unfold num
    congr 1
    ext y; simp only [mem_filter, mem_univ, true_and]; rfl
  rw [this]; rfl

end BallsEnt
