module

public import Review.BallsLowProof.Tails
public import Review.BallsBothProof.LowerFinal

@[expose] public section

/-! The hypothesis on one score holds, so the lower bound for both orientations is unconditional. -/

noncomputable section
namespace BallsRows
open Finset Filter Topology MeasureTheory
open scoped Classical

theorem local_tail : LocalTail := by
  intro η hη h f hf C ε hε
  obtain ⟨n₀, H⟩ := BallsLow.single_tail hη hf (v := 1 / 2) (V := C) (ε := min ε 1) (by norm_num) (by positivity) (min_le_right _ _)
  refine ⟨n₀, fun n d hn d1 d2 G _ ρ hρ X₀ h₀ fr I hI t t1 t2 => ?_⟩
  obtain ⟨a, b⟩ := H n d hn d1 d2 G ρ hρ X₀ h₀ fr I hI t t1 t2
  have e : prEnv ρ d X₀ (fun X => BallsGroup.M h (d / n) f ρ X₀ I + √n * t < BallsGroup.W h (d / n) f X I) =
      given ρ d X₀ (fun X => √n * t < BallsGroup.W h (d / n) f X I - BallsGroup.M h (d / n) f ρ X₀ I) := by
    have : (fun X : Table n => BallsGroup.M h (d / n) f ρ X₀ I + √n * t < BallsGroup.W h (d / n) f X I) =
        fun X => √n * t < BallsGroup.W h (d / n) f X I - BallsGroup.M h (d / n) f ρ X₀ I := by
      funext X; exact propext (lt_sub_iff_add_lt'.symm)
    rw [this]; rfl
  rw [e]
  have q0 : 0 ≤ BallsGumbel.Q t := by unfold BallsGumbel.Q; positivity
  have m := mul_le_mul_of_nonneg_right (min_le_left ε 1) q0
  rw [abs_le]; constructor <;> linarith

theorem lower_both' {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) (x₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n → ∀ x, |x| ≤ x₁ →
      Real.exp (-((2 + ε) * rate h n x)) ≤ BallsNormal.prob n d (fun X => (∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f X I ≤ √n * level h n x) ∧
        ∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f (flip X) I ≤ √n * level h n x) := lower_both local_tail hη hf x₁ hε

end BallsRows
