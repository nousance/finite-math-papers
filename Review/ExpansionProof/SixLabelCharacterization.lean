module

public import Review.ExpansionProof.SixLabelConverse

@[expose] public section

/-!
# The five-label core in real coordinates

The coefficients and the single-zero witness here are real-valued.
In particular, the position of the doubled coefficient can be recovered
from the subspace alone.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Module Finset Core
open scoped Classical

theorem one_zero_iff {m : ℕ} (V : Submodule ℝ (Fin m → ℝ)) (i : Fin m) :
    (∃ x ∈ V, x i = 0 ∧ ∀ j, j ≠ i → x j = 1 ∨ x j = -1) ↔
      (forcedZero V i).Nonempty := by
  constructor
  · rintro ⟨x,hx,hi,hs⟩
    let y : Fin m → Bool := fun j => decide (x j = 1)
    have he : Function.update (signs y) i 0 = x := by
      funext j
      by_cases h : j = i
      · subst j
        rw [Function.update_self,hi]
      rw [Function.update_of_ne h]
      exact Sixth.FourCube.signs_bit (by
        rcases hs j h with hz|hz
        · exact ⟨true,hz⟩
        · exact ⟨false,hz⟩)
    exact ⟨y,mem_forcedZero.mpr (he.symm ▸ hx)⟩
  · rintro ⟨y,hy⟩
    refine ⟨_,mem_forcedZero.mp hy,Function.update_self ..,?_⟩
    intro j hj
    rw [Function.update_of_ne hj]
    exact sign_cases _

theorem cores_five_zero_mathlib (V : Submodule ℝ (Fin 5 → ℝ)) (i : Fin 5) :
    V ∈ cores 5 1 ∧ (∃ x ∈ V, x i = 0 ∧ ∀ j, j ≠ i → x j = 1 ∨ x j = -1) ↔
      ∃ ε : Fin 5 → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
        ∀ x : Fin 5 → ℝ, x ∈ V ↔ 2 * ε i * x i = ∑ j ∈ univ.erase i, ε j * x j := by
  rw [one_zero_iff,cores_five_circuit_iff]
  constructor
  · rintro ⟨σ,hσ⟩
    exact ⟨fun j => sign (σ j),fun j => sign_cases _,hσ⟩
  · rintro ⟨ε,hε,h⟩
    have he (j : Fin 5) : ∃ b, ε j = sign b := by
      rcases hε j with hj|hj
      · exact ⟨true,hj⟩
      · exact ⟨false,hj⟩
    choose σ hσ using he
    exact ⟨σ,by simpa only [hσ] using h⟩

theorem cores_five_mathlib (V : Submodule ℝ (Fin 5 → ℝ)) :
    V ∈ cores 5 1 ↔
      ∃ (i : Fin 5) (ε : Fin 5 → ℝ), (∀ j, ε j = 1 ∨ ε j = -1) ∧
        ∀ x : Fin 5 → ℝ, x ∈ V ↔ 2 * ε i * x i = ∑ j ∈ univ.erase i, ε j * x j := by
  constructor
  · intro hV
    obtain ⟨i,-,hc,-⟩ := cores_five_forcedZero hV
    exact ⟨i,(cores_five_zero_mathlib V i).mp
      ⟨hV,(one_zero_iff V i).mpr (card_pos.mp (by omega))⟩⟩
  · rintro ⟨i,hi⟩
    exact ((cores_five_zero_mathlib V i).mpr hi).1

end FiniteMath.Boundary.Expansion.Lift
end
