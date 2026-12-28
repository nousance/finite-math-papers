module

public import FiniteMath.ExactWalk.ExchangePhase
public import FiniteMath.ExactWalk.Walsh

@[expose] public section

/-!
# Passing a character bound to the parity sum

The selected second-block columns must work for every unit phase.
The pivot phase may depend on the prescribed parity target.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I E F R V : Type} [Fintype I] [Fintype E] [Fintype F] [Fintype R]
variable [AddCommGroup V] [Module Bit V] {p : ℝ}

theorem exchange_phase (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (e : E ⊕ F ⊕ R ≃ I) (c : I → V)
    (hE : LinearIndependent Bit (left e c)) (d : R → F → Bit)
    (hd : ∀ i, bitSum (middle e c) (d i) = right e c i) (U : Finset F)
    (hfourth : ∀ (z : F → ℂ) (w : R → ℂ), (∀ i, ‖z i‖ = 1) → (∀ j, ‖w j‖ = 1) →
      (∑ χ : AddChar (F → Bit) ℂ, (∏ i, factor (z i) (χ (Pi.single i 1)) ^ 2) *
        ∏ j, factor (w j) (χ (d j)) ^ 2) ≤
      ((∏ i ∈ U, kernel p (z i)) * ∏ j, kernel p (w j)) ^ 2)
    (s : V) (z : I → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ‖paritySum c s z‖ ≤
      ((Fintype.card (F → Bit) : ℝ) * (Fintype.card (R → Bit) : ℝ)) *
      ((∏ i ∈ U, kernel p (middle e z i)) * ∏ j, kernel p (right e z j)) := by
  obtain ⟨g, hg, he⟩ := parity_pivot e c hE d hd s z hz
  rw [he]
  have hu := hfourth (middle e z) (right e z) (fun _ => hz _) (fun _ => hz _)
  have hn : 0 ≤ (∏ i ∈ U, kernel p (middle e z i)) * ∏ j, kernel p (right e z j) :=
    mul_nonneg (prod_nonneg fun _ _ => kernel_nonneg hp hle _)
      (prod_nonneg fun _ _ => kernel_nonneg hp hle _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) hn)).mp
  rw [mul_pow]
  exact (walsh_bound d (middle e z) (right e z) g hg).trans
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _))

end LazyWalk.Exact
