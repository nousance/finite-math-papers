module

public import FiniteMath.ExactWalk.RealQuot
public import FiniteMath.ExactWalk.ModTwo

@[expose] public section

/-!
# Projecting a law from a pair of parity bases

The normalized lattice supplies the two rationally independent blocks.
The number of free visible coordinates is the middle size plus the
rank of the residual over the rationals.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I N : Type} [Fintype I] [Fintype N] {k r n : ℕ}

theorem law_quotient (A : Matrix N I ℚ) (b : N → ℚ)
    (e : Split I k r n) (a : I → Fin k → ℤ) (hk : A.rank = k)
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (hE : LinearIndependent Bit (left e (residue 2 ∘ a)))
    (hF : LinearIndependent Bit (middle e (residue 2 ∘ a))) :
    ∃ (t : ℕ) (C : Matrix (Fin t) (Visible k r) ℝ) (u v : Fin t ↪ Visible k r),
      t + (residual A e).rank = k ∧
      Fintype.card (Visible k r) = t + (r + (residual A e).rank) ∧
      C.rank = t ∧ goodBasis C u ∧ goodBasis C v ∧
      2*r ≤ (exposed u v).card + 2*(residual A e).rank ∧
      ∃ z, ∀ w, 0 < law A b e w → C *ᵥ vec w = z := by
  obtain ⟨h₁,h₂⟩ := independent_blocks hrel hE hF
  obtain ⟨t,C,u,v,ht,hC,hu,hv,hex,hz⟩ :=
    real_quotient A b e (law A b e) hk h₁ h₂ (law_supported A b e)
  refine ⟨t,C,u,v,ht,?_,hC,hu,hv,hex,hz⟩
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

end LazyWalk.Exact
