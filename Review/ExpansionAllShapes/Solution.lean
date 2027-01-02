module

public import Review.ExpansionProof.OneReview
public import Review.ExpansionProof.OneShapes
public import Review.ExpansionProof.Singularity

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.Rectangles

open Filter Module Finset Topology
open scoped Classical
open FiniteSum

/-- Uniformly in the shape and rank threshold, including equality
at the joint cutoff. The proof uses the verified pair-free square gap. -/
theorem uniform_inclusive :
    ∀ θ : ℝ, 0 < θ → ∀ D : Bool,
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D θ Z ∧
        ∀ T : ℝ, ∃ γ ε : ℝ, 0 < γ ∧ γ < θ ∧ 0 < ε ∧ ε ≤ 1 ∧
          ∀ᶠ N : ℕ in atTop, ∀ m n t : ℕ, max m n = N → t < m → t < n →
            (1/2:ℝ)^((m-t)+(n-t)-1) ≤ θ →
            ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (N:ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
              let Z₀ := Z m (m-t) n ρ δ + Z n (n-t) m ρ δ
              let Z₁ := Z m (m-t+1) n ρ δ + Z n (n-t+1) m ρ δ
              |rankProbability m n ρ δ (fun r => r ≤ t) - Z₀| ≤ γ^N ∧
              |rankProbability m n ρ δ (fun r => r = t) - (Z₀-Z₁)| ≤ γ^N := by
  intro θ hθ D
  refine ⟨_, represents_Z D θ, ?_⟩
  intro T
  obtain ⟨γ, ε, hγ, hγθ, hε, hε', h⟩ :=
    OneSide.uniform_shapes true (fun _ => square_gap) D T hθ
  refine ⟨γ, ε, hγ, hγθ, hε, hε', ?_⟩
  filter_upwards [h] with N hN m n t hmn hm hn hcut ρ δ hρ hρε hδ hD
  dsimp only
  rw [probability_eq, probability_eq]
  exact hN ρ δ hρ hρε hδ hD _ le_rfl m n t hmn hm hn hcut

#print axioms uniform_inclusive

end FiniteMath.Boundary.Verification.Rectangles
end
