module

public import Review.ExpansionProof.ConverseRapid
public import Review.ExpansionProof.TwoSideBridge

@[expose] public section

/-! # The polynomial all-center atom estimate for fair signs -/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter FiniteMath.Review

/-- A unit incompressible vector meeting a prescribed output space with
a fresh atom of mass above d at some center. -/
def polyBad {m l : ℕ} (α ν d : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin l))) (x : Sample m l) : Prop :=
  ∃ u : Fin m → ℝ, ExpansionProjection.incompressible α ν u ∧
    WithLp.toLp 2 (fun j => ∑ i, (vector (x j) i : ℝ) * u i) ∈ V ∧
    ∃ z, d < ExpansionInput.freshAtom 0 0 u z

/-- Estimate (15.1), allowing any bounded dimension gap and a fixed
output subspace of bounded dimension. The exceptional base is arbitrary. -/
def PolyAtoms : Prop :=
  ∀ α ν : ℝ, 0 < α → α ≤ 1/4 → 0 < ν → ν ≤ 1/2 →
  ∃ L : ℝ, ∃ D : ℕ, 0 < L ∧
    ∀ J k : ℕ, ∀ ξ : ℝ, 0 < ξ →
    ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, m-l ≤ J →
    ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin l)), Module.finrank ℝ V ≤ k →
      prob 0 (1/2) (1/2) (polyBad (m := m) α ν (L*((m:ℝ)+1)^D*(1/2)^m) V) ≤ ξ^m

end FiniteMath.Boundary.Converse
end
