module

public import Review.ExpansionProof.Model
public import Review.ExpansionProjection.Solution

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical
open FiniteMath.Review

def Compressible {m l : ℕ} (α ν : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin l))) (x : Sample m l) : Prop :=
  ∃ u : Fin m → ℝ, (∑ i, u i ^ 2) = 1 ∧ ¬ ExpansionProjection.incompressible α ν u ∧
    WithLp.toLp 2 (fun j => ∑ i, (vector (x j) i : ℝ) * u i) ∈ V

/-- Bounded heads in a block with prescribed left-relation image. -/
def LocalizationTarget : Prop :=
  ∀ T c ζ : ℝ, 0 ≤ T → 1/2 < c → 0 < ζ →
  ∃ α ν : ℝ, ∃ H : ℕ, 0 < α ∧ α ≤ 1/2 ∧ 0 < ν ∧ ν ≤ 1 ∧
  ∀ J k : ℕ, ∃ N : ℕ, ∀ m l : ℕ, N ≤ m → m ≤ l+J → l ≤ m+J →
  ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1/4 → |δ| ≤ 1/2 → m*δ^2 ≤ T →
  ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin l)), Module.finrank ℝ V ≤ k →
  ∃ E : Finset (Fin m) → Sample m l → Prop,
    (∀ I, I.card ≤ H → prob ρ (pos ρ δ) (neg ρ δ) (E I) ≤ c ^ m ∧
      ∀ x y : Sample m l, (∀ j i, i ∈ I → x j i = y j i) → E I x → E I y) ∧
    prob ρ (pos ρ δ) (neg ρ δ)
      (fun x => Compressible α ν V x ∧ ¬∃ I, I.card ≤ H ∧ E I x) ≤ ζ ^ m

end FiniteMath.Boundary
end
