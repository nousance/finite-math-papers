module

public import FiniteMath.FiniteLaw.JSSRandomVariable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Product-space formulation of the fixed-corank limit

Both endpoint masses in the limiting base are probabilities under the
given law. The independent variables in the coincidence probability have
their own product space.
-/

noncomputable section
open MeasureTheory Filter Finset Matrix
open scoped Classical Topology
universe u
namespace JSSClient

def WeightedLimit : Prop :=
  ∀ {ι : Type} [Fintype ι] (a : ι → ℝ), Function.Injective a →
    ∀ w : ι → ℝ, (∀ i, 0 < w i) → (∑ i, w i) = 1 →
    ∀ k : ℕ, 0 < k →
      Tendsto (fun n : ℕ =>
        (∑ M : Matrix (Fin n) (Fin n) ι,
          if (M.map a).rank + k ≤ n then ∏ i, ∏ j, w (M i j) else 0) ^ (n : ℝ)⁻¹)
        atTop (𝓝 (max ((∑ i, if a i = 0 then w i else 0)^k) (∑ i, w i^(k+1))))

def ProductLimit : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], FiniteLaw μ →
    ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n : ℕ => tail μ n k ^ (n : ℝ)⁻¹)
        atTop (𝓝 (max (μ.real {0} ^ k) (collision μ k)))

def RandomVariableLimit : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Ω → ℝ), Measurable ξ → (∃ S : Finset ℝ, ∀ᵐ ω ∂P, ξ ω ∈ S) →
    ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n : ℕ => matrixProbability P ξ n k ^ (n : ℝ)⁻¹)
        atTop (𝓝 (max (P.real {ω | ξ ω = 0} ^ k) (equalProbability P ξ k)))

theorem productLimit_of_weighted (h : WeightedLimit) : ProductLimit := by
  intro μ _ hf k hk
  obtain ⟨S,hpos,hs⟩ := enumerate hf
  let a : ↥S → ℝ := fun i => i.val
  have ha : Function.Injective a := Subtype.val_injective
  let w : ↥S → ℝ := fun i => μ.real {a i}
  rw [zero_atom ha hs, collision_moment ha hs]
  simp_rw [tail_weighted ha hs]
  exact h a ha w hpos hs k hk

theorem randomVariableLimit_of_product (h : ProductLimit) : RandomVariableLimit.{u} := by
  intro Ω _ P _ ξ hξ hfin k hk
  have hf := law_finite hξ hfin
  have hz : (P.map ξ).real {0} = P.real {ω | ξ ω = 0} :=
    congrArg ENNReal.toReal (Measure.map_apply hξ (measurableSet_singleton 0))
  rw [← hz, (sampled_probabilities hξ hf 0 k).2]
  exact (h (P.map ξ) hf k hk).congr fun n => by rw [(sampled_probabilities hξ hf n k).1]

end JSSClient
