module

public import FiniteMath.FiniteLaw.JSSProductModel

@[expose] public section

/-!
# The conjecture for an arbitrary real-valued random variable

Each copy draws a fresh sample from the original probability space and
applies the given random variable. Its essential range can be any finite
set. We use equality of product laws to transfer both probabilities.
-/

noncomputable section
open MeasureTheory Filter Finset Matrix
open scoped Classical
universe u
namespace JSSClient

variable {Ω : Type u} [MeasurableSpace Ω]

def copies (I : Type) [Fintype I] (P : Measure Ω) : Measure (I → Ω) :=
  Measure.pi fun _ : I => P

def sampled {n : ℕ} (ξ : Ω → ℝ) (x : Cell n → Ω) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ξ (x (i,j))

def matrixProbability (P : Measure Ω) (ξ : Ω → ℝ) (n k : ℕ) : ℝ :=
  (copies (Cell n) P).real
    {x | k ≤ Module.finrank ℝ (LinearMap.ker (sampled ξ x).mulVecLin)}

def equalProbability (P : Measure Ω) (ξ : Ω → ℝ) (k : ℕ) : ℝ :=
  (copies (Fin (k+1)) P).real {x | ∀ i j, ξ (x i) = ξ (x j)}

/-- A direct random-variable formulation of the numbered inequality. -/
def RandomVariableClaim : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Ω → ℝ), Measurable ξ → (∃ S : Finset ℝ, ∀ᵐ ω ∂P, ξ ω ∈ S) →
    ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      matrixProbability P ξ n k ≤
        (P.real {ω | ξ ω = 0} + ε) ^ (k*n) + (equalProbability P ξ k + ε) ^ n

variable {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}

theorem law_finite (hξ : Measurable ξ) (h : ∃ S : Finset ℝ, ∀ᵐ ω ∂P, ξ ω ∈ S) :
    FiniteLaw (P.map ξ) := by
  obtain ⟨S,hS⟩ := h
  refine ⟨S, (ENNReal.toReal_eq_one_iff _).mpr ?_⟩
  have hs : MeasurableSet (S : Set ℝ) := S.finite_toSet.measurableSet
  rw [← prob_compl_eq_zero_iff hs, Measure.map_apply hξ hs.compl]
  exact ae_iff.mp hS

theorem copies_map (I : Type) [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    (hξ : Measurable ξ) :
    MeasurePreserving (fun x : I → Ω => fun i => ξ (x i)) (copies I P) (draw I (P.map ξ)) := by
  exact measurePreserving_pi (fun _ : I => P) (fun _ => P.map ξ)
    (f := fun _ => ξ) (fun _ => ⟨hξ,rfl⟩)

theorem sampled_probabilities (hξ : Measurable ξ) (hf : FiniteLaw (P.map ξ)) (n k : ℕ) :
    matrixProbability P ξ n k = tail (P.map ξ) n k ∧
      equalProbability P ξ k = collision (P.map ξ) k := by
  obtain ⟨h₁,h₂⟩ := products_measurable hf n k
  exact ⟨congrArg ENNReal.toReal ((copies_map _ P hξ).measure_preimage h₁),
    congrArg ENNReal.toReal ((copies_map _ P hξ).measure_preimage h₂)⟩

theorem randomVariable_of_product (h : ProductClaim) : RandomVariableClaim.{u} := by
  intro Ω _ P _ ξ hξ hfin k hk ε hε
  have hf := law_finite hξ hfin
  obtain ⟨N,hN⟩ := h (P.map ξ) hf k hk ε hε
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨h₁,h₂⟩ := sampled_probabilities hξ hf n k
  have hz : (P.map ξ).real {0} = P.real {ω | ξ ω = 0} :=
    congrArg ENNReal.toReal (Measure.map_apply hξ (measurableSet_singleton 0))
  rw [h₁, h₂, ← hz]
  exact hN n hn

end JSSClient
