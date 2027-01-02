module

public import Review.NearFair.Analytic.ThetaCircuitTable
public import Review.NearFair.ThetaRelations

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov Matrix
open _root_.NearFair
open scoped Classical

noncomputable section

theorem balancedPairCoefficient_real {r m : ℕ} (a : Fin r ↪ Fin m)
    (B : Finset (Fin m)) (σ τ : Fin m → Bool) (i : Fin r) :
    (((balancedPairCoefficients a B σ τ i).val : ℝ) - 1) * copySign (σ (a i)) =
      if a i ∈ B then copySign (τ (a i)) else 0 := by
  by_cases hb : a i ∈ B
  · cases hs : σ (a i) <;> cases ht : τ (a i) <;>
      norm_num [balancedPairCoefficients, hb, hs, ht, copySign]
  · simp [balancedPairCoefficients, hb]

theorem embeddedRelation_selectedSet {r m : ℕ} (b : Fin r ↪ Fin m)
    (τ : Fin m → Bool) (j : Fin m) :
    embeddedRelation b (fun i => copySign (τ (b i))) j =
      if j ∈ selectedSet b then copySign (τ j) else 0 := by
  by_cases hj : j ∈ selectedSet b
  · obtain ⟨i, _, rfl⟩ := mem_map.mp hj
    rw [embeddedRelation_apply, ite_eq_left (mem_selectedSet b i)]
  · rw [ite_eq_right hj]
    apply embeddedRelation_apply_off
    intro i hi
    exact hj (hi ▸ mem_selectedSet b i)

theorem theta_coefficients_linear (c : Fin 6 → Fin 3) (hc : ThetaCoefficientSpan c)
    (s : Fin 6 → ℝ) :
    (fun i => ((c i).val - 1 : ℝ) * s i) =
      (-((c 2).val - 1 : ℝ)) • thetaCoefficients₁ s +
      (-((c 4).val - 1 : ℝ)) • thetaCoefficients₂ s := by
  obtain ⟨h01, h23, h45, hsum⟩ := hc
  have hs : ((c 0).val : ℝ) + (c 2).val + (c 4).val = 3 := by exact_mod_cast hsum
  have h0 : ((c 0).val - 1 : ℝ) = -((c 2).val - 1 : ℝ) - ((c 4).val - 1 : ℝ) := by linarith
  funext i
  fin_cases i <;>
    norm_num [thetaCoefficients₁, thetaCoefficients₂, ← h01, ← h23, ← h45, h0] <;> ring

theorem thetaCircuit_span_of_coefficients {m r : ℕ} (l : ThetaLabel m)
    (b : Fin r ↪ Fin m) (σ τ : Fin m → Bool)
    (hσ : ∀ i, σ (thetaEmbedding l i) = thetaSigns l i)
    (hBA : selectedSet b ⊆ selectedSet (thetaEmbedding l))
    (hc : ThetaCoefficientSpan (balancedPairCoefficients (thetaEmbedding l) (selectedSet b) σ τ)) :
    embeddedRelation b (fun i => copySign (τ (b i))) ∈ thetaSpace l := by
  let a := thetaEmbedding l
  let c := balancedPairCoefficients a (selectedSet b) σ τ
  let s : Fin 6 → ℝ := fun i => copySign (thetaSigns l i)
  have hlin := theta_coefficients_linear c hc s
  apply Submodule.mem_span_pair.mpr
  refine ⟨-((c 2).val - 1 : ℝ), -((c 4).val - 1 : ℝ), ?_⟩
  funext j
  by_cases hj : j ∈ selectedSet a
  · obtain ⟨i, _, rfl⟩ := mem_map.mp hj
    change -((c 2).val - 1 : ℝ) * thetaU l (a i) +
      -((c 4).val - 1 : ℝ) * thetaV l (a i) = _
    rw [thetaU_apply, thetaV_apply, embeddedRelation_selectedSet]
    have hreal := balancedPairCoefficient_real a (selectedSet b) σ τ i
    rw [hσ] at hreal
    exact (congrFun hlin i).symm.trans hreal
  · have ha : ∀ i, a i ≠ j := fun i hi => hj (hi ▸ mem_selectedSet a i)
    have hb : ∀ i, b i ≠ j := fun i hi => hj (hBA (hi ▸ mem_selectedSet b i))
    have hu : thetaU l j = 0 := embeddedRelation_apply_off a _ j ha
    have hv : thetaV l j = 0 := embeddedRelation_apply_off a _ j ha
    have hw := embeddedRelation_apply_off b (fun i => copySign (τ (b i))) j hb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu, hv, hw, mul_zero, add_zero]

end

end FiniteMath.NearFair.Analytic
