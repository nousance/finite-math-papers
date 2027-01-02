module

public import Review.NearFair.CircuitMoments
public import Review.NearFair.ThetaLabels

@[expose] public section

namespace NearFair

open Finset Matrix Tikhomirov

noncomputable section

instance orientedThetaDecidable (t : Fin 15) (σ : Fin 5 → Bool) (x : Fin 6 → Bool) :
    Decidable (orientedTheta t σ x) :=
  inferInstanceAs (Decidable (theta (fun i => xor
    (Fin.cons (α := fun _ : Fin 6 => Bool) false σ (matchingEmbedding t i))
    (x (matchingEmbedding t i)))))

theorem six_circuit_orientation_count (x : Fin 6 → Bool) :
    ((univ : Finset (Fin 5 → Bool)).filter (fun σ => orientedCircuit 5 σ x)).card = 10 := by
  have h : ∀ y : Fin 6 → Bool,
      ((univ : Finset (Fin 5 → Bool)).filter (fun σ => orientedCircuit 5 σ y)).card = 10 := by
    decide +kernel
  exact h x

theorem theta_orientation_count (t : Fin 15) (x : Fin 6 → Bool) :
    ((univ : Finset (Fin 5 → Bool)).filter (fun σ => orientedTheta t σ x)).card = 5 := by
  have h : ∀ (t : Fin 15) (y : Fin 6 → Bool),
      ((univ : Finset (Fin 5 → Bool)).filter (fun σ => orientedTheta t σ y)).card = 5 := by
    decide +kernel
  exact h t x

theorem six_circuit_orientation_sum (x : Fin 6 → Bool) :
    (∑ σ : Fin 5 → Bool, ind (orientedCircuit 5 σ x)) = 10 := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (six_circuit_orientation_count x)
  calc
    (∑ σ : Fin 5 → Bool, ind (orientedCircuit 5 σ x)) =
        ∑ σ : Fin 5 → Bool, if orientedCircuit 5 σ x then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro σ _
      by_cases hσ : orientedCircuit 5 σ x <;> simp [ind, hσ]
    _ = (((univ : Finset (Fin 5 → Bool)).filter (fun σ => orientedCircuit 5 σ x)).card : ℝ) := by
      rw [Finset.sum_boole]
    _ = 10 := h

theorem theta_orientation_sum (t : Fin 15) (x : Fin 6 → Bool) :
    (∑ σ : Fin 5 → Bool, ind (orientedTheta t σ x)) = 5 := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (theta_orientation_count t x)
  calc
    (∑ σ : Fin 5 → Bool, ind (orientedTheta t σ x)) =
        ∑ σ : Fin 5 → Bool, if orientedTheta t σ x then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro σ _
      by_cases hσ : orientedTheta t σ x <;> simp [ind, hσ]
    _ = (((univ : Finset (Fin 5 → Bool)).filter (fun σ => orientedTheta t σ x)).card : ℝ) := by
      rw [Finset.sum_boole]
    _ = 5 := h

theorem thetaLabel_indicator_sum {n : ℕ} (x : Fin n → Bool) :
    (∑ t : ThetaLabel n, ind (thetaLabelPattern t x)) = 75 * (n.choose 6 : ℝ) := by
  classical
  simp only [ThetaLabel, Fintype.sum_prod_type, thetaLabelPattern]
  simp_rw [theta_orientation_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, card_rowSupport]
  ring

end

end NearFair
