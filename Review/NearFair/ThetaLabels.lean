module

public import Review.NearFair.CircuitLabels

@[expose] public section

/-!
# The explicit theta label family and its fair first moment

The fifteen rows of `matchingOrder` list the perfect matchings on six ordered
vertices, with the first pair containing vertex zero. We use thirty-two
orientations, fixing the coefficient of vertex zero. The probability and
cardinality identities below concern this explicit finite family.
-/

namespace NearFair

open Finset Tikhomirov

noncomputable section

def matchingOrder : Fin 15 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 3, 5], ![0, 1, 2, 5, 3, 4],
    ![0, 2, 1, 3, 4, 5], ![0, 2, 1, 4, 3, 5], ![0, 2, 1, 5, 3, 4],
    ![0, 3, 1, 2, 4, 5], ![0, 3, 1, 4, 2, 5], ![0, 3, 1, 5, 2, 4],
    ![0, 4, 1, 2, 3, 5], ![0, 4, 1, 3, 2, 5], ![0, 4, 1, 5, 2, 3],
    ![0, 5, 1, 2, 3, 4], ![0, 5, 1, 3, 2, 4], ![0, 5, 1, 4, 2, 3]]

theorem matchingOrder_bijective (t : Fin 15) : Function.Bijective (matchingOrder t) := by
  revert t
  decide

def matchingEmbedding (t : Fin 15) : Fin 6 ↪ Fin 6 :=
  ⟨matchingOrder t, (matchingOrder_bijective t).1⟩

def orientedTheta (t : Fin 15) (σ : Fin 5 → Bool) (x : Fin 6 → Bool) : Prop :=
  theta (fun i => xor (Fin.cons (α := fun _ : Fin 6 => Bool) false σ (matchingEmbedding t i))
    (x (matchingEmbedding t i)))

theorem orientedTheta_mass_half (t : Fin 15) (σ : Fin 5 → Bool) :
    columnMass (1 / 2) (orientedTheta t σ) = 5 / 32 := by
  have h := columnMass_half_flip (Fin.cons false σ)
    (fun x : Fin 6 → Bool => theta (fun i => x (matchingEmbedding t i)))
  change columnMass (1 / 2) (orientedTheta t σ) = _ at h
  rw [columnMass_embedding, theta_mass_half] at h
  exact h

abbrev ThetaLabel (n : ℕ) := RowSupport n 6 × (Fin 15 × (Fin 5 → Bool))

def thetaLabelPattern {n : ℕ} (l : ThetaLabel n) (x : Fin n → Bool) : Prop :=
  orientedTheta l.2.1 l.2.2 (fun i => x (selectedRows l.1 i))

theorem thetaLabelPattern_mass_half {n : ℕ} (l : ThetaLabel n) :
    columnMass (1 / 2) (thetaLabelPattern l) = 5 / 32 := by
  change columnMass (1 / 2)
    (fun x => orientedTheta l.2.1 l.2.2 (fun i => x (selectedRows l.1 i))) = _
  rw [columnMass_embedding, orientedTheta_mass_half]

theorem card_thetaLabel (n : ℕ) : Fintype.card (ThetaLabel n) = 480 * n.choose 6 := by
  simp [ThetaLabel]
  ring

def thetaFirstMoment (n c : ℕ) : ℝ :=
  ∑ l : ThetaLabel n,
    prob (bernMat (1 / 2) (Fin n) (Fin c)) (columnEvent (thetaLabelPattern l))

theorem thetaFirstMoment_eq (n c : ℕ) :
    thetaFirstMoment n c = 480 * (n.choose 6 : ℝ) * (5 / 32 : ℝ) ^ c := by
  unfold thetaFirstMoment
  simp_rw [prob_columnEvent, thetaLabelPattern_mass_half]
  simp only [Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul, card_thetaLabel]
  push_cast
  rfl

/-- The displayed third-scale polynomial is the fair first moment of the
explicit copy-six-circuit and theta row/column label families. -/
theorem third_firstMoment_fair (n : ℕ) :
    2 * copyCircuitFirstMoment n 5 n + 2 * thetaFirstMoment n n =
      (3584 * (n.choose 8 : ℝ) + 2688 * n.choose 7 + 960 * n.choose 6) * (5 / 32 : ℝ) ^ n := by
  rw [copyCircuitFirstMoment_eq, six_circuit_mass_half, thetaFirstMoment_eq]
  norm_num
  have h := third_count_polynomial n
  have hr : (128 : ℝ) * ((n.choose 2 : ℝ) * (n - 1).choose 6) + 960 * n.choose 6 =
      3584 * n.choose 8 + 2688 * n.choose 7 + 960 * n.choose 6 := by exact_mod_cast h
  nlinarith only [congrArg (fun x : ℝ => x * (5 / 32 : ℝ) ^ n) hr]

end

end NearFair
