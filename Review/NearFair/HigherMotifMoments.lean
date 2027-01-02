module

public import Review.NearFair.HigherThirdBounds
public import Review.NearFair.CopyPartitionNonempty
public import Review.NearFair.MotifOrientationCounts

@[expose] public section

/-!
# Bias-uniform fair minima for all structured scale moments

Every orientation family covers each column a fixed number of times.
Summing column masses and applying the finite power-mean inequality
therefore proves that the complete moment is minimized at the fair law.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem sum_columnMass_and_of_indicator_sum {ι Λ : Type*} [Fintype ι] [Fintype Λ] [DecidableEq ι]
    (p : ℝ) (P : (ι → Bool) → Prop) (Q : Λ → (ι → Bool) → Prop) (C : ℝ)
    (hQ : ∀ x, (∑ l, ind (Q l x)) = C) :
    (∑ l, columnMass p (fun x => P x ∧ Q l x)) = C * columnMass p P := by
  have he (x : ι → Bool) : (∑ l, ind (P x ∧ Q l x)) = C * ind (P x) := by
    by_cases hx : P x
    · rw [ind_of hx, mul_one]
      simpa only [hx, true_and] using hQ x
    · rw [ind_of_not hx, mul_zero]
      simp only [hx, false_and, ind, ite_false, sum_const_zero]
  unfold columnMass prob
  rw [sum_comm]
  simp_rw [← mul_sum, he]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

theorem copyLevel_mass_sum (p : ℝ) (n a : ℕ) :
    (∑ l : CopyLevelLabel n a, columnMass p (copyPartitionPattern l.val)) =
      Fintype.card (UnsignedCopyLevelLabel n a) := by
  have he := (copyLevelOrientationEquiv n a).sum_comp
    (fun l : CopyLevelLabel n a => columnMass p (copyPartitionPattern l.val))
  rw [← he, Fintype.sum_sigma]
  change (∑ r : UnsignedCopyLevelLabel n a, ∑ σ : UnsignedNonroot r.val → Bool,
    columnMass p (copyPartitionPattern (signedCopyPartition r.val σ))) = _
  simp only [signedCopyPartition_mass_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem partitionCircuit_mass_sum_of_orientation {n a q : ℕ} (p D : ℝ)
    (hD : ∀ x : Fin (q + 1) → Bool, (∑ σ : Fin q → Bool, ind (orientedCircuit q σ x)) = D) :
    (∑ L : PartitionCircuitLabel n a q, columnMass p (partitionCircuitPattern L)) =
      ((n - a).choose (q + 1) : ℝ) * D * Fintype.card (UnsignedCopyLevelLabel n a) := by
  have hlevel (l : CopyLevelLabel n a) :
      (∑ b : RootCircuitSupport l.val (q + 1) × (Fin q → Bool),
        columnMass p (partitionCircuitPattern ⟨l, b⟩)) =
        ((n - a).choose (q + 1) : ℝ) * D * columnMass p (copyPartitionPattern l.val) := by
    have hb (x : Fin n → Bool) :
        (∑ b : RootCircuitSupport l.val (q + 1) × (Fin q → Bool),
          ind (orientedCircuit q b.2 (fun i => x (rootCircuitRows b.1 i)))) =
          ((n - a).choose (q + 1) : ℝ) * D := by
      rw [Fintype.sum_prod_type]
      simp_rw [hD]
      simp only [sum_const, card_univ, nsmul_eq_mul, card_rootCircuitSupport, l.property]
    have h := sum_columnMass_and_of_indicator_sum
      (ι := Fin n) (Λ := RootCircuitSupport l.val (q + 1) × (Fin q → Bool))
      p (copyPartitionPattern l.val)
      (fun b x => orientedCircuit q b.2 (fun i => x (rootCircuitRows b.1 i)))
      (((n - a).choose (q + 1) : ℝ) * D) hb
    have hp (b : RootCircuitSupport l.val (q + 1) × (Fin q → Bool)) :
        partitionCircuitPattern (⟨l, b⟩ : PartitionCircuitLabel n a q) =
          (fun x => copyPartitionPattern l.val x ∧ orientedCircuit q b.2 (fun i => x (rootCircuitRows b.1 i))) := rfl
    simp_rw [hp]
    exact h
  rw [Fintype.sum_sigma]
  simp_rw [hlevel]
  rw [← mul_sum, copyLevel_mass_sum]

theorem partitionCircuit_mass_sum {n a q : ℕ} (p D : ℝ)
    (hD : ∀ x : Fin (q + 1) → Bool, (∑ σ : Fin q → Bool, ind (orientedCircuit q σ x)) = D)
    (hfair : (2 : ℝ) ^ q * columnMass (1 / 2) (circuit (q + 1) 0) = D) :
    (∑ L : PartitionCircuitLabel n a q, columnMass p (partitionCircuitPattern L)) =
      (Fintype.card (PartitionCircuitLabel n a q) : ℝ) *
        ((1 / 2 : ℝ) ^ a * columnMass (1 / 2) (circuit (q + 1) 0)) := by
  rw [partitionCircuit_mass_sum_of_orientation p D hD, card_partitionCircuitLabel, card_copyLevelLabel_eq]
  push_cast
  have hp : (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a = 1 := by rw [← mul_pow]; norm_num
  calc
    ((n - a).choose (q + 1) : ℝ) * D * Fintype.card (UnsignedCopyLevelLabel n a) =
      ((2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a) *
        ((2 : ℝ) ^ q * columnMass (1 / 2) (circuit (q + 1) 0)) *
        ((n - a).choose (q + 1) : ℝ) * Fintype.card (UnsignedCopyLevelLabel n a) := by
          rw [hp, hfair]
          ring
    _ = _ := by ring

theorem partitionCircuit_power_sum_half_le {n a q c : ℕ} {p D : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hD : ∀ x : Fin (q + 1) → Bool, (∑ σ : Fin q → Bool, ind (orientedCircuit q σ x)) = D)
    (hfair : (2 : ℝ) ^ q * columnMass (1 / 2) (circuit (q + 1) 0) = D) :
    (∑ L : PartitionCircuitLabel n a q, columnMass (1 / 2) (partitionCircuitPattern L) ^ c) ≤
      ∑ L : PartitionCircuitLabel n a q, columnMass p (partitionCircuitPattern L) ^ c := by
  simp_rw [partitionCircuit_mass_half]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  exact orientation_power_sum_lower (fun L => columnMass p (partitionCircuitPattern L))
    (fun _ => prob_nonneg (isLaw_bernVec hp0 hp1 (Fin n)).nonneg _)
    ((1 / 2 : ℝ) ^ a * columnMass (1 / 2) (circuit (q + 1) 0))
    (partitionCircuit_mass_sum p D hD hfair) c

theorem partitionTheta_mass_sum (p : ℝ) (n a : ℕ) :
    (∑ L : PartitionThetaLabel n a, columnMass p (partitionThetaPattern L)) =
      (Fintype.card (PartitionThetaLabel n a) : ℝ) * ((1 / 2 : ℝ) ^ a * (5 / 32)) := by
  have hlevel (l : CopyLevelLabel n a) :
      (∑ t : ThetaLabel (n - a), columnMass p (partitionThetaPattern ⟨l, t⟩)) =
        (75 * ((n - a).choose 6 : ℝ)) * columnMass p (copyPartitionPattern l.val) := by
    have h := sum_columnMass_and_of_indicator_sum (ι := Fin n) (Λ := ThetaLabel (n - a))
      p (copyPartitionPattern l.val)
      (fun t x => thetaLabelPattern t (fun i => x (copyLevelRootEmbedding l i)))
      (75 * ((n - a).choose 6 : ℝ)) (fun x => thetaLabel_indicator_sum _)
    have hp (t : ThetaLabel (n - a)) :
        partitionThetaPattern (⟨l, t⟩ : PartitionThetaLabel n a) =
          (fun x => copyPartitionPattern l.val x ∧ thetaLabelPattern t (fun i => x (copyLevelRootEmbedding l i))) := rfl
    simp_rw [hp]
    exact h
  rw [Fintype.sum_sigma]
  simp_rw [hlevel]
  rw [← mul_sum, copyLevel_mass_sum, card_partitionThetaLabel, card_copyLevelLabel_eq]
  push_cast
  have hp : (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a = 1 := by rw [← mul_pow]; norm_num
  calc
    75 * ((n - a).choose 6 : ℝ) * Fintype.card (UnsignedCopyLevelLabel n a) =
      ((2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a) *
        (75 * ((n - a).choose 6 : ℝ) * Fintype.card (UnsignedCopyLevelLabel n a)) := by rw [hp, one_mul]
    _ = _ := by ring

theorem partitionTheta_power_sum_half_le {n a c : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ L : PartitionThetaLabel n a, columnMass (1 / 2) (partitionThetaPattern L) ^ c) ≤
      ∑ L : PartitionThetaLabel n a, columnMass p (partitionThetaPattern L) ^ c := by
  simp_rw [partitionTheta_mass_half]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  exact orientation_power_sum_lower (fun L => columnMass p (partitionThetaPattern L))
    (fun _ => prob_nonneg (isLaw_bernVec hp0 hp1 (Fin n)).nonneg _)
    ((1 / 2 : ℝ) ^ a * (5 / 32)) (partitionTheta_mass_sum p n a) c

theorem higherSecondSquareFirstMoment_half_le {n k : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    higherSecondSquareFirstMoment (1 / 2) n k ≤ higherSecondSquareFirstMoment p n k := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  exact partitionCircuit_power_sum_half_le hp0 hp1 four_circuit_orientation_sum
    (by change (2 : ℝ) ^ 3 * columnMass (1 / 2) (circuit 4 0) = 3
        rw [four_circuit_mass_half]
        norm_num)

theorem higherThirdSquareFirstMoment_half_le {n k : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    higherThirdSquareFirstMoment (1 / 2) n k ≤ higherThirdSquareFirstMoment p n k := by
  unfold higherThirdSquareFirstMoment
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    exact partitionCircuit_power_sum_half_le hp0 hp1 six_circuit_orientation_sum
      (by change (2 : ℝ) ^ 5 * columnMass (1 / 2) (circuit 6 0) = 10
          rw [six_circuit_mass_half]
          norm_num)
  · exact mul_le_mul_of_nonneg_left (partitionTheta_power_sum_half_le hp0 hp1) (by norm_num)

end

end NearFair
