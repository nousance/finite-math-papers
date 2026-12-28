module

public import Review.NearFair.Structured
public import Review.Tikhomirov.Consequences.Columns
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Exact masses of the circuit and theta column patterns

The finite events are specified by actual integer linear equations in signs.
The single-column formulas combine with `prob_columnEvent` to give the
matrix-label probabilities for every number of columns.
-/

namespace NearFair

open Finset Tikhomirov

noncomputable section

/-- Head/tail coordinates for the Boolean cube. -/
def consEquiv (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun x := Fin.cons x.1 x.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv x := by cases x; rfl
  right_inv x := by
    funext i
    cases i using Fin.cases <;> rfl

theorem bernVec_cons (p : ℝ) (n : ℕ) (b : Bool) (x : Fin n → Bool) :
    bernVec p (Fin (n + 1)) (Fin.cons b x) = bern p b * bernVec p (Fin n) x := by
  simp [bernVec, piW, Fin.prod_univ_succ]

theorem columnMass_succ (p : ℝ) (n : ℕ) (P : (Fin (n + 1) → Bool) → Prop) :
    columnMass p P =
      (1 - p) * columnMass p (fun x => P (Fin.cons false x)) +
      p * columnMass p (fun x => P (Fin.cons true x)) := by
  unfold columnMass prob
  rw [← (consEquiv n).sum_comp
    (fun x => bernVec p (Fin (n + 1)) x * ind (P x)), Fintype.sum_prod_type]
  simp only [consEquiv, Equiv.coe_fn_mk, bernVec_cons]
  simp only [mul_assoc, ← mul_sum]
  simp [bern, add_comm]

theorem columnMass_zero (p : ℝ) (P : (Fin 0 → Bool) → Prop) :
    columnMass p P = ind (P (fun i => Fin.elim0 i)) := by
  simp [columnMass, prob, bernVec, piW]
  congr 1

/-- The real probability as a sum over the actual satisfying cube patterns. -/
theorem columnMass_eq_sum_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (P : (ι → Bool) → Prop) [DecidablePred P] :
    columnMass p P = ∑ x ∈ (univ : Finset (ι → Bool)).filter P, bernVec p ι x := by
  classical
  simp [columnMass, prob, ind, sum_filter]

/-- Under the fair law each allowed pattern has the same weight. -/
theorem columnMass_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (ι → Bool) → Prop) [DecidablePred P] :
    columnMass (1 / 2) P =
      ((univ : Finset (ι → Bool)).filter P).card * (1 / 2 : ℝ) ^ Fintype.card ι := by
  classical
  rw [columnMass_eq_sum_filter]
  simp_rw [Tikhomirov.Consequences.bernVec_half]
  simp

/-- Each pattern has mass at most `h^m` if both atoms are at most `h`. -/
theorem bernVec_le_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h)
    (x : ι → Bool) : bernVec p ι x ≤ h ^ Fintype.card ι := by
  calc bernVec p ι x = ∏ i, bern p (x i) := rfl
    _ ≤ ∏ _ : ι, h := by
      apply prod_le_prod₀
      · intro i _
        exact bern_nonneg hp0 hp1 (x i)
      · intro i _
        cases x i <;> simp [bern, hph, hqh]
    _ = h ^ Fintype.card ι := by simp

/-- A biased cube mass is at most its cardinality times the largest-atom
bound. This is the finite transfer used after the circuit classifications. -/
theorem columnMass_le_card_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h)
    (P : (ι → Bool) → Prop) [DecidablePred P] :
    columnMass p P ≤
      ((univ : Finset (ι → Bool)).filter P).card * h ^ Fintype.card ι := by
  classical
  rw [columnMass_eq_sum_filter]
  calc (∑ x ∈ (univ : Finset (ι → Bool)).filter P, bernVec p ι x) ≤
        ∑ _x ∈ (univ : Finset (ι → Bool)).filter P, h ^ Fintype.card ι :=
      sum_le_sum fun x _ => bernVec_le_pow hp0 hp1 hph hqh x
    _ = _ := by simp

def signInt (b : Bool) : ℤ := if b then 1 else -1

/-- A balanced circuit, with the first `j` coefficients negated. -/
def circuit (m j : ℕ) (x : Fin m → Bool) : Prop :=
  (∑ i, (if i.val < j then -1 else 1 : ℤ) * signInt (x i)) = 0

/-- The canonical theta event: three pair sums are equal. -/
def theta (x : Fin 6 → Bool) : Prop :=
  signInt (x 0) + signInt (x ((0 : Fin 5).succ)) =
      signInt (x ((0 : Fin 4).succ.succ)) + signInt (x ((0 : Fin 3).succ.succ.succ)) ∧
    signInt (x 0) + signInt (x ((0 : Fin 5).succ)) =
      signInt (x ((0 : Fin 2).succ.succ.succ.succ)) +
        signInt (x ((0 : Fin 1).succ.succ.succ.succ.succ))

instance circuitDecidable (m j : ℕ) : DecidablePred (circuit m j) :=
  fun x => inferInstanceAs (Decidable ((∑ i, (if i.val < j then -1 else 1 : ℤ) * signInt (x i)) = 0))

instance thetaDecidable : DecidablePred theta :=
  fun x => inferInstanceAs (Decidable
    (signInt (x 0) + signInt (x 1) = signInt (x 2) + signInt (x 3) ∧
      signInt (x 0) + signInt (x 1) = signInt (x 4) + signInt (x 5)))

theorem four_circuit_count : ((univ : Finset (Fin 4 → Bool)).filter (circuit 4 0)).card = 6 := by
  decide

theorem six_circuit_count : ((univ : Finset (Fin 6 → Bool)).filter (circuit 6 0)).card = 20 := by
  decide

theorem theta_count : ((univ : Finset (Fin 6 → Bool)).filter theta).card = 10 := by
  decide

theorem four_circuit_mass_half : columnMass (1 / 2) (circuit 4 0) = 3 / 8 := by
  rw [columnMass_half, four_circuit_count]
  norm_num

theorem six_circuit_mass_half : columnMass (1 / 2) (circuit 6 0) = 5 / 16 := by
  rw [columnMass_half, six_circuit_count]
  norm_num

theorem theta_mass_half : columnMass (1 / 2) theta = 5 / 32 := by
  rw [columnMass_half, theta_count]
  norm_num

theorem four_circuit_mass_zero (p : ℝ) :
    columnMass p (circuit 4 0) = 6 * p ^ 2 * (1 - p) ^ 2 := by
  simp only [columnMass_succ, columnMass_zero]
  norm_num [circuit, signInt, ind, Fin.sum_univ_succ]
  ring

theorem four_circuit_mass_one (p : ℝ) :
    columnMass p (circuit 4 1) = 3 * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2) := by
  simp only [columnMass_succ, columnMass_zero]
  norm_num [circuit, signInt, ind, Fin.sum_univ_succ]
  ring

theorem four_circuit_mass_two (p : ℝ) :
    columnMass p (circuit 4 2) = p ^ 4 + (1 - p) ^ 4 + 4 * p ^ 2 * (1 - p) ^ 2 := by
  simp only [columnMass_succ, columnMass_zero]
  norm_num [circuit, signInt, ind, Fin.sum_univ_succ]
  ring

theorem six_circuit_mass_zero (p : ℝ) :
    columnMass p (circuit 6 0) = 20 * p ^ 3 * (1 - p) ^ 3 := by
  simp only [columnMass_succ, columnMass_zero]
  norm_num [circuit, signInt, ind, Fin.sum_univ_succ]
  ring

theorem six_circuit_mass_one (p : ℝ) :
    columnMass p (circuit 6 1) = 10 * p ^ 2 * (1 - p) ^ 2 * (p ^ 2 + (1 - p) ^ 2) := by
  simp only [columnMass_succ, columnMass_zero]
  norm_num [circuit, signInt, ind, Fin.sum_univ_succ]
  ring

theorem six_circuit_mass_two (p : ℝ) :
    columnMass p (circuit 6 2) =
      4 * p * (1 - p) * (p ^ 4 + (1 - p) ^ 4) + 12 * p ^ 3 * (1 - p) ^ 3 := by
  simp only [columnMass_succ, columnMass_zero]
  norm_num [circuit, signInt, ind, Fin.sum_univ_succ]
  ring

theorem six_circuit_mass_three (p : ℝ) :
    columnMass p (circuit 6 3) =
      p ^ 6 + (1 - p) ^ 6 + 9 * p ^ 2 * (1 - p) ^ 2 * (p ^ 2 + (1 - p) ^ 2) := by
  simp only [columnMass_succ, columnMass_zero]
  norm_num [circuit, signInt, ind, Fin.sum_univ_succ]
  ring

theorem theta_mass (p : ℝ) :
    columnMass p theta = (2 * p * (1 - p)) ^ 3 + p ^ 6 + (1 - p) ^ 6 := by
  have hfalse : columnMass p (fun x : Fin 5 → Bool => theta (Fin.cons false x)) =
      (1 - p) ^ 5 + 4 * p ^ 3 * (1 - p) ^ 2 := by
    simp only [columnMass_succ, columnMass_zero]
    simp only [theta, Fin.cons_succ, Fin.cons_zero]
    norm_num [signInt, ind]
    ring
  have htrue : columnMass p (fun x : Fin 5 → Bool => theta (Fin.cons true x)) =
      p ^ 5 + 4 * p ^ 2 * (1 - p) ^ 3 := by
    simp only [columnMass_succ, columnMass_zero]
    simp only [theta, Fin.cons_succ, Fin.cons_zero]
    norm_num [signInt, ind]
    ring
  rw [columnMass_succ, hfalse, htrue]
  ring

/-- A specified circuit in an arbitrary number of columns. -/
theorem four_circuit_matrix_probability (p : ℝ) (n : ℕ) :
    prob (bernMat p (Fin 4) (Fin n)) (columnEvent (circuit 4 0)) =
      (6 * p ^ 2 * (1 - p) ^ 2) ^ n := by
  rw [prob_columnEvent, four_circuit_mass_zero]
  simp

theorem six_circuit_matrix_probability (p : ℝ) (n : ℕ) :
    prob (bernMat p (Fin 6) (Fin n)) (columnEvent (circuit 6 0)) =
      (20 * p ^ 3 * (1 - p) ^ 3) ^ n := by
  rw [prob_columnEvent, six_circuit_mass_zero]
  simp

theorem theta_matrix_probability (p : ℝ) (n : ℕ) :
    prob (bernMat p (Fin 6) (Fin n)) (columnEvent theta) =
      ((2 * p * (1 - p)) ^ 3 + p ^ 6 + (1 - p) ^ 6) ^ n := by
  rw [prob_columnEvent, theta_mass]
  simp

end

end NearFair
