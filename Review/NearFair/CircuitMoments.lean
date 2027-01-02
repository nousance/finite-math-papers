module

public import Review.NearFair.SecondUnion
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Bias-uniform lower bounds for the second first moment

For every fixed unsigned pair and four-circuit support, exactly three of
the sixteen sign orientations hold in each column. Convexity therefore
minimizes their matrix first moment at the fair law.
-/

namespace NearFair

open Finset Matrix Tikhomirov

noncomputable section

instance orientedCircuitDecidable (r : ℕ) (σ : Fin r → Bool) (x : Fin (r + 1) → Bool) :
    Decidable (orientedCircuit r σ x) :=
  inferInstanceAs (Decidable (circuit (r + 1) 0
    (fun i => xor (Fin.cons (α := fun _ : Fin (r + 1) => Bool) false σ i) (x i))))

theorem four_circuit_orientation_count (x : Fin 4 → Bool) :
    ((univ : Finset (Fin 3 → Bool)).filter (fun σ => orientedCircuit 3 σ x)).card = 3 := by
  have h : ∀ y : Fin 4 → Bool,
      ((univ : Finset (Fin 3 → Bool)).filter (fun σ => orientedCircuit 3 σ y)).card = 3 := by
    decide
  exact h x

theorem four_circuit_orientation_sum (x : Fin 4 → Bool) :
    (∑ σ : Fin 3 → Bool, ind (orientedCircuit 3 σ x)) = 3 := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (four_circuit_orientation_count x)
  calc
    (∑ σ : Fin 3 → Bool, ind (orientedCircuit 3 σ x)) =
        ∑ σ : Fin 3 → Bool, if orientedCircuit 3 σ x then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro σ _
      by_cases hσ : orientedCircuit 3 σ x <;> simp [ind, hσ]
    _ =
        (((univ : Finset (Fin 3 → Bool)).filter (fun σ => orientedCircuit 3 σ x)).card : ℝ) := by
      rw [Finset.sum_boole]
    _ = 3 := h

theorem copy_circuit_orientation_sum (x y : Bool) (z : Fin 4 → Bool) :
    (∑ a : Bool, ∑ σ : Fin 3 → Bool, ind (y = xor a x ∧ orientedCircuit 3 σ z)) = 3 := by
  classical
  have he (a : Bool) : (∑ σ : Fin 3 → Bool, ind (y = xor a x ∧ orientedCircuit 3 σ z)) =
      if y = xor a x then 3 else 0 := by
    by_cases ha : y = xor a x
    · simpa only [ha, true_and, ite_true] using four_circuit_orientation_sum z
    · simp only [ha, false_and, ind, ite_false, sum_const_zero]
  simp_rw [he]
  cases x <;> cases y <;> norm_num

theorem copyCircuit_mass_orientation_sum {n : ℕ} (p : ℝ)
    (s : RowSupport n 2) (B : CircuitSupport s 4) :
    (∑ a : Bool, ∑ σ : Fin 3 → Bool, columnMass p (copyCircuitPattern ⟨s, a, B, σ⟩)) = 3 := by
  classical
  have he := Fintype.sum_prod_type (fun l : Bool × (Fin 3 → Bool) =>
    columnMass p (copyCircuitPattern ⟨s, l.1, B, l.2⟩))
  rw [← he]
  simp only [columnMass, prob]
  rw [sum_comm]
  simp_rw [← mul_sum, Fintype.sum_prod_type]
  simp only [copyCircuitPattern]
  simp_rw [copy_circuit_orientation_sum]
  rw [← sum_mul, Reduction.sum_bernVec, one_mul]

theorem orientation_power_sum_lower {Λ : Type*} [Fintype Λ]
    (m : Λ → ℝ) (hm : ∀ l, 0 ≤ m l) (A : ℝ)
    (hs : (∑ l, m l) = (Fintype.card Λ : ℝ) * A) (n : ℕ) :
    (Fintype.card Λ : ℝ) * A ^ n ≤ ∑ l, m l ^ n := by
  classical
  cases n with
  | zero => simp
  | succ n =>
      by_cases hc : Fintype.card Λ = 0
      · have := Fintype.card_eq_zero_iff.mp hc
        simp
      · have hcpos : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Nat.pos_of_ne_zero hc
        have h := pow_sum_div_card_le_sum_pow (s := (univ : Finset Λ))
          (f := m) (fun i _ => hm i) n
        simp only [card_univ, hs, mul_pow] at h
        have he : ((Fintype.card Λ : ℝ) ^ (n + 1) * A ^ (n + 1)) /
            (Fintype.card Λ : ℝ) ^ n =
            (Fintype.card Λ : ℝ) * A ^ (n + 1) := by
          field_simp [ne_of_gt hcpos]
          ring
        rwa [he] at h

theorem copyCircuit_orientation_power_lower {n c : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : RowSupport n 2) (B : CircuitSupport s 4) :
    16 * (3 / 16 : ℝ) ^ c ≤
      ∑ a : Bool, ∑ σ : Fin 3 → Bool, columnMass p (copyCircuitPattern ⟨s, a, B, σ⟩) ^ c := by
  classical
  have h := orientation_power_sum_lower
    (fun l : Bool × (Fin 3 → Bool) => columnMass p (copyCircuitPattern ⟨s, l.1, B, l.2⟩))
    (fun l => prob_nonneg (isLaw_bernVec hp0 hp1 (Fin n)).nonneg _) (3 / 16)
    (by rw [Fintype.sum_prod_type, copyCircuit_mass_orientation_sum]; norm_num) c
  norm_num [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    Fintype.sum_prod_type] at h
  simpa only [Fintype.sum_bool] using h

theorem copyCircuitFirstMoment_half_le {n c : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    copyCircuitFirstMoment n 3 c ≤ copyCircuitFirstMomentAt p n 3 c := by
  classical
  have hbig : (∑ s : RowSupport n 2, ∑ B : CircuitSupport s 4, 16 * (3 / 16 : ℝ) ^ c) ≤
      ∑ s : RowSupport n 2, ∑ B : CircuitSupport s 4,
        ∑ a : Bool, ∑ σ : Fin 3 → Bool, columnMass p (copyCircuitPattern ⟨s, a, B, σ⟩) ^ c := by
    apply sum_le_sum
    intro s _
    exact sum_le_sum (fun B _ => copyCircuit_orientation_power_lower hp0 hp1 s B)
  have he : copyCircuitFirstMomentAt p n 3 c =
      ∑ s : RowSupport n 2, ∑ B : CircuitSupport s 4,
        ∑ a : Bool, ∑ σ : Fin 3 → Bool, columnMass p (copyCircuitPattern ⟨s, a, B, σ⟩) ^ c := by
    unfold copyCircuitFirstMomentAt
    simp_rw [prob_columnEvent]
    simp only [Fintype.card_fin, Fintype.sum_sigma, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro s _
    exact sum_comm
  rw [he]
  apply le_trans ?_ hbig
  rw [copyCircuitFirstMoment_eq, four_circuit_mass_half]
  simp only [sum_const, card_univ, card_circuitSupport, card_rowSupport, nsmul_eq_mul]
  norm_num
  ring_nf
  rfl

/-- The full second first moment is minimized by the fair law. This
includes the attached five-row family as well as disjoint six-row labels. -/
theorem secondSquareFirstMoment_half_le {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    secondSquareFirstMoment (1 / 2) n ≤ secondSquareFirstMoment p n :=
  mul_le_mul_of_nonneg_left (copyCircuitFirstMoment_half_le hp0 hp1) (by norm_num)

theorem secondSquareFirstMoment_lower {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (480 * (n.choose 6 : ℝ) + 320 * n.choose 5) * (3 / 16 : ℝ) ^ n ≤
      secondSquareFirstMoment p n := by
  rw [← secondSquareFirstMoment_half]
  exact secondSquareFirstMoment_half_le hp0 hp1

theorem secondSquareFirstMoment_lower_base {n : ℕ} (hn : 5 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    320 * (3 / 16 : ℝ) ^ n ≤ secondSquareFirstMoment p n := by
  have hc : (1 : ℝ) ≤ n.choose 5 := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hn)))
  have h0 : (0 : ℝ) ≤ n.choose 6 := Nat.cast_nonneg _
  have hpoly : (320 : ℝ) ≤ 480 * (n.choose 6 : ℝ) + 320 * n.choose 5 := by linarith
  exact (mul_le_mul_of_nonneg_right hpoly (by positivity)).trans
    (secondSquareFirstMoment_lower hp0 hp1)

theorem secondSquareFirstMoment_pos {n : ℕ} (hn : 5 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 < secondSquareFirstMoment p n :=
  lt_of_lt_of_le (by positivity) (secondSquareFirstMoment_lower_base hn hp0 hp1)

end

end NearFair
