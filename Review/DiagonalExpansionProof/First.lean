module

public import Review.DiagonalExpansionProof.Terms

@[expose] public section

/-! # The first correction as a derivative

R_1 = -¾ Σ B_ii^2 + ⅓ Σ B_ij^3 + ½ Σ B_ii B_ij B_jj, and ½ Σ lead_i = -½ tr B + z dR_1/dz. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset
open Finsupp (single single_add)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The first correction. -/
def R1 (Q : Matrix V V ℝ) : PowerSeries ℝ :=
  (-(3 / 4) : ℝ) • ∑ i, B Q i i * B Q i i + (1 / 3 : ℝ) • ∑ i, ∑ j, B Q i j * B Q i j * B Q i j +
    (1 / 2 : ℝ) • ∑ i, ∑ j, B Q i i * B Q i j * B Q j j

/-- B^2. -/
def P (Q : Matrix V V ℝ) (i j : V) : PowerSeries ℝ := ∑ k, B Q i k * B Q k j

variable {Q : Matrix V V ℝ}

theorem DB (i j : V) : D (B Q i j) = B Q i j - P Q i j := D_B Q i j

section
variable (hQ : ∀ i j, Q i j = Q j i)
include hQ

theorem P_col (j k : V) : ∑ i, B Q i j * B Q i k = P Q j k :=
  sum_congr rfl fun i _ => by rw [B_symm Q hQ i j]

theorem DR1 : D (R1 Q) = (-(3 / 2) : ℝ) • ∑ i, B Q i i * (B Q i i - P Q i i) +
    ∑ i, ∑ j, B Q i j * B Q i j * (B Q i j - P Q i j) + ∑ i, (B Q i i - P Q i i) * b1 Q i +
    (1 / 2 : ℝ) • ∑ i, ∑ j, B Q i i * (B Q i j - P Q i j) * B Q j j := by
  have h1 : D (∑ i, B Q i i * B Q i i) = (2 : ℝ) • ∑ i, B Q i i * (B Q i i - P Q i i) := by
    rw [D_sum, smul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [D_mul, DB, two_smul]; ring
  have h2 : D (∑ i, ∑ j, B Q i j * B Q i j * B Q i j) = (3 : ℝ) • ∑ i, ∑ j, B Q i j * B Q i j * (B Q i j - P Q i j) := by
    rw [D_sum, smul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [D_sum, smul_sum]; refine sum_congr rfl fun j _ => ?_
    rw [D_mul, D_mul, DB, show ∀ x : PowerSeries ℝ, (3 : ℝ) • x = x + x + x by intro x; module]; ring
  have h3 : D (∑ i, ∑ j, B Q i i * B Q i j * B Q j j) = (2 : ℝ) • ∑ i, (B Q i i - P Q i i) * b1 Q i +
      ∑ i, ∑ j, B Q i i * (B Q i j - P Q i j) * B Q j j := by
    have e1 : ∑ i, (B Q i i - P Q i i) * b1 Q i = ∑ i, ∑ j, (B Q i i - P Q i i) * B Q i j * B Q j j :=
      sum_congr rfl fun i _ => by rw [b1, mul_sum]; exact sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, (B Q i i - P Q i i) * b1 Q i = ∑ i, ∑ j, B Q i i * B Q i j * (B Q j j - P Q j j) := by
      rw [e1, sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [B_symm Q hQ j i]; ring
    rw [two_smul]
    nth_rw 1 [e1]
    rw [e2, D_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [D_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [D_mul, D_mul, DB, DB, DB]; ring
  rw [R1, D_add, D_add, D_smul, D_smul, D_smul, h1, h2, h3]
  module

/-- ½ Σ lead_i = -½ tr B + z dR_1/dz. -/
theorem lead_sum : (1 / 2 : ℝ) • ∑ i, lead Q i = (-(1 / 2) : ℝ) • ∑ i, B Q i i + D (R1 Q) := by
  set s1 := ∑ i, B Q i i * B Q i i with hs1
  set s2 := ∑ i, B Q i i * P Q i i with hs2
  set s3 := ∑ i, ∑ j, B Q i j * B Q i j * B Q i j with hs3
  set s4 := ∑ i, ∑ j, B Q i j * B Q i j * P Q i j with hs4
  set s5 := ∑ i, B Q i i * b1 Q i with hs5
  set s6 := ∑ i, P Q i i * b1 Q i with hs6
  set s7 := ∑ i, ∑ j, B Q i i * P Q i j * B Q j j with hs7
  have two : ∀ x : PowerSeries ℝ, 2 * x = (2 : ℝ) • x := fun x => by rw [two_smul]; ring
  have three : ∀ x : PowerSeries ℝ, 3 * x = (3 : ℝ) • x := fun x => by
    rw [show (3 : ℝ) • x = x + x + x by module]; ring
  have h5 : ∑ i, ∑ j, B Q i i * B Q i j * B Q j j = s5 :=
    sum_congr rfl fun i _ => by rw [b1, mul_sum]; exact sum_congr rfl fun j _ => by ring
  have hD : D (R1 Q) = (-(3 / 2) : ℝ) • (s1 - s2) + (s3 - s4) + (s5 - s6) + (1 / 2 : ℝ) • (s5 - s7) := by
    rw [DR1 hQ, ← h5]
    simp only [mul_sub, sub_mul, sum_sub_distrib, hs1, hs2, hs3, hs4, hs6, hs7]
    congr 2
    congr 1
    rw [h5]
  have f1 : ∑ i, ∑ j, B Q i j * (2 * (B Q i j * b1 Q j)) = 2 * s6 := by
    rw [sum_comm, hs6, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← P_col hQ, sum_mul, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have f2 : ∀ c : V → V → PowerSeries ℝ, ∑ i, ∑ j, B Q i j * ∑ k, B Q i k * c j k = ∑ j, ∑ k, P Q j k * c j k := by
    intro c
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← P_col hQ, sum_mul]; exact sum_congr rfl fun i _ => by ring
  have f3 : ∑ j, ∑ k, P Q j k * (B Q j j * B Q k k + 2 * (B Q j k * B Q j k)) = s7 + 2 * s4 := by
    rw [hs7, hs4, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  have f4 : ∑ i, ∑ j, B Q i j * (3 * (B Q i j * B Q j j)) = 3 * s2 := by
    rw [sum_comm, hs2, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← P_col hQ, mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have f5 : ∑ i, ∑ j, B Q i j * (B Q i i * B Q j j + 2 * (B Q i j * B Q i j)) = s5 + 2 * s3 := by
    rw [← h5, hs3, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hl : ∑ i, lead Q i = -∑ i, B Q i i - 2 * s6 - (s7 + 2 * s4) + 3 * s2 + 2 * s5 + (s5 + 2 * s3) - 3 * s1 := by
    rw [← f1, ← f3, ← f4, ← f5, ← f2 (fun j k => B Q j j * B Q k k + 2 * (B Q j k * B Q j k)), hs5, hs1]
    simp only [lead, t4, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, mul_add, mul_sub, mul_sum]
    ring
  rw [hl, hD]
  simp only [two, three]
  module

end

section
variable {K : ℕ} {l C N : ℝ} {κ : V → ℝ} (H : Pre Q K l C N κ)
include H

theorem P_ent (i j : V) : nrm K l (P Q i j) ≤ C ^ 2 * κ i / N := by
  have := H.N0; have := H.C0
  refine (nrm_sum H.l0 _ _).trans ?_
  calc _ ≤ ∑ k, nrm K l (B Q i k) * (C / N) := sum_le_sum fun k _ =>
        (nrm_mul H.l0 _ _).trans (mul_le_mul_of_nonneg_left (H.ent k j) (nrm_nonneg H.l0 _))
    _ ≤ C * κ i * (C / N) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (H.sum i) (by positivity)
    _ = _ := by ring

theorem P_row (i : V) : ∑ j, nrm K l (P Q i j) ≤ C ^ 2 * κ i := by
  have := H.C0
  have h1 : ∀ j ∈ univ, nrm K l (P Q i j) ≤ ∑ k, nrm K l (B Q i k) * nrm K l (B Q k j) := fun j _ =>
    (nrm_sum H.l0 _ _).trans (sum_le_sum fun k _ => nrm_mul H.l0 _ _)
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  calc _ = ∑ k, nrm K l (B Q i k) * ∑ j, nrm K l (B Q k j) := sum_congr rfl fun k _ => (mul_sum _ _ _).symm
    _ ≤ ∑ k, nrm K l (B Q i k) * C := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        ((H.sum k).trans (by nlinarith [H.κ1 k])) (nrm_nonneg H.l0 _)
    _ ≤ C * κ i * C := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (H.sum i) H.C0.le
    _ = _ := by ring

theorem b1_le (i : V) : nrm K l (b1 Q i) ≤ C ^ 2 / N := by
  have := H.N0; have hC := H.C0
  have h := P_ent H i i
  refine (nrm_sum H.l0 _ _).trans ?_
  calc _ ≤ ∑ k, nrm K l (B Q i k) * (C / N) := sum_le_sum fun k _ =>
        (nrm_mul H.l0 _ _).trans (mul_le_mul_of_nonneg_left (H.ent k k) (nrm_nonneg H.l0 _))
    _ ≤ C * κ i * (C / N) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (H.sum i) (by positivity)
    _ ≤ C * 1 * (C / N) := by have := H.κ1 i; gcongr
    _ = _ := by ring

theorem DR1_le : nrm K l (D (R1 Q)) ≤ 9 * C ^ 4 * (∑ i, κ i) / N ^ 2 := by
  have hN := H.N0; have hC := H.C0; have hC1 := H.C1; have h0 := H.l0
  have p1 : C ≤ C ^ 2 := by nlinarith
  have p2 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ hC1 (by norm_num)
  have dent : ∀ i j, nrm K l (B Q i j - P Q i j) ≤ 2 * C ^ 2 / N := by
    intro i j
    refine (nrm_sub h0 _ _).trans ((add_le_add (H.ent i j) (P_ent H i j)).trans ?_)
    have h1 : C / N ≤ C ^ 2 / N := by gcongr
    have h2 : C ^ 2 * κ i / N ≤ C ^ 2 / N := by have := H.κ1 i; gcongr; nlinarith
    calc _ ≤ C ^ 2 / N + C ^ 2 / N := add_le_add h1 h2
      _ = _ := by ring
  have ddia : ∀ i, nrm K l (B Q i i - P Q i i) ≤ 2 * C ^ 2 * κ i / N := by
    intro i
    refine (nrm_sub h0 _ _).trans ((add_le_add (H.dia i) (P_ent H i i)).trans ?_)
    have h1 : C * κ i / N ≤ C ^ 2 * κ i / N := by have := H.κ0 i; gcongr
    calc _ ≤ C ^ 2 * κ i / N + C ^ 2 * κ i / N := add_le_add h1 le_rfl
      _ = _ := by ring
  have drow : ∀ i, ∑ j, nrm K l (B Q i j - P Q i j) ≤ 2 * C ^ 2 * κ i := by
    intro i
    refine (sum_le_sum fun j _ => nrm_sub h0 _ _).trans ?_
    rw [sum_add_distrib]
    refine (add_le_add (H.sum i) (P_row H i)).trans ?_
    have := H.κ0 i
    nlinarith
  have t1 : nrm K l (∑ i, B Q i i * (B Q i i - P Q i i)) ≤ ∑ i, κ i * (2 * C ^ 4 / N ^ 2) := by
    refine (nrm_sum h0 _ _).trans (sum_le_sum fun i _ => ?_)
    refine (nrm_mul h0 _ _).trans ((mul_le_mul (H.dia i) (dent i i) (nrm_nonneg h0 _) (by have := H.κ0 i; positivity)).trans ?_)
    have := H.κ0 i
    calc _ = κ i * (2 * C ^ 3 / N ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  have t2 : nrm K l (∑ i, ∑ j, B Q i j * B Q i j * (B Q i j - P Q i j)) ≤ ∑ i, κ i * (2 * C ^ 4 / N ^ 2) := by
    refine (nrm_sum h0 _ _).trans (sum_le_sum fun i _ => ?_)
    refine (nrm_sum h0 _ _).trans ?_
    calc _ ≤ ∑ j, nrm K l (B Q i j) * (C / N * (2 * C ^ 2 / N)) := sum_le_sum fun j _ => by
          rw [mul_assoc]
          exact (nrm_mul h0 _ _).trans (mul_le_mul_of_nonneg_left ((nrm_mul h0 _ _).trans
            (mul_le_mul (H.ent i j) (dent i j) (nrm_nonneg h0 _) (by positivity))) (nrm_nonneg h0 _))
      _ ≤ C * κ i * (C / N * (2 * C ^ 2 / N)) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (H.sum i) (by positivity)
      _ = _ := by field_simp
  have t3 : nrm K l (∑ i, (B Q i i - P Q i i) * b1 Q i) ≤ ∑ i, κ i * (2 * C ^ 4 / N ^ 2) := by
    refine (nrm_sum h0 _ _).trans (sum_le_sum fun i _ => ?_)
    refine (nrm_mul h0 _ _).trans ((mul_le_mul (ddia i) (b1_le H i) (nrm_nonneg h0 _) (by have := H.κ0 i; positivity)).trans ?_)
    exact le_of_eq (by field_simp)
  have t4 : nrm K l (∑ i, ∑ j, B Q i i * (B Q i j - P Q i j) * B Q j j) ≤ ∑ i, κ i * (2 * C ^ 4 / N ^ 2) := by
    refine (nrm_sum h0 _ _).trans (sum_le_sum fun i _ => ?_)
    refine (nrm_sum h0 _ _).trans ?_
    have := H.κ0 i
    calc _ ≤ ∑ j, nrm K l (B Q i j - P Q i j) * (C / N * (C / N)) := sum_le_sum fun j _ => by
          rw [show B Q i i * (B Q i j - P Q i j) * B Q j j = (B Q i j - P Q i j) * (B Q i i * B Q j j) by ring]
          exact (nrm_mul h0 _ _).trans (mul_le_mul_of_nonneg_left ((nrm_mul h0 _ _).trans
            (mul_le_mul (H.ent i i) (H.ent j j) (nrm_nonneg h0 _) (by positivity))) (nrm_nonneg h0 _))
      _ ≤ 2 * C ^ 2 * κ i * (C / N * (C / N)) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (drow i) (by positivity)
      _ = _ := by field_simp
  rw [DR1 H.sym]
  refine (nadd2 h0 (nadd2 h0 (nadd2 h0 (le_of_eq (nrm_smul _ _)) t2) t3) (le_of_eq (nrm_smul _ _))).trans ?_
  rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [← sum_mul] at t1 t2 t3 t4
  calc _ ≤ 3 / 2 * ((∑ i, κ i) * (2 * C ^ 4 / N ^ 2)) + (∑ i, κ i) * (2 * C ^ 4 / N ^ 2) + (∑ i, κ i) * (2 * C ^ 4 / N ^ 2) +
        1 / 2 * ((∑ i, κ i) * (2 * C ^ 4 / N ^ 2)) := by rw [← sum_mul]; linarith
    _ = 8 * C ^ 4 * (∑ i, κ i) / N ^ 2 := by ring
    _ ≤ _ := by
      have : 0 ≤ ∑ i, κ i := sum_nonneg fun i _ => H.κ0 i
      gcongr; norm_num

theorem coeff_zero_B (i j : V) : PowerSeries.coeff 0 (B Q i j) = 0 := by simp [B]

theorem coeff_zero_R1 : PowerSeries.coeff 0 (R1 Q) = 0 := by
  have := coeff_zero_B H
  simp only [PowerSeries.coeff_zero_eq_constantCoeff] at this ⊢
  simp [R1, this, PowerSeries.constantCoeff_smul]

end
end DiagonalExpansion
