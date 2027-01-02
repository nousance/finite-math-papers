module

public import Review.DiagonalExpansionProof.Norm
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

/-! # The hierarchy

M_α = L(w^α Π) and U_{α,j} = L(w^α Π_j) with Π = ∏ (1 + w_i) and Π_j the product without j. When Q has zero row sums,
M_{α+i} = Σ_j B_ij (α_j M_{α-j} + U_{α+2j,j}) with B = zQ (1 + zQ)^(-1). -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset MvPolynomial
open Finsupp (single single_add)

variable {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ)

/-- w^α. -/
def mon (a : V →₀ ℕ) : MvPolynomial V ℝ := monomial a 1

/-- The product of 1 + w_i without j. -/
def Pj (j : V) : MvPolynomial V ℝ := ∏ i ∈ univ.erase j, (1 + X i)

/-- The product of 1 + w_i. -/
def P1 : MvPolynomial V ℝ := ∏ i, (1 + X i)

theorem P1_eq (j : V) : P1 = Pj j + X j * Pj j := by
  rw [P1, Pj, ← mul_prod_erase univ _ (mem_univ j)]; ring

theorem pd_Pj (j : V) : pderiv j (Pj j) = 0 := by
  have : ∀ s : Finset V, j ∉ s → pderiv j (∏ i ∈ s, (1 + X i : MvPolynomial V ℝ)) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro h
      rw [prod_insert ha, Derivation.leibniz, ih (fun h' => h (mem_insert_of_mem h')), map_add, pderiv_one,
        pderiv_X_of_ne (fun e => h (by rw [← e]; exact mem_insert_self _ _))]
      simp
  exact this _ (notMem_erase _ _)

theorem pd_P1 (j : V) : pderiv j (P1 : MvPolynomial V ℝ) = Pj j := by
  rw [P1_eq j, map_add, Derivation.leibniz, pd_Pj, pderiv_X_self]; simp

theorem mon_add (a : V →₀ ℕ) (i : V) : mon (a + single i 1) = X i * mon a := by
  rw [mon, mon, X, monomial_mul, add_comm]; simp

theorem pd_mon (a : V →₀ ℕ) (j : V) : pderiv j (mon a) = (a j : ℝ) • mon (a - single j 1) := by
  rw [mon, mon, pderiv_monomial, MvPolynomial.smul_monomial]; simp

/-- M_α. -/
def M (a : V →₀ ℕ) : PowerSeries ℝ := L Q (mon a * P1)

/-- U_{α,j}. -/
def U (a : V →₀ ℕ) (j : V) : PowerSeries ℝ := L Q (mon a * Pj j)

theorem U_eq (a : V →₀ ℕ) (j : V) : U Q a j = M Q a - U Q (a + single j 1) j := by
  rw [U, U, M, eq_sub_iff_add_eq, ← L_add, mon_add, P1_eq j]
  congr 1; ring

theorem U_eq2 (a : V →₀ ℕ) (j : V) : U Q a j = M Q a - M Q (a + single j 1) + U Q (a + single j 2) j := by
  rw [U_eq, U_eq Q (a + single j 1), add_assoc, ← single_add]; ring

theorem stein_M (hQ : ∀ i j, Q i j = Q j i) (a : V →₀ ℕ) (i : V) :
    M Q (a + single i 1) = PowerSeries.X * ∑ j, Q i j • ((a j : ℝ) • M Q (a - single j 1) + U Q a j) := by
  rw [M, mon_add, mul_assoc, stein Q hQ]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, pd_mon, pd_P1, L_add, add_comm, M, U]
  congr 2
  · rw [smul_eq_mul, mul_comm, smul_mul_assoc, L_smul]

theorem stein_M' (hQ : ∀ i j, Q i j = Q j i) (h0 : ∀ i, ∑ j, Q i j = 0) (a : V →₀ ℕ) (i : V) :
    M Q (a + single i 1) + PowerSeries.X * ∑ j, Q i j • M Q (a + single j 1) =
      PowerSeries.X * ∑ j, Q i j • ((a j : ℝ) • M Q (a - single j 1) + U Q (a + single j 2) j) := by
  rw [stein_M Q hQ, ← mul_add, ← sum_add_distrib]
  congr 1
  have : ∑ j, Q i j • M Q a = 0 := by rw [← sum_smul, h0, zero_smul]
  rw [← sub_eq_zero, ← sum_sub_distrib, ← this]
  refine sum_congr rfl fun j _ => ?_
  rw [U_eq2 Q a j]
  module

/-- Σ_i M_{α+i} = 0. -/
theorem sum_M (hQ : ∀ i j, Q i j = Q j i) (h0 : ∀ i, ∑ j, Q i j = 0) (a : V →₀ ℕ) : ∑ i, M Q (a + single i 1) = 0 := by
  simp only [stein_M Q hQ]
  rw [← mul_sum, sum_comm]
  have : ∀ j, ∑ i, Q i j • ((a j : ℝ) • M Q (a - single j 1) + U Q a j) = 0 := by
    intro j; rw [← sum_smul, sum_congr rfl fun i _ => hQ i j, h0, zero_smul]
  rw [sum_congr rfl fun j _ => this j]; simp

/-! ## The resolvent -/

/-- (1 + zQ)^(-1). -/
def R (i j : V) : PowerSeries ℝ := PowerSeries.mk fun l => ((-Q) ^ l) i j

/-- B = zQ (1 + zQ)^(-1). -/
def B (i j : V) : PowerSeries ℝ := PowerSeries.mk fun l => if l = 0 then 0 else -((-Q) ^ l) i j

theorem B_eq (i j : V) : B Q i j = (if i = j then 1 else 0) - R Q i j := by
  ext l
  cases l with
  | zero => by_cases h : i = j <;> simp [B, R, h, Matrix.one_apply]
  | succ l => by_cases h : i = j <;> simp [B, R, h, PowerSeries.coeff_one]

theorem R_eq (i j : V) : R Q i j + PowerSeries.X * ∑ k, Q k j • R Q i k = if i = j then 1 else 0 := by
  ext l
  cases l with
  | zero => by_cases h : i = j <;> simp [R, h, Matrix.one_apply]
  | succ l =>
    rw [map_add, PowerSeries.coeff_succ_X_mul, map_sum, R, PowerSeries.coeff_mk, pow_succ, Matrix.mul_apply]
    have : ∀ k, PowerSeries.coeff l (Q k j • R Q i k) = -(((-Q) ^ l) i k * (-Q) k j) := by
      intro k; simp [R]; ring
    rw [sum_congr rfl fun k _ => this k, sum_neg_distrib, add_neg_cancel]
    by_cases h : i = j <;> simp [h, PowerSeries.coeff_one]

/-- u + zQ u = zQ s gives u = B s. -/
theorem invert (u s : V → PowerSeries ℝ)
    (h : ∀ i, u i + PowerSeries.X * ∑ j, Q i j • u j = PowerSeries.X * ∑ j, Q i j • s j) (i : V) :
    u i = ∑ j, B Q i j * s j := by
  have key : ∀ x : V → PowerSeries ℝ, ∑ k, R Q i k * (PowerSeries.X * ∑ j, Q k j • x j) = x i - ∑ j, R Q i j * x j := by
    intro x
    have h1 : ∑ k, R Q i k * (PowerSeries.X * ∑ j, Q k j • x j) = ∑ j, (PowerSeries.X * ∑ k, Q k j • R Q i k) * x j := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      simp only [PowerSeries.smul_eq_C_mul]; ring
    rw [h1, eq_sub_iff_add_eq, ← sum_add_distrib]
    simp only [← add_mul]
    rw [sum_congr rfl fun j _ => by rw [add_comm, R_eq Q i j]]
    simp
  have h2 : ∑ k, R Q i k * (u k + PowerSeries.X * ∑ j, Q k j • u j) = u i := by
    simp only [mul_add, sum_add_distrib]
    rw [key]; ring
  rw [← h2, sum_congr rfl fun k _ => by rw [h k], key]
  simp only [B_eq, sub_mul, sum_sub_distrib]
  simp

/-- The hierarchy. -/
theorem rec_M (hQ : ∀ i j, Q i j = Q j i) (h0 : ∀ i, ∑ j, Q i j = 0) (a : V →₀ ℕ) (i : V) :
    M Q (a + single i 1) = ∑ j, B Q i j * ((a j : ℝ) • M Q (a - single j 1) + U Q (a + single j 2) j) :=
  invert Q (fun i => M Q (a + single i 1)) _ (stein_M' Q hQ h0 a) i

/-- z d/dz B = B - B^2. -/
theorem D_B (i j : V) : D (B Q i j) = B Q i j - ∑ k, B Q i k * B Q k j := by
  have h1 : ∑ k, R Q i k * R Q k j = D (R Q i j) + R Q i j := by
    ext l
    simp only [map_sum, map_add, coeff_D, PowerSeries.coeff_mul, R, PowerSeries.coeff_mk]
    rw [sum_comm]
    have : ∀ p ∈ antidiagonal l, ∑ k, ((-Q) ^ p.1) i k * ((-Q) ^ p.2) k j = ((-Q) ^ l) i j := by
      intro p hp; rw [← Matrix.mul_apply, ← pow_add, mem_antidiagonal.mp hp]
    rw [sum_congr rfl this, sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    push_cast; ring
  have h2 : D (B Q i j) = -D (R Q i j) := by
    rw [B_eq, D_sub]
    have : D (if i = j then 1 else 0 : PowerSeries ℝ) = 0 := by
      split_ifs
      · exact D_one
      · ext k; simp
    rw [this, zero_sub]
  rw [h2, eq_sub_of_add_eq h1.symm]
  have h3 : ∑ k, B Q i k * B Q k j = (if i = j then 1 else 0) - R Q i j - R Q i j + ∑ k, R Q i k * R Q k j := by
    simp only [B_eq, sub_mul, mul_sub, sum_sub_distrib]
    simp
    ring
  rw [h3, B_eq]; ring

theorem B_symm (hQ : ∀ i j, Q i j = Q j i) (i j : V) : B Q i j = B Q j i := by
  have h : Q.transpose = Q := by ext i j; exact hQ j i
  ext l
  simp only [B, PowerSeries.coeff_mk]
  have : ((-Q) ^ l).transpose = (-Q) ^ l := by rw [Matrix.transpose_pow, Matrix.transpose_neg, h]
  rw [← congrFun (congrFun this i) j]; rfl

/-! ## The order in z -/

theorem coeff_zero_of_degree (hQ : ∀ i j, Q i j = Q j i) (k : ℕ) : ∀ (a : V →₀ ℕ) (p : MvPolynomial V ℝ), 2 * k < a.degree →
    PowerSeries.coeff k (L Q (mon a * p)) = 0 := by
  induction k with
  | zero =>
    intro a p h
    have : a ≠ 0 := by rintro rfl; simp at h
    simp [mon, constantCoeff_monomial, this]
  | succ k ih =>
    intro a p h
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra hc; push Not at hc
      have : a = 0 := by ext i; simp [hc]
      rw [this] at h; simp at h
    have ha : a = (a - single i 1) + single i 1 := by
      ext j; by_cases hj : i = j
      · subst hj; simp; omega
      · simp [Finsupp.single_apply, hj]
    have hd : a.degree = (a - single i 1).degree + 1 := by
      conv_lhs => rw [ha]
      rw [map_add]; simp
    rw [ha, mon_add, mul_assoc, stein_succ Q hQ]
    generalize a - single i 1 = b at hd
    refine sum_eq_zero fun j _ => ?_
    rw [Derivation.leibniz, pd_mon, L_add, map_add, smul_eq_mul, ih _ _ (by omega), smul_eq_mul, mul_comm p, smul_mul_assoc, L_smul, map_smul]
    by_cases hj : b j = 0
    · simp [hj]
    · have : b.degree = (b - single j 1).degree + 1 := by
        have h' : b = (b - single j 1) + single j 1 := by
          ext t; by_cases ht : j = t
          · subst ht; simp; omega
          · simp [Finsupp.single_apply, ht]
        conv_lhs => rw [h']
        rw [map_add]; simp
      rw [ih _ _ (by omega)]; simp

theorem coeff_zero_M (hQ : ∀ i j, Q i j = Q j i) (k : ℕ) (a : V →₀ ℕ) (h : 2 * k < a.degree) :
    PowerSeries.coeff k (M Q a) = 0 := coeff_zero_of_degree Q hQ k a _ h

theorem coeff_zero_U (hQ : ∀ i j, Q i j = Q j i) (k : ℕ) (a : V →₀ ℕ) (j : V) (h : 2 * k < a.degree) :
    PowerSeries.coeff k (U Q a j) = 0 := coeff_zero_of_degree Q hQ k a _ h

/-- 2 z F' = Σ_i U_{i,i}. -/
theorem euler_F (hQ : ∀ i j, Q i j = Q j i) : D (M Q 0) = (1 / 2 : ℝ) • ∑ i, U Q (single i 1) i := by
  rw [M, euler Q hQ]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have h1 : mon (0 : V →₀ ℕ) * P1 = P1 := by simp [mon]
  have h2 : mon (single i 1) = X i := rfl
  rw [h1, pd_P1, U, h2]

theorem coeff_zero_F : PowerSeries.coeff 0 (M Q 0) = 1 := by
  simp [M, mon, P1, map_prod]

end DiagonalExpansion
