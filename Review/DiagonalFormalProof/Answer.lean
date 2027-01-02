module

public import Review.DiagonalFormalProof.Rule
public import Review.DiagonalExpansionProof.Det
public import Review.DiagonalExpansionProof.Tail
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # Display (formal) for matrices -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalFormal
open Finset DiagonalExpansion
open scoped Nat Classical

variable {n : ℕ}

/-- The determinant as a power series. -/
theorem det_series {T : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → Fin n → ℝ} {μ : Fin n → ℝ}
    (v1 : ∀ l l', ∑ j, v l j * v l' j = if l = l' then 1 else 0)
    (tv : ∀ l j, ∑ i, T i j * ∑ k, T i k * v l k = μ l * v l j) :
    (1 - (PowerSeries.X : PowerSeries ℝ) ^ 2 • (T * T.transpose).map (PowerSeries.C (R := ℝ)) : Matrix (Fin n) (Fin n) (PowerSeries ℝ)).det = ∏ l, fl (μ l) := by
  set ψ := (PowerSeries.C : ℝ →+* PowerSeries ℝ) with hψ
  have h0 : (1 - (PowerSeries.X : PowerSeries ℝ) ^ 2 • (T * T.transpose).map ψ : Matrix (Fin n) (Fin n) (PowerSeries ℝ)).det =
      (1 - (PowerSeries.X : PowerSeries ℝ) ^ 2 • (T.transpose * T).map ψ : Matrix (Fin n) (Fin n) (PowerSeries ℝ)).det := by
    have := Matrix.det_one_sub_mul_comm ((PowerSeries.X : PowerSeries ℝ) ^ 2 • T.map ψ) (T.transpose.map ψ)
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul] at this; exact this
  set U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j l => v l j with hU
  have u1 : U.transpose * U = 1 := by
    ext l l'; rw [Matrix.mul_apply, Matrix.one_apply, ← v1]; rfl
  have u3 : (T.transpose * T) * U = U * Matrix.diagonal μ := by
    ext j l
    rw [Matrix.mul_diagonal, hU, Matrix.of_apply, mul_comm, ← tv]
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  have u2 : (1 - (PowerSeries.X : PowerSeries ℝ) ^ 2 • (T.transpose * T).map ψ : Matrix (Fin n) (Fin n) (PowerSeries ℝ)) * U.map ψ =
      U.map ψ * Matrix.diagonal fun l => fl (μ l) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, ← Matrix.map_mul, u3, Matrix.map_mul]
    ext1 j l
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_map (map_zero ψ), Matrix.mul_diagonal, Matrix.mul_diagonal, fl, smul_eq_mul,
      PowerSeries.smul_eq_C_mul, ← hψ]
    ring
  have d1 : (U.map ψ).det * (U.map ψ).det = 1 := by
    have := congrArg Matrix.det u1
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    have h := congrArg ψ this
    rw [map_mul, RingHom.map_det, map_one] at h; exact h
  have d2 := congrArg Matrix.det u2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at d2
  rw [h0]
  have : (U.map ψ).det ≠ 0 := fun h => by rw [h] at d1; simp at d1
  exact mul_left_cancel₀ this d2

/-- The series G exists. -/
theorem exists_G (T : Matrix (Fin n) (Fin n) ℝ) : ∃ G : PowerSeries ℝ, PowerSeries.coeff 0 G = 1 ∧ D G = tg (blk T) * G ∧
    G ^ 2 * (1 - (PowerSeries.X : PowerSeries ℝ) ^ 2 • (T * T.transpose).map (PowerSeries.C (R := ℝ)) : Matrix (Fin n) (Fin n) (PowerSeries ℝ)).det = 1 := by
  obtain ⟨v, μ, μ0, v1, v2, tv⟩ := svd T
  have t0 : PowerSeries.coeff 0 (tg (blk T)) = 0 := by
    rw [tg, map_smul, map_sum, sum_eq_zero (fun i _ => by simp [B]), smul_zero]
  obtain ⟨G, G0, hG⟩ := exists_solution (tg (blk T)) t0
  refine ⟨G, G0, hG, ?_⟩
  rw [det_series v1 tv, sq G]
  exact G_sq G0 (by rw [hG, tg_eq v2 v1 tv])
where
  sq (G : PowerSeries ℝ) : G ^ 2 = G * G := pow_two G

theorem unique_G {d G G' : PowerSeries ℝ} (h0 : PowerSeries.coeff 0 G = 1) (h0' : PowerSeries.coeff 0 G' = 1) (h : G ^ 2 * d = 1) (h' : G' ^ 2 * d = 1) :
    G = G' := by
  have hd : d ≠ 0 := by rintro rfl; simp at h
  have h1 : (G - G') * (G + G') = 0 := by
    have : (G ^ 2 - G' ^ 2) * d = 0 := by rw [sub_mul, h, h', sub_self]
    rcases mul_eq_zero.mp this with h2 | h2
    · rw [← h2]; ring
    · exact absurd h2 hd
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact sub_eq_zero.mp h2
  · have := congrArg (PowerSeries.coeff 0) h2
    rw [map_add, h0, h0', map_zero] at this; norm_num at this

/-- B(z) as a matrix of power series. -/
theorem B_matrix {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ) :
    ((PowerSeries.X : PowerSeries ℝ) • Q.map (PowerSeries.C (R := ℝ))) * (1 + (PowerSeries.X : PowerSeries ℝ) • Q.map (PowerSeries.C (R := ℝ)) : Matrix V V (PowerSeries ℝ))⁻¹ = Matrix.of (B Q) := by
  set Q' : Matrix V V (PowerSeries ℝ) := (PowerSeries.X : PowerSeries ℝ) • Q.map (PowerSeries.C (R := ℝ)) with hQ'
  have h1 : Matrix.of (R Q) * (1 + Q') = 1 := by
    ext1 i j
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, ← R_eq Q i j, Matrix.of_apply, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [hQ', Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, PowerSeries.smul_eq_C_mul]; ring
  have h2 : (1 + Q') * Matrix.of (R Q) = 1 := mul_eq_one_comm.mp h1
  rw [Matrix.inv_eq_left_inv h1]
  have h3 : Q' * Matrix.of (R Q) = 1 - Matrix.of (R Q) := by rw [← h2, Matrix.add_mul, Matrix.one_mul]; abel
  rw [h3]
  ext1 i j
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.of_apply, B_eq]

/-- The normalized permanent as a power series. -/
theorem coeff_perm (hn : 1 ≤ n) (T : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) :
    PowerSeries.coeff k (PowerSeries.C ((n : ℝ) ^ n / n !) * ∑ s : Equiv.Perm (Fin n), ∏ i,
      (PowerSeries.C (1 / (n : ℝ)) + PowerSeries.X * PowerSeries.C (T i (s i)))) = (n : ℝ) ^ k / n.descFactorial k * pk T k := by
  let ψ := algebraMap (PowerSeries ℝ) (FractionRing (PowerSeries ℝ))
  have inj : Function.Injective ψ := IsFractionRing.injective _ _
  have h1 := permanent (ψ.comp PowerSeries.C) hn T (ψ PowerSeries.X)
  have h2 : PowerSeries.C ((n : ℝ) ^ n / n !) * ∑ s : Equiv.Perm (Fin n), ∏ i, (PowerSeries.C (1 / (n : ℝ)) + PowerSeries.X * PowerSeries.C (T i (s i))) =
      ∑ k ∈ range (n + 1), PowerSeries.C (om n k * pk T k) * PowerSeries.X ^ k := by
    apply inj
    simpa only [map_mul, map_sum, map_prod, map_add, map_pow, RingHom.comp_apply] using h1
  rw [h2, map_sum, sum_eq_single k]
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one, om]
    congr 1
    have h3 := Nat.factorial_mul_descFactorial hk
    have h4 : (n.descFactorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
    rw [← h3]; push_cast
    field_simp
  · intro j _ hj
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hj.symm, mul_zero]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

/-- Display (formal). -/
theorem answer (hn : 1 ≤ n) (T : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ j, T i j = 0) (hc : ∀ j, ∑ i, T i j = 0) {G : PowerSeries ℝ}
    (G0 : PowerSeries.coeff 0 G = 1)
    (hG : G ^ 2 * (1 - (PowerSeries.X : PowerSeries ℝ) ^ 2 • (T * T.transpose).map (PowerSeries.C (R := ℝ)) : Matrix (Fin n) (Fin n) (PowerSeries ℝ)).det = 1) (k : ℕ) (hk : k ≤ n) :
    PowerSeries.coeff k (PowerSeries.C ((n : ℝ) ^ n / n !) * ∑ s : Equiv.Perm (Fin n), ∏ i,
      (PowerSeries.C (1 / (n : ℝ)) + PowerSeries.X * PowerSeries.C (T i (s i)))) =
      (n : ℝ) ^ k / n.descFactorial k * PowerSeries.coeff k (G * ∑ j ∈ range (k + 1), Rj (B (blk T)) j) := by
  obtain ⟨G', G0', hG', h'⟩ := exists_G T
  obtain rfl := unique_G G0 G0' hG h'
  have h0 : ∀ i, ∑ j, blk T i j = 0 := by
    rintro (i | i) <;> simp [blk, hr, hc]
  rw [coeff_perm hn T k hk, ← formal (blk T) (blk_symm T) h0 G0 hG', pk, M]
  congr 3
  simp [mon]

end DiagonalFormal
