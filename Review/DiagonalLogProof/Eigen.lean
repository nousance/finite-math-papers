module

public import Review.DiagonalLogProof.Main
public import Review.DiagonalFourth.Solution
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-! # Traces through the singular values, and tables with controlled singular values -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalLog
open Finset
open DiagonalExpansion hiding R W B D
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (singularSq)
open scoped Classical Matrix.Norms.L2Operator

variable {m n d e : ℕ}

theorem trace_eig {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (j : ℕ) :
    (A ^ j).trace = ∑ i, hA.eigenvalues i ^ j := by
  have h := hA.spectral_theorem
  have h2 : A ^ j = (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (fun i => hA.eigenvalues i ^ j) *
      star (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := by
    conv_lhs => rw [h]
    rw [← map_pow, Unitary.conjStarAlgAut_apply, Matrix.diagonal_pow]; rfl
  rw [h2, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]

theorem trace_sing (M : Matrix (Fin m) (Fin n) ℝ) (j : ℕ) : ((M * M.transpose) ^ j).trace = ∑ i, singularSq M i ^ j := by
  have hA := Matrix.isHermitian_mul_conjTranspose_self M
  have h := trace_eig hA j
  have h' : ((M * M.transpose) ^ j).trace = ∑ i, hA.eigenvalues i ^ j := by
    rw [← h, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [h']
  have e : ∀ i : Fin m, singularSq M i = hA.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin _)) (Fin.cast (Fintype.card_fin m).symm i)) := by
    intro i
    rw [singularSq, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  simp only [e]
  exact (Equiv.sum_comp ((finCongr (Fintype.card_fin m).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))) fun i => hA.eigenvalues i ^ j).symm

theorem sing_nonneg (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : 0 ≤ singularSq M i := by
  have hp := Matrix.posSemidef_self_mul_conjTranspose M
  have e : singularSq M i = (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin _)) (Fin.cast (Fintype.card_fin m).symm i)) := by
    rw [singularSq, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  rw [e]; exact hp.eigenvalues_nonneg _

theorem tau_sing (H : Fin m → Fin n → Bool) (j : ℕ) : tau d H j = (∑ i, singularSq (W d H) i ^ j) / (density n d * n) ^ (2 * j) := by
  rw [tau, T, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_pow, Matrix.trace_smul, smul_eq_mul, trace_sing,
    ← pow_two, ← pow_mul, inv_pow]
  ring

theorem sum_inv_sq (m : ℕ) : ∑ i ∈ range (m + 1), 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    have h1 : 1 / ((m : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + 1) := by
      have : 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + 1) = 1 / (((m : ℝ) + 1) * (m + 1 + 1)) := by field_simp; ring
      rw [this]; refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith [(Nat.cast_nonneg (α := ℝ) m)]
    linarith

/-- The singular values obey the bound with parameter u. -/
def Tame (C1 u : ℝ) (d : ℕ) (H : Fin m → Fin n → Bool) : Prop := ∀ i : Fin m, singularSq (W d H) i ≤ C1 * (n + u / (i + 1))

theorem tame_tau {C1 u : ℝ} (C0 : 0 < C1) (u0 : 0 ≤ u) (H : Fin m → Fin n → Bool) (h : Tame C1 u d H) :
    ∑ i, singularSq (W d H) i ^ 2 ≤ C1 ^ 2 * (2 * m * n ^ 2 + 4 * u ^ 2) ∧ ∑ i, singularSq (W d H) i ^ 3 ≤ C1 ^ 3 * (4 * m * n ^ 3 + 8 * u ^ 3) := by
  have h0 := sing_nonneg (W d H)
  have S : ∑ i : Fin m, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 1 / ((i : ℝ) + 1) ^ 2) m]
    rcases m with _ | m
    · simp
    · have := sum_inv_sq m
      have : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
      linarith
  constructor
  · calc _ ≤ ∑ i : Fin m, C1 ^ 2 * (2 * n ^ 2 + 2 * u ^ 2 * (1 / ((i : ℝ) + 1) ^ 2)) := by
          refine sum_le_sum fun i _ => (pow_le_pow_left₀ (h0 i) (h i) 2).trans ?_
          have : (n + u / ((i : ℝ) + 1)) ^ 2 ≤ 2 * n ^ 2 + 2 * (u / ((i : ℝ) + 1)) ^ 2 := by nlinarith [sq_nonneg (n - u / ((i : ℝ) + 1))]
          rw [mul_pow]; refine mul_le_mul_of_nonneg_left (this.trans (le_of_eq ?_)) (by positivity)
          rw [div_pow]; ring
      _ = C1 ^ 2 * (2 * m * n ^ 2 + 2 * u ^ 2 * ∑ i : Fin m, 1 / ((i : ℝ) + 1) ^ 2) := by
          rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum (a := 2 * u ^ 2)]; ring
      _ ≤ C1 ^ 2 * (2 * m * n ^ 2 + 2 * u ^ 2 * 2) := by gcongr
      _ = _ := by ring
  · calc _ ≤ ∑ i : Fin m, C1 ^ 3 * (4 * n ^ 3 + 4 * u ^ 3 * (1 / ((i : ℝ) + 1) ^ 2)) := by
          refine sum_le_sum fun i _ => (pow_le_pow_left₀ (h0 i) (h i) 3).trans ?_
          set x := u / ((i : ℝ) + 1) with hx
          have x0 : 0 ≤ x := by positivity
          have n0 : (0 : ℝ) ≤ n := by positivity
          have : (n + x) ^ 3 ≤ 4 * n ^ 3 + 4 * x ^ 3 := by nlinarith [mul_nonneg (add_nonneg n0 x0) (sq_nonneg (n - x))]
          have h3 : x ^ 3 ≤ u ^ 3 * (1 / ((i : ℝ) + 1) ^ 2) := by
            rw [hx, div_pow, div_eq_mul_one_div]
            gcongr
            · linarith [(Nat.cast_nonneg (α := ℝ) (i : ℕ))]
            · norm_num
          rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ = C1 ^ 3 * (4 * m * n ^ 3 + 4 * u ^ 3 * ∑ i : Fin m, 1 / ((i : ℝ) + 1) ^ 2) := by
          rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum (a := 4 * u ^ 3)]; ring
      _ ≤ C1 ^ 3 * (4 * m * n ^ 3 + 4 * u ^ 3 * 2) := by gcongr
      _ = _ := by ring

theorem norm_frob {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ‖A‖ ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
  have F0 : 0 ≤ ∑ i, ∑ j, A i j ^ 2 := by positivity
  have m1 : ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt F0, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, sum_mul]
    exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (A i) x
  calc _ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt F0

theorem norm4 (H : Fin m → Fin n → Bool) : ‖T d H‖ ^ 4 ≤ tau d H 2 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (T d H)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have h2 := norm_frob ((T d H).transpose * T d H)
  rw [h1] at h2
  have h3 : ∑ i, ∑ j, ((T d H).transpose * T d H) i j ^ 2 = tau d H 2 := by
    have := trace_rect (T d H) 1
    rw [tau, show (2 : ℕ) = 1 + 1 by rfl, this, show 1 + 1 = 2 by rfl, sq, Matrix.trace]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    have hs : ((T d H).transpose * T d H).transpose = (T d H).transpose * T d H := by simp
    rw [sq]; congr 1; exact (congrFun (congrFun hs i) j).symm
  rw [h3] at h2
  calc _ = (‖T d H‖ * ‖T d H‖) ^ 2 := by ring
    _ ≤ _ := h2

/-- τ_4 ≤ v^2 for every table. -/
theorem tau_sq (hn : 1 ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) (h : Regular d e H) : tau d H 2 ≤ v m n d ^ 2 := by
  rw [← tau_two hn hd H h, tau_sing, tau_sing, div_pow, ← pow_mul]
  have h0 := sing_nonneg (W d H)
  have dn : 0 ≤ density n d := by rw [density]; positivity
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [pow_one]
  rw [sq (∑ i, singularSq (W d H) i), sum_mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact single_le_sum (f := fun j => singularSq (W d H) i * singularSq (W d H) j) (fun j _ => mul_nonneg (h0 i) (h0 j)) (mem_univ i)

/-- R ≤ η^(-n). -/
theorem R_le {η : ℝ} (hη : 0 < η) (hmn : m ≤ n) (h1 : η ≤ density n d) (d1 : density n d ≤ 1) (H : Fin m → Fin n → Bool) :
    R d H ≤ (1 / η) ^ n := by
  have d0 : 0 < density n d := by linarith
  have D0 : (0 : ℝ) < n.descFactorial m := by exact_mod_cast Nat.descFactorial_pos.mpr hmn
  have i2 : (inj H : ℝ) ≤ n.descFactorial m := by
    have : inj H ≤ n.descFactorial m := by
      have h3 : Fintype.card (Fin m ↪ Fin n) = n.descFactorial m := by rw [Fintype.card_embedding_eq]; simp
      rw [← h3, ← Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin m) (Fin n)), Fintype.card_subtype]
      exact card_le_card fun f hf => by simp only [mem_filter, mem_univ, true_and] at hf ⊢; exact hf.1
    exact_mod_cast this
  have η1 : 1 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  calc R d H ≤ n.descFactorial m / (n.descFactorial m * density n d ^ m) := by rw [R]; gcongr
    _ = (1 / density n d) ^ m := by rw [div_mul_cancel_left₀ D0.ne', one_div, inv_pow]
    _ ≤ (1 / η) ^ m := by gcongr
    _ ≤ _ := pow_le_pow_right₀ η1 hmn

end DiagonalLog
