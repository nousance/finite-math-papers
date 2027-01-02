module

public import Review.DiagonalLogProof.Ratio
public import Review.DiagonalIdentities.Solution
public import Review.DiagonalPadding.Solution
public import Review.DiagonalBoundary.Solution

@[expose] public section

/-! # Regular tables padded by zero rows -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalLog
open Finset
open DiagonalExpansion hiding R W B D
open FiniteMath.Verification.DiagonalIdentities
open scoped Classical Matrix.Norms.L2Operator

variable {m n d e : ℕ}

/-- The padded matrix. -/
abbrev Tp (d : ℕ) (H : Fin m → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ := FiniteMath.Verification.DiagonalPadding.T d H

theorem sum_pad (hmn : m ≤ n) (g : Fin m → ℝ) : ∑ i : Fin n, (if h : (i : ℕ) < m then g ⟨i, h⟩ else 0) = ∑ i, g i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Fin.sum_univ_add]
  simp

theorem T_apply (H : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) :
    T d H i j = ((if H i j then 1 else 0) - density n d) / (density n d * n) := by
  rw [T, Matrix.smul_apply, W, Matrix.of_apply, smul_eq_mul]; ring

theorem Tp_apply (H : Fin m → Fin n → Bool) (i j : Fin n) : Tp d H i j = if h : (i : ℕ) < m then T d H ⟨i, h⟩ j else 0 := by
  rw [Tp, FiniteMath.Verification.DiagonalPadding.T, Matrix.of_apply]
  by_cases h : (i : ℕ) < m
  · rw [dif_pos h, dif_pos h, T_apply]; rfl
  · rw [dif_neg h, dif_neg h]

theorem gram (hmn : m ≤ n) (H : Fin m → Fin n → Bool) : (Tp d H).transpose * Tp d H = (T d H).transpose * T d H := by
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply, ← sum_pad hmn]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_apply, Tp_apply, Tp_apply]
  split_ifs <;> simp

theorem trace_rect (M : Matrix (Fin m) (Fin n) ℝ) (j : ℕ) : ((M * M.transpose) ^ (j + 1)).trace = ((M.transpose * M) ^ (j + 1)).trace := by
  have h : ∀ i, (M * M.transpose) ^ i * M = M * (M.transpose * M) ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Matrix.mul_assoc, Matrix.mul_assoc M, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  rw [pow_succ, ← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ]

theorem trace_pad (hmn : m ≤ n) (H : Fin m → Fin n → Bool) (j : ℕ) : (((Tp d H).transpose * Tp d H) ^ (j + 1)).trace = tau d H (j + 1) := by
  rw [gram hmn, tau, trace_rect]

theorem Gf_pad (hmn : m ≤ n) (H : Fin m → Fin n → Bool) : Gf (Tp d H) 1 = (1 - T d H * (T d H).transpose).det ^ (-(1 / 2) : ℝ) := by
  rw [Gf, one_pow, one_smul, Matrix.det_one_sub_mul_comm, gram hmn, Matrix.det_one_sub_mul_comm]

theorem pf_pad (hmn : m ≤ n) (hn : 1 ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) : pf (Tp d H) = R d H := by
  have h := FiniteMath.Verification.DiagonalPadding.padding hmn hn hd H
  have h2 : FiniteMath.Verification.DiagonalPadding.R d H = R d H := rfl
  rw [← h2, ← h, pf, FiniteMath.Verification.DiagonalPadding.normalized, FiniteMath.Verification.DiagonalPadding.per]
  simp

/-- δ m = e by double counting. -/
theorem double (H : Fin m → Fin n → Bool) (h : Regular d e H) : m * d = n * e := by
  have h1 : ∑ i, ∑ j, (if H i j = true then 1 else 0) = m * d := by simp [h.1]
  have h2 : ∑ j, ∑ i, (if H i j = true then 1 else 0) = n * e := by simp [h.2]
  rw [← h1, ← h2, sum_comm]

theorem T_op (H : Fin m → Fin n → Bool) (x : Fin n → ℝ) : ∑ i, (∑ j, T d H i j * x j) ^ 2 ≤ ‖T d H‖ ^ 2 * ∑ j, x j ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec (T d H) (WithLp.toLp 2 x)) 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at this
  exact this

theorem T_opt (H : Fin m → Fin n → Bool) (x : Fin m → ℝ) : ∑ j, (∑ i, T d H i j * x i) ^ 2 ≤ ‖T d H‖ ^ 2 * ∑ i, x i ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec (T d H).transpose (WithLp.toLp 2 x)) 2
  have h2 := Matrix.l2_opNorm_conjTranspose (T d H)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, h2] at this
  exact this

section
variable (hn : 1 ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) (h : Regular d e H)
include hn hd h

theorem T_row (i : Fin m) : ∑ j, T d H i j = 0 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [T_apply, ← sum_div, sum_sub_distrib, sum_boole, h.1 i]
  simp [density]; left; field_simp; ring

theorem T_col (j : Fin n) : ∑ i, T d H i j = 0 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : (m : ℝ) * d = n * e := by exact_mod_cast double H h
  simp only [T_apply, ← sum_div, sum_sub_distrib, sum_boole, h.2 j]
  simp [density]; left; field_simp; linarith

theorem op_pad (hmn : m ≤ n) (x : Fin n → ℝ) : ∑ i, (∑ j, Tp d H i j * x j) ^ 2 ≤ ‖T d H‖ ^ 2 * ∑ j, x j ^ 2 := by
  refine le_trans (le_of_eq ?_) (T_op H x)
  rw [← sum_pad hmn]
  refine sum_congr rfl fun i _ => ?_
  simp only [Tp_apply]; split_ifs <;> simp

theorem opt_pad (hmn : m ≤ n) (x : Fin n → ℝ) : ∑ j, (∑ i, Tp d H i j * x i) ^ 2 ≤ ‖T d H‖ ^ 2 * ∑ i, x i ^ 2 := by
  have h1 := T_opt (d := d) H fun i => x (Fin.castLE hmn i)
  have e1 : ∀ j, ∑ i, Tp d H i j * x i = ∑ i, T d H i j * x (Fin.castLE hmn i) := by
    intro j
    rw [← sum_pad hmn]
    refine sum_congr rfl fun i _ => ?_
    rw [Tp_apply]; split_ifs <;> simp
  simp only [e1]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← sum_pad hmn]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · simp
  · positivity

variable {η ρ : ℝ} (hη : 0 < η) (h1 : η ≤ density n d) (h2 : density n d ≤ 1 - η)
include hη h1 h2

theorem dens : 0 < density n d ∧ 0 ≤ (1 - density n d) / density n d ∧ (1 - density n d) / density n d ≤ 1 / η ∧
    |(1 - density n d) / density n d - 1| ≤ 1 / η ∧ density n d ≤ 1 := by
  have d0 : 0 < density n d := by linarith
  have e : (1 - density n d) / density n d = 1 / density n d - 1 := by field_simp
  have e1 : 1 / density n d ≤ 1 / η := one_div_le_one_div_of_le hη h1
  have e2 : 1 ≤ 1 / density n d := by rw [le_div_iff₀ d0]; linarith
  have e3 : 1 ≤ 1 / η := e2.trans e1
  refine ⟨d0, by rw [e]; linarith, by rw [e]; linarith, ?_, by linarith⟩
  rw [e, abs_le]; constructor <;> linarith

theorem T_abs (i : Fin m) (j : Fin n) : |T d H i j| ≤ 1 / η / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨d0, -, -, -, d1⟩ := dens hn hd H h hη h1 h2
  rw [T_apply, abs_div, abs_of_pos (by positivity : 0 < density n d * n), div_div]
  refine div_le_div₀ (by norm_num) ?_ (by positivity) (by gcongr)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem good_pad (hmn : m ≤ n) (r0 : 0 < ρ) (r1 : ρ < 1) (hT : ‖T d H‖ ≤ ρ) : Good (Tp d H) m (1 / η) ρ := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have T2 : ‖T d H‖ ^ 2 ≤ ρ ^ 2 := by have := norm_nonneg (T d H); gcongr
  refine ⟨hn, hmn, by positivity, r0, r1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (univ.filter fun i : Fin n => ∃ j, Tp d H i j ≠ 0) ⊆ univ.map (Fin.castLEEmb hmn) := by
      intro i hi
      obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
      rw [Tp_apply] at hj
      split_ifs at hj with hi'
      · exact mem_map.mpr ⟨⟨i, hi'⟩, mem_univ _, rfl⟩
      · exact absurd rfl hj
    simpa using card_le_card this
  · intro i j; rw [Tp_apply]; split_ifs
    · exact T_abs hn hd H h hη h1 h2 _ _
    · rw [abs_zero]; positivity
  · intro i; simp only [Tp_apply]; split_ifs
    · exact T_row hn hd H h _
    · simp
  · intro j; simp only [Tp_apply]; rw [sum_pad hmn fun i => T d H i j]; exact T_col hn hd H h j
  · intro x; exact (op_pad hn hd H h hmn x).trans (by gcongr)
  · intro x; exact (opt_pad hn hd H h hmn x).trans (by gcongr)

theorem bin_pad : Bin (Tp d H) m ((1 - density n d) / density n d) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨d0, -⟩ := dens hn hd H h hη h1 h2
  constructor
  · intro i j
    rw [Tp_apply]
    by_cases hi : (i : ℕ) < m
    · rw [dif_pos hi, act, if_pos hi, T_apply]; split_ifs <;> field_simp <;> ring
    · rw [dif_neg hi, act, if_neg hi]; simp
  · intro i j
    rw [Tp_apply, act]; split_ifs <;> simp

/-- P + T is doubly stochastic with entries at most 1/(η n). -/
theorem stochastic (hmn : m ≤ n) :
    FiniteMath.Verification.DiagonalBoundary.DoublyStochastic (FiniteMath.Verification.DiagonalBoundary.P n + Tp d H) ∧
      ∀ i j, (FiniteMath.Verification.DiagonalBoundary.P n + Tp d H) i j ≤ 1 / η / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨d0, -, -, -, d1⟩ := dens hn hd H h hη h1 h2
  have ent : ∀ i j, (FiniteMath.Verification.DiagonalBoundary.P n + Tp d H) i j =
      if hi : (i : ℕ) < m then (if H ⟨i, hi⟩ j then 1 else 0) / (density n d * n) else 1 / n := by
    intro i j
    rw [Matrix.add_apply, Tp_apply, FiniteMath.Verification.DiagonalBoundary.P, Matrix.of_apply]
    split_ifs with hi hj
    · rw [T_apply, if_pos hj]; field_simp; ring
    · rw [T_apply, if_neg hj]; field_simp; ring
    · ring
  have b1 : 1 / (density n d * n) ≤ 1 / η / n := by rw [div_div]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have b2 : (1 : ℝ) / n ≤ 1 / η / n := by
    have : 1 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
    gcongr
  refine ⟨⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, fun i j => ?_⟩
  · rw [ent]; split_ifs <;> positivity
  · have g : ∑ j, Tp d H i j = 0 := by
      simp only [Tp_apply]; split_ifs
      · exact T_row hn hd H h _
      · simp
    simp only [Matrix.add_apply, sum_add_distrib, g, FiniteMath.Verification.DiagonalBoundary.P, Matrix.of_apply]
    simp; field_simp
  · have g : ∑ i, Tp d H i j = 0 := by simp only [Tp_apply]; rw [sum_pad hmn fun i => T d H i j]; exact T_col hn hd H h j
    simp only [Matrix.add_apply, sum_add_distrib, g, FiniteMath.Verification.DiagonalBoundary.P, Matrix.of_apply]
    simp; field_simp
  · rw [ent]; split_ifs
    · exact b1
    · rw [zero_div]; positivity
    · exact b2

end

/-- Lemma B.1 for tables. -/
theorem near_table {η : ℝ} (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∀ (m n d e : ℕ), 1 ≤ n → m ≤ n → η ≤ density n d → density n d ≤ 1 - η →
    ∀ H : Fin m → Fin n → Bool, Regular d e H → 0 < 1 - ‖Tp d H‖ ^ 2 + 1 / n ∧ c / Real.sqrt (1 - ‖Tp d H‖ ^ 2 + 1 / n) ≤ R d H := by
  obtain ⟨c, c0, hc⟩ := FiniteMath.Verification.DiagonalBoundary.near_one (1 / η)
  refine ⟨c, c0, ?_⟩
  intro m n d e hn hmn h1 h2 H h
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 1 ≤ d := by
    by_contra hc
    have : d = 0 := by omega
    rw [this, density] at h1; simp at h1; linarith
  have hn2 : 2 ≤ n := by
    by_contra hc
    have : n = 1 := by omega
    subst this
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rw [density] at h2; simp at h2; linarith
  obtain ⟨s1, s2⟩ := stochastic hn hd H h hη h1 h2 hmn
  have := hc n hn2 _ s1 s2
  rw [add_sub_cancel_left] at this
  refine ⟨this.1, this.2.trans (le_of_eq ?_)⟩
  rw [← pf_pad hmn hn hd, pf, FiniteMath.Verification.DiagonalBoundary.per, div_mul_eq_mul_div]
  simp [FiniteMath.Verification.DiagonalBoundary.P]

theorem norm_pad (hmn : m ≤ n) (H : Fin m → Fin n → Bool) : ‖Tp d H‖ = ‖T d H‖ := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (Tp d H)
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (T d H)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
  rw [gram hmn, h2] at h1
  nlinarith [norm_nonneg (Tp d H), norm_nonneg (T d H), sq_nonneg (‖Tp d H‖ - ‖T d H‖), (mul_self_inj_of_nonneg (norm_nonneg (T d H)) (norm_nonneg (Tp d H))).mp h1]

/-- A crude bound for all orders. -/
theorem crude {η : ℝ} (hη : 0 < η) (hmn : m ≤ n) (hn : 1 ≤ n) (h1 : η ≤ density n d) (d1 : density n d ≤ 1) (H : Fin m → Fin n → Bool) (hR : 0 < R d H) :
    |Real.log (R d H)| ≤ m * (n + 1 / η) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d0 : 0 < density n d := by linarith
  have D0 : (0 : ℝ) < n.descFactorial m := by exact_mod_cast Nat.descFactorial_pos.mpr hmn
  have i0 : (0 : ℝ) < inj H := by
    rcases (Nat.cast_nonneg (α := ℝ) (inj H)).eq_or_lt with c | c
    · rw [R, ← c, zero_div] at hR; exact absurd hR (lt_irrefl _)
    · exact c
  have i1 : (1 : ℝ) ≤ inj H := by exact_mod_cast (by exact_mod_cast i0 : 0 < inj H)
  have i2 : (inj H : ℝ) ≤ n.descFactorial m := by
    have : inj H ≤ n.descFactorial m := by
      have h3 : Fintype.card (Fin m ↪ Fin n) = n.descFactorial m := by rw [Fintype.card_embedding_eq]; simp
      rw [← h3, ← Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin m) (Fin n)), Fintype.card_subtype]
      exact card_le_card fun f hf => by simp only [mem_filter, mem_univ, true_and] at hf ⊢; exact hf.1
    exact_mod_cast this
  have l1 := Real.log_nonneg i1
  have l2 := Real.log_le_log i0 i2
  have l3 : Real.log (n.descFactorial m) ≤ m * n := by
    have : ((n.descFactorial m : ℕ) : ℝ) ≤ (n : ℝ) ^ m := by exact_mod_cast Nat.descFactorial_le_pow n m
    calc _ ≤ Real.log ((n : ℝ) ^ m) := Real.log_le_log D0 this
      _ = m * Real.log n := by rw [Real.log_pow]
      _ ≤ _ := by gcongr; exact (Real.log_le_sub_one_of_pos n0).trans (by linarith)
  have l4 : |Real.log (density n d ^ m)| ≤ m * (1 / η) := by
    rw [Real.log_pow, abs_mul, Nat.abs_cast]
    gcongr
    rw [abs_of_nonpos (Real.log_nonpos d0.le d1), ← Real.log_inv]
    calc _ ≤ (density n d)⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ ≤ (density n d)⁻¹ := by linarith
      _ ≤ _ := by rw [← one_div]; exact one_div_le_one_div_of_le hη h1

  rw [R, Real.log_div i0.ne' (by positivity), Real.log_mul D0.ne' (by positivity)]
  have e : Real.log (inj H) - (Real.log (n.descFactorial m) + Real.log (density n d ^ m)) =
      -(Real.log (n.descFactorial m) - Real.log (inj H)) - Real.log (density n d ^ m) := by ring
  rw [e, mul_add]
  refine (abs_sub _ _).trans (add_le_add ?_ l4)
  rw [abs_neg, abs_of_nonneg (by linarith)]; linarith

end DiagonalLog
