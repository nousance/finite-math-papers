module

public import Review.DiagonalSecondProof.Rem

@[expose] public section

/-! # Functions constant on the two sides, and sums over one index -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open Finsupp (single single_add)
open scoped Classical

variable {A : ℝ} {x : Ctx}

/-- a on the active rows, b on the columns. -/
def ty (x : Ctx) (a b : ℝ) : x.V → ℝ := Sum.elim (fun i => a * act x.m i) (fun _ => b)

theorem act_sq (m : ℕ) {n : ℕ} (i : Fin n) : act m i * act m i = act m i := by unfold act; split_ifs <;> norm_num
theorem act_01 (m : ℕ) {n : ℕ} (i : Fin n) : 0 ≤ act m i ∧ act m i ≤ 1 := by unfold act; split_ifs <;> norm_num

theorem ty_mul (a b c d : ℝ) (i : x.V) : ty x a b i * ty x c d i = ty x (a * c) (b * d) i := by
  rcases i with i | i <;> simp only [ty, Sum.elim_inl, Sum.elim_inr]
  have := act_sq x.m i
  linear_combination a * c * this

theorem ty_smul (a b c : ℝ) (i : x.V) : c * ty x a b i = ty x (c * a) (c * b) i := by
  rcases i with i | i <;> simp only [ty, Sum.elim_inl, Sum.elim_inr]; ring

theorem ty_add (a b c d : ℝ) (i : x.V) : ty x a b i + ty x c d i = ty x (a + c) (b + d) i := by
  rcases i with i | i <;> simp only [ty, Sum.elim_inl, Sum.elim_inr]; ring

theorem ty_le (a b : ℝ) (i : x.V) : |ty x a b i| ≤ |a| + |b| := by
  rcases i with i | i <;> simp only [ty, Sum.elim_inl, Sum.elim_inr]
  · obtain ⟨h0, h1⟩ := act_01 x.m i
    rw [abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg a, abs_nonneg b]
  · linarith [abs_nonneg a]

theorem ty_ker (h : Ok A x) (a b : ℝ) (i : x.V) : ∑ j, x.S i j * ty x a b j = 0 := by
  rw [Fintype.sum_sum_type]
  rcases i with i | j
  · simp only [Ctx.S, blk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, sum_const_zero, zero_add, ty,
      Sum.elim_inr]
    rw [← sum_mul, h.good.rowsum, zero_mul]
  · simp only [Ctx.S, blk, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, sum_const_zero, add_zero, ty,
      Matrix.transpose_apply, Sum.elim_inl]
    have : ∀ i, x.T i j * (a * act x.m i) = a * x.T i j := fun i => by nth_rw 2 [← h.bin.off i j]; ring
    simp only [this]; rw [← mul_sum, h.good.colsum, mul_zero]

theorem pow_ker (h : Ok A x) (a b : ℝ) (t : ℕ) (i : x.V) : ∑ j, (x.S ^ (t + 1)) i j * ty x a b j = 0 := by
  simp only [pow_succ, Matrix.mul_apply, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  simp only [mul_assoc, ← mul_sum]; rw [ty_ker h, mul_zero]

theorem B_ker (h : Ok A x) (a b : ℝ) (i : x.V) : ∑ j, ty x a b j • x.B i j = 0 := by
  ext l
  simp only [map_sum, map_smul, Ctx.B, DiagonalExpansion.B, PowerSeries.coeff_mk, smul_eq_mul, map_zero]
  rcases l with _ | l
  · simp
  · rw [← neg_eq_zero, ← sum_neg_distrib, ← mul_zero ((-1 : ℝ) ^ (l + 1)), ← pow_ker h a b l i, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [if_neg (by omega), npow]; ring

theorem M_ker (h : Ok A x) (a b : ℝ) (e : x.V →₀ ℕ) : ∑ i, ty x a b i • x.M (e + single i 1) = 0 := by
  simp only [Ctx.M, stein_M x.S h.sm.sym]
  simp only [mul_sum, smul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have : ∀ i, ty x a b i • (PowerSeries.X * x.S i j • ((e j : ℝ) • DiagonalExpansion.M x.S (e - single j 1) + DiagonalExpansion.U x.S e j)) =
      (x.S j i * ty x a b i) • (PowerSeries.X * ((e j : ℝ) • DiagonalExpansion.M x.S (e - single j 1) + DiagonalExpansion.U x.S e j)) := fun i => by
    rw [S_sym j i, mul_smul_comm, smul_smul, mul_comm]
  simp only [this]; rw [← sum_smul, ty_ker h, zero_smul]

/-! ## Two values -/

/-- (α - 1)/n and α/n^2. -/
def Ctx.p (x : Ctx) : ℝ := (x.α - 1) / x.n
def Ctx.q (x : Ctx) : ℝ := x.α / x.n ^ 2

/-- The active cross positions, as a function of the first index. -/
def χ (x : Ctx) (j : x.V) : x.V → ℝ := ty x (Sum.elim (fun _ => 0) (fun _ => 1) j) (Sum.elim (fun i => act x.m i) (fun _ => 0) j)

theorem sqS (h : Ok A x) (i j : x.V) : x.S i j ^ 2 = x.p * x.S i j + x.q * χ x j i := by
  rcases i with i | i <;> rcases j with j | j <;> simp [Ctx.S, blk, χ, ty, h.bin.sq, Ctx.p, Ctx.q]

theorem χ_le (i j : x.V) : |χ x j i| ≤ 1 := by
  rcases i with i | i <;> rcases j with j | j <;> simp only [χ, ty, Sum.elim_inl, Sum.elim_inr] <;> try simp
  · obtain ⟨h0, h1⟩ := act_01 x.m i; rw [abs_of_nonneg h0]; exact h1
  · obtain ⟨h0, h1⟩ := act_01 x.m j; rw [abs_of_nonneg h0]; exact h1

theorem p_le (h : Ok A x) : |x.p| ≤ A * x.s ^ 2 := by
  have hn := h.n0; have := h.αA; have := h.α0; have := h.A1
  rw [Ctx.p, div_eq_mul_one_div, h.inv, abs_mul, abs_of_nonneg (sq_nonneg x.s)]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (sq_nonneg _)

theorem q_le (h : Ok A x) : |x.q| ≤ A * x.s ^ 4 := by
  have hn := h.n0; have := h.αA; have := h.α0; have := h.A1
  have e : x.q = x.α * x.s ^ 4 := by
    rw [Ctx.q, div_eq_mul_one_div, show 1 / (x.n : ℝ) ^ 2 = (1 / (x.n : ℝ)) ^ 2 by rw [div_pow, one_pow], h.inv]; ring
  rw [e, abs_mul, abs_of_nonneg h.α0, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right h.αA (by positivity)

/-- The diagonal of S^2. -/
theorem S2_diag (h : Ok A x) (i : x.V) : (x.S ^ 2) i i = ty x (x.α / x.n) (x.α * x.m / x.n ^ 2) i := by
  have := diag_sq h.good h.bin i
  rw [Ctx.S, this]
  rcases i with i | i <;> simp [b0, ty]

/-- The weighted squares. -/
theorem S_wsq (h : Ok A x) (a b : ℝ) (j : x.V) : ∑ i, ty x a b i * x.S i j ^ 2 = ty x (b * (x.α / x.n)) (a * (x.α * x.m / x.n ^ 2)) j := by
  rw [Fintype.sum_sum_type]
  rcases j with j | j
  · simp only [Ctx.S, blk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, ty, Sum.elim_inl, Sum.elim_inr,
      Matrix.transpose_apply]
    rw [← mul_sum, row_sq h.good h.bin]; simp; ring
  · simp only [Ctx.S, blk, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, ty, Sum.elim_inl, Sum.elim_inr]
    have : ∀ i, a * act x.m i * x.T i j ^ 2 = a * x.T i j ^ 2 := fun i => by
      nth_rw 2 [← h.bin.off i j]
      rw [mul_pow, sq (act x.m i), act_sq]; ring
    simp only [this]; rw [← mul_sum, col_sq' h.good h.bin]; simp

/-- Parity. -/
theorem par (t : ℕ) : (∀ i j : Fin x.n, (x.S ^ (2 * t + 1)) (Sum.inl i) (Sum.inl j) = 0 ∧ (x.S ^ (2 * t + 1)) (Sum.inr i) (Sum.inr j) = 0) ∧
    ∀ i j : Fin x.n, (x.S ^ (2 * t)) (Sum.inl i) (Sum.inr j) = 0 ∧ (x.S ^ (2 * t)) (Sum.inr i) (Sum.inl j) = 0 := by
  have h2 : x.S ^ 2 = Matrix.fromBlocks (x.T * x.T.transpose) 0 0 (x.T.transpose * x.T) := by
    rw [sq, Ctx.S, blk, Matrix.fromBlocks_multiply]; simp
  have ev : ∃ P R, x.S ^ (2 * t) = Matrix.fromBlocks P 0 0 R := by
    induction t with
    | zero => exact ⟨1, 1, by simp⟩
    | succ t ih =>
      obtain ⟨P, R, e⟩ := ih
      exact ⟨P * (x.T * x.T.transpose), R * (x.T.transpose * x.T), by
        rw [mul_add, pow_add, e, mul_one, h2, Matrix.fromBlocks_multiply]; simp⟩
  obtain ⟨P, R, e⟩ := ev
  refine ⟨fun i j => ?_, fun i j => by rw [e]; simp⟩
  rw [pow_succ, e, Ctx.S, blk, Matrix.fromBlocks_multiply]; simp

/-- Same side. -/
def same : x.V → x.V → Prop
  | Sum.inl _, Sum.inl _ => True
  | Sum.inr _, Sum.inr _ => True
  | _, _ => False

theorem par_same (t : ℕ) {i j : x.V} (h : same i j) : (x.S ^ (2 * t + 1)) i j = 0 := by
  rcases i with i | i <;> rcases j with j | j <;> simp only [same] at h
  · exact ((par t).1 i j).1
  · exact ((par t).1 i j).2

theorem par_cross (t : ℕ) {i j : x.V} (h : ¬ same i j) : (x.S ^ (2 * t)) i j = 0 := by
  rcases i with i | i <;> rcases j with j | j <;> simp only [same, not_true, not_false_iff] at h
  · exact ((par t).2 i j).1
  · exact ((par t).2 i j).2

theorem same_self (i : x.V) : same i i := by rcases i with i | i <;> trivial

/-- On one side only even powers occur, across only odd ones. -/
theorem Rem_same {i j : x.V} (h : same i j) (t : ℕ) : Rem x (2 * t) i j = Rem x (2 * t + 1) i j := by
  rw [Rem_succ, par_same t h, mul_zero, mo_zero, zero_add]

theorem Rem_cross {i j : x.V} (h : ¬ same i j) (t : ℕ) : Rem x (2 * t + 1) i j = Rem x (2 * t + 2) i j := by
  rw [Rem_succ, show 2 * t + 1 + 1 = 2 * (t + 1) by ring, par_cross (t + 1) h, mul_zero, mo_zero, zero_add]

theorem B_split (i j : x.V) : x.B i j = mo (x.S i j) 1 + Rem x 1 i j := by rw [B_Rem, Rem_succ]; simp

theorem B_same {i j : x.V} (h : same i j) : x.B i j = Rem x 1 i j := by rw [B_Rem]; exact Rem_same h 0

theorem Rem1_split (i j : x.V) : Rem x 1 i j = mo (-(x.S ^ 2) i j) 2 + Rem x 2 i j := by rw [Rem_succ]; simp

end DiagonalSecond
