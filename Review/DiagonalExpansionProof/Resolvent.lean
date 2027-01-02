module

public import Review.DiagonalExpansionProof.Bounds
public import Review.DiagonalExpansionProof.Matchings
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-! # Entries of the resolvent

|T_ij| ≤ K / n, |T| ≤ ρ and at most m nonzero rows give the hypotheses of the maximum principle. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset
open scoped Classical

variable {n : ℕ}

/-- The hypotheses of the theorem in elementary form. -/
structure Good (T : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (A r : ℝ) : Prop where
  n1 : 1 ≤ n
  mn : m ≤ n
  A0 : 0 < A
  r0 : 0 < r
  r1 : r < 1
  supp : #{i | ∃ j, T i j ≠ 0} ≤ m
  ent : ∀ i j, |T i j| ≤ A / n
  rowsum : ∀ i, ∑ j, T i j = 0
  colsum : ∀ j, ∑ i, T i j = 0
  op : ∀ x : Fin n → ℝ, ∑ i, (∑ j, T i j * x j) ^ 2 ≤ r ^ 2 * ∑ j, x j ^ 2
  opt : ∀ x : Fin n → ℝ, ∑ j, (∑ i, T i j * x i) ^ 2 ≤ r ^ 2 * ∑ i, x i ^ 2

/-- The weights. -/
def wt (T : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : Fin n ⊕ Fin n → ℝ
  | Sum.inl i => if ∃ j, T i j ≠ 0 then 1 else 0
  | Sum.inr _ => m / n

/-- The constant. -/
def cst (A r l : ℝ) : ℝ := A * l + 2 * A ^ 2 * l ^ 2 / (1 - l * r) + 1

variable {T : Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {A r : ℝ} (H : Good T m A r)
include H

theorem wt0 (a : Fin n ⊕ Fin n) : 0 ≤ wt T m a := by
  rcases a with i | j
  · simp only [wt]; split_ifs <;> norm_num
  · simp only [wt]; positivity

theorem wt1 (a : Fin n ⊕ Fin n) : wt T m a ≤ 1 := by
  rcases a with i | j
  · simp only [wt]; split_ifs <;> norm_num
  · have : (0 : ℝ) < n := by exact_mod_cast H.n1
    simp only [wt]; rw [div_le_one this]; exact_mod_cast H.mn

theorem wt_sum : ∑ a, wt T m a ≤ 2 * m := by
  have : (0 : ℝ) < n := by exact_mod_cast H.n1
  rw [Fintype.sum_sum_type]
  simp only [wt, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((#{i | ∃ j, T i j ≠ 0} : ℕ) : ℝ) ≤ m := by exact_mod_cast H.supp
  rw [mul_div_cancel₀ _ (by positivity)]; linarith

theorem blk_row (a : Fin n ⊕ Fin n) : ∑ b, blk T a b = 0 := by
  rcases a with i | j <;> rw [Fintype.sum_sum_type] <;> simp [blk, H.rowsum, H.colsum]

theorem blk_op (x : Fin n ⊕ Fin n → ℝ) : ∑ a, (∑ b, blk T a b * x b) ^ 2 ≤ r ^ 2 * ∑ a, x a ^ 2 := by
  have h1 := H.op fun j => x (Sum.inr j)
  have h2 := H.opt fun i => x (Sum.inl i)
  simp only [Fintype.sum_sum_type]
  simp only [blk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, sum_const_zero, zero_add, add_zero, Matrix.transpose_apply]
  linarith

theorem pow_op (t : ℕ) (x : Fin n ⊕ Fin n → ℝ) : ∑ a, (∑ b, (blk T ^ t) a b * x b) ^ 2 ≤ (r ^ t) ^ 2 * ∑ a, x a ^ 2 := by
  induction t with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    have h := blk_op H fun a => ∑ b, (blk T ^ t) a b * x b
    have e : ∀ a, ∑ b, (blk T ^ (t + 1)) a b * x b = ∑ c, blk T a c * ∑ b, (blk T ^ t) c b * x b := by
      intro a
      simp only [pow_succ', Matrix.mul_apply, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun c _ => sum_congr rfl fun b _ => by ring
    simp only [e]
    refine h.trans ?_
    calc _ ≤ r ^ 2 * ((r ^ t) ^ 2 * ∑ a, x a ^ 2) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

theorem col_sq (b : Fin n ⊕ Fin n) : ∑ a, blk T a b ^ 2 ≤ wt T m b * A ^ 2 / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have sq : ∀ i j, T i j ^ 2 ≤ A ^ 2 / n ^ 2 := fun i j => by
    have := H.ent i j
    rw [← sq_abs, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rcases b with i | j <;> rw [Fintype.sum_sum_type]
  · simp only [blk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.transpose_apply, wt]
    split_ifs with h
    · calc _ ≤ ∑ _x : Fin n, A ^ 2 / (n : ℝ) ^ 2 := by simpa using sum_le_sum fun j (_ : j ∈ univ) => sq i j
        _ = _ := by simp; field_simp
    · push Not at h; simp [h]
  · simp only [blk, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, wt]
    have h1 : ∑ i, T i j ^ 2 ≤ ∑ i with ∃ j, T i j ≠ 0, A ^ 2 / (n : ℝ) ^ 2 := by
      rw [sum_filter]
      refine sum_le_sum fun i _ => ?_
      split_ifs with h
      · exact sq i j
      · push Not at h; simp [h]
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 : ((#{i | ∃ j, T i j ≠ 0} : ℕ) : ℝ) ≤ m := by exact_mod_cast H.supp
    calc _ ≤ ((#{i | ∃ j, T i j ≠ 0} : ℕ) : ℝ) * (A ^ 2 / (n : ℝ) ^ 2) := by simpa using h1
      _ ≤ m * (A ^ 2 / (n : ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp

theorem path (t : ℕ) (a b : Fin n ⊕ Fin n) :
    |(blk T ^ (t + 2)) a b| ≤ √(wt T m a) * √(wt T m b) * (A ^ 2 / n) * r ^ t := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have wa := wt0 H a; have wb := wt0 H b; have hr := H.r0
  have e : (blk T ^ (t + 2)) a b = ∑ c, blk T c a * ∑ d, (blk T ^ t) c d * blk T d b := by
    rw [show t + 2 = (t + 1) + 1 by ring, pow_succ', Matrix.mul_apply]
    refine sum_congr rfl fun c _ => ?_
    rw [pow_succ, Matrix.mul_apply, blk_symm T a c]
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun c => blk T c a) fun c => ∑ d, (blk T ^ t) c d * blk T d b
  rw [← e] at h1
  have h2 := pow_op H t fun d => blk T d b
  have h3 : ((blk T ^ (t + 2)) a b) ^ 2 ≤ (√(wt T m a) * √(wt T m b) * (A ^ 2 / n) * r ^ t) ^ 2 := by
    refine h1.trans ?_
    calc _ ≤ (wt T m a * A ^ 2 / n) * ((r ^ t) ^ 2 * (wt T m b * A ^ 2 / n)) :=
          mul_le_mul (col_sq H a) (h2.trans (mul_le_mul_of_nonneg_left (col_sq H b) (by positivity)))
            (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt wa, Real.sq_sqrt wb]; field_simp
  exact abs_le_of_sq_le_sq h3 (by positivity)

variable {l : ℝ} (l1 : 1 ≤ l) (lr : l * r < 1) (K : ℕ)
include l1 lr

theorem B_nrm (a b : Fin n ⊕ Fin n) :
    nrm K l (B (blk T) a b) ≤ |blk T a b| * l + √(wt T m a) * √(wt T m b) * (A ^ 2 / n) * (l ^ 2 / (1 - l * r)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have hr := H.r0
  have l0 : 0 < l := by linarith
  set q := √(wt T m a) * √(wt T m b) * (A ^ 2 / n) with hq
  have q0 : 0 ≤ q := by positivity
  have h1 : ∀ k, |PowerSeries.coeff (k + 2) (B (blk T) a b)| * l ^ (k + 2) ≤ q * l ^ 2 * (l * r) ^ k := by
    intro k
    rw [B, PowerSeries.coeff_mk, if_neg (by omega), abs_neg]
    have e : |((-blk T) ^ (k + 2)) a b| = |(blk T ^ (k + 2)) a b| := by
      rw [neg_pow]
      rcases neg_one_pow_eq_or (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (k + 2) with h | h <;> rw [h]
      · rw [one_mul]
      · rw [neg_one_mul, Matrix.neg_apply, abs_neg]
    rw [e]
    calc _ ≤ q * r ^ k * l ^ (k + 2) := by have := path H k a b; gcongr
      _ = _ := by rw [mul_pow, pow_add]; ring
  refine (nrm_mono_trunc (K := K) (K' := K + 1) (by omega) l0.le _).trans ?_
  rw [nrm, sum_range_succ', sum_range_succ']
  have h2 : ∑ k ∈ range K, |PowerSeries.coeff (k + 1 + 1) (B (blk T) a b)| * l ^ (k + 1 + 1) ≤ q * (l ^ 2 / (1 - l * r)) := by
    refine (sum_le_sum fun k _ => h1 k).trans ?_
    rw [← mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ q0
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h5 := mul_neg_geom_sum (l * r) K
    have h6 : 0 ≤ (l * r) ^ K := by positivity
    have h7 : 0 < 1 - l * r := by linarith
    rw [← one_div, le_div_iff₀ h7, mul_comm]; linarith
  have h3 : PowerSeries.coeff 0 (B (blk T) a b) = 0 := by simp [B]
  have h4 : PowerSeries.coeff (0 + 1) (B (blk T) a b) = blk T a b := by simp [B]
  rw [h3, h4]
  simp only [abs_zero, zero_mul, add_zero, zero_add, pow_one]
  linarith

theorem sqrt_wt (a : Fin n ⊕ Fin n) : √(wt T m a) * ∑ b, √(wt T m b) ≤ 2 * n * wt T m a := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have hm : (m : ℝ) ≤ n := by exact_mod_cast H.mn
  have hm0 : (0 : ℝ) ≤ m := by positivity
  set s := √((m : ℝ) / n) with hs
  have s2 : s * s = m / n := Real.mul_self_sqrt (by positivity)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s1 : s ≤ 1 := Real.sqrt_le_one.mpr (by rw [div_le_one hn]; exact hm)
  have m2 : (m : ℝ) = n * (s * s) := by rw [s2]; field_simp
  have h1 : ∑ b, √(wt T m b) ≤ m + n * s := by
    rw [Fintype.sum_sum_type]
    refine add_le_add ?_ (le_of_eq (by rw [hs]; simp only [wt, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]))
    have : ∀ i, √(wt T m (Sum.inl i)) = if ∃ j, T i j ≠ 0 then 1 else 0 := by
      intro i; simp only [wt]; split_ifs <;> simp
    simp only [this, sum_boole]
    exact_mod_cast H.supp
  refine (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans ?_
  rcases a with i | j
  · simp only [wt]; split_ifs
    · rw [Real.sqrt_one]; nlinarith
    · simp
  · simp only [wt]; rw [← hs, ← s2, m2]
    nlinarith [mul_nonneg hn.le (mul_nonneg s0 s0), mul_nonneg (mul_nonneg hn.le (mul_nonneg s0 s0)) (sub_nonneg.mpr s1)]

theorem abs_row (a : Fin n ⊕ Fin n) : ∑ b, |blk T a b| ≤ A * wt T m a := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have hA := H.A0
  rcases a with i | j <;> rw [Fintype.sum_sum_type]
  · simp only [blk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, wt, abs_zero, sum_const_zero, zero_add]
    split_ifs with h
    · calc _ ≤ ∑ _x : Fin n, A / (n : ℝ) := sum_le_sum fun j _ => H.ent i j
        _ = _ := by simp; field_simp
    · push Not at h; simp [h]
  · simp only [blk, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, wt, abs_zero, sum_const_zero, add_zero,
      Matrix.transpose_apply]
    have h1 : ∑ i, |T i j| ≤ ∑ i with ∃ j, T i j ≠ 0, A / (n : ℝ) := by
      rw [sum_filter]
      refine sum_le_sum fun i _ => ?_
      split_ifs with h
      · exact H.ent i j
      · push Not at h; simp [h]
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 : ((#{i | ∃ j, T i j ≠ 0} : ℕ) : ℝ) ≤ m := by exact_mod_cast H.supp
    calc _ ≤ ((#{i | ∃ j, T i j ≠ 0} : ℕ) : ℝ) * (A / (n : ℝ)) := h1
      _ ≤ m * (A / (n : ℝ)) := by gcongr
      _ = _ := by ring

theorem pre : Pre (blk T) K l (cst A r l) n (wt T m) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have hA := H.A0; have hr := H.r0
  have l0 : 0 < l := by linarith
  have d0 : 0 < 1 - l * r := by linarith
  set d := l ^ 2 / (1 - l * r) with hd
  have dp : 0 < d := by positivity
  have hc : cst A r l = A * l + 2 * A ^ 2 * d + 1 := by rw [cst, hd]; ring
  have w01 : ∀ a, √(wt T m a) ≤ 1 := fun a => Real.sqrt_le_one.mpr (wt1 H a)
  have hB := B_nrm H l1 lr K
  refine ⟨l0.le, ?_, hn, blk_symm T, blk_row H, wt0 H, wt1 H, ?_, ?_, ?_⟩
  · rw [hc]; have : 0 < A * l := by positivity
    have : 0 < 2 * A ^ 2 * d := by positivity
    linarith
  · intro a b
    refine (hB a b).trans ?_
    have h1 : |blk T a b| ≤ A / n := by
      have h0 : 0 ≤ A / n := by positivity
      rcases a with i | i <;> rcases b with j | j <;> simp [blk, H.ent, h0]
    have h2 : √(wt T m a) * √(wt T m b) ≤ 1 := mul_le_one₀ (w01 a) (Real.sqrt_nonneg _) (w01 b)
    calc _ ≤ A / n * l + 1 * (A ^ 2 / n) * d := by gcongr
      _ = (A * l + A ^ 2 * d) / n := by ring
      _ ≤ _ := by
        rw [hc]; refine div_le_div_of_nonneg_right ?_ hn.le
        have : 0 < A ^ 2 * d := by positivity
        linarith
  · intro a
    refine (sum_le_sum fun b _ => hB a b).trans ?_
    rw [sum_add_distrib, ← sum_mul]
    have e : ∑ b, √(wt T m a) * √(wt T m b) * (A ^ 2 / n) * d = (√(wt T m a) * ∑ b, √(wt T m b)) * (A ^ 2 / n * d) := by
      rw [mul_sum, sum_mul]; exact sum_congr rfl fun b _ => by ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_right (abs_row H l1 lr a) l0.le
    have h2 := mul_le_mul_of_nonneg_right (sqrt_wt H l1 lr a) (show 0 ≤ A ^ 2 / n * d by positivity)
    have h3 := wt0 H a
    calc _ ≤ A * wt T m a * l + 2 * n * wt T m a * (A ^ 2 / n * d) := add_le_add h1 h2
      _ = (A * l + 2 * A ^ 2 * d) * wt T m a := by field_simp
      _ ≤ _ := by rw [hc]; exact mul_le_mul_of_nonneg_right (by linarith) h3
  · intro a
    refine (hB a a).trans ?_
    have h1 : blk T a a = 0 := by rcases a with i | i <;> simp [blk]
    have h3 := wt0 H a
    rw [h1, Real.mul_self_sqrt h3]
    calc _ = (A ^ 2 * d) * wt T m a / n := by rw [abs_zero]; ring
      _ ≤ _ := by
        rw [hc]; refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h3) hn.le
        have : 0 < A ^ 2 * d := by positivity
        have : 0 < A * l := by positivity
        linarith

theorem small (hK : 512 * cst A r l ^ 3 * K ≤ n) : Small (blk T) K l (cst A r l) n (wt T m) := ⟨pre H l1 lr K, hK⟩

end DiagonalExpansion
