module

public import Review.DiagonalExpansionProof.Main

@[expose] public section

/-! # The resolvent in quadratic mean

With S = blk T, |S| ≤ r < 1 and B = S (1 + S)^(-1): the off-diagonal part of B is S up to an error of squared size tr S^4,
the diagonal is that of -S^2 up to an error of total size tr S^4. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalLog
open Finset DiagonalExpansion
open scoped Classical

variable {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {A r : ℝ}

/-- (1 + S)^(-1). -/
def Rm (T : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (1 + blk T)⁻¹

/-- tr S^4 as a sum of squares. -/
def t4 (T : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ a, ∑ b, (blk T ^ 2) a b ^ 2

theorem t4_nonneg : 0 ≤ t4 T := by rw [t4]; positivity

theorem symT : (blk T).transpose = blk T := by ext a b; exact blk_symm T b a

variable (H : Good T m A r)
include H

theorem lower (x : Fin n ⊕ Fin n → ℝ) :
    (1 - r) ^ 2 * ∑ a, x a ^ 2 ≤ ∑ a, (x a + ∑ b, blk T a b * x b) ^ 2 := by
  have r0 := H.r0; have r1 := H.r1
  have h1 := blk_op H x
  set y := fun a => ∑ b, blk T a b * x b with hy
  have h2 : 0 ≤ ∑ a, (y a + r * x a) ^ 2 := by positivity
  have e2 : ∑ a, (y a + r * x a) ^ 2 = ∑ a, y a ^ 2 + 2 * r * ∑ a, y a * x a + r ^ 2 * ∑ a, x a ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun a _ => by ring
  have h1' : ∑ a, y a ^ 2 ≤ r ^ 2 * ∑ a, x a ^ 2 := h1
  have h3 : -(r * ∑ a, x a ^ 2) ≤ ∑ a, y a * x a := by
    rw [e2] at h2
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_left hc (show 0 < 2 * r by linarith)
    nlinarith
  have h4 : ∑ a, (x a + y a - (1 - r) * x a) ^ 2 = ∑ a, (x a + y a) ^ 2 - 2 * (1 - r) * (∑ a, x a ^ 2 + ∑ a, y a * x a) + (1 - r) ^ 2 * ∑ a, x a ^ 2 := by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun a _ => by ring
  have h5 : 0 ≤ ∑ a, (x a + y a - (1 - r) * x a) ^ 2 := by positivity
  have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * (1 - r) by linarith)
  rw [h4] at h5
  show _ ≤ ∑ a, (x a + y a) ^ 2
  nlinarith

theorem unitS : (1 + blk T) * Rm T = 1 ∧ Rm T * (1 + blk T) = 1 := by
  have r1 := H.r1
  have hd : (1 + blk T).det ≠ 0 := by
    intro h
    obtain ⟨x, x0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have h1 := lower H x
    have h2 : ∑ a, (x a + ∑ b, blk T a b * x b) ^ 2 = 0 := by
      refine sum_eq_zero fun a _ => ?_
      have := congrFun hx a
      rw [Matrix.add_mulVec, Matrix.one_mulVec] at this
      have h3 : x a + ∑ b, blk T a b * x b = 0 := this
      rw [h3]; ring
    rw [h2] at h1
    have h3 : 0 < (1 - r) ^ 2 := by have : 0 < 1 - r := by linarith
                                    positivity
    have h4 : ∑ a, x a ^ 2 ≤ 0 := by
      by_contra hc; push Not at hc
      have := mul_pos h3 hc; linarith
    apply x0
    funext a
    have h5 := single_le_sum (fun a _ => sq_nonneg (x a)) (mem_univ a)
    have : x a ^ 2 = 0 := le_antisymm (by simpa using h5.trans h4) (sq_nonneg _)
    simpa using this
  have hu : IsUnit (1 + blk T).det := isUnit_iff_ne_zero.mpr hd
  exact ⟨Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩

/-- The resolvent has norm at most 1/(1-r). -/
theorem R_op (y : Fin n ⊕ Fin n → ℝ) : ∑ a, (∑ b, Rm T a b * y b) ^ 2 ≤ (1 / (1 - r)) ^ 2 * ∑ a, y a ^ 2 := by
  have r1 := H.r1
  have h := lower H fun a => ∑ b, Rm T a b * y b
  have e : ∀ a, ∑ b, Rm T a b * y b + ∑ b, blk T a b * ∑ c, Rm T b c * y c = y a := by
    intro a
    have h1 := congrFun (congrArg (fun M => Matrix.mulVec M y) (unitS H).1) a
    simp only [Matrix.one_mulVec] at h1
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at h1
    exact h1
  simp only [e] at h
  have : 0 < 1 - r := by linarith
  rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith

theorem R_pair (y : Fin n ⊕ Fin n → ℝ) : |∑ a, y a * ∑ b, Rm T a b * y b| ≤ (1 / (1 - r)) * ∑ a, y a ^ 2 := by
  have r1 := H.r1
  have h := R_op H y
  have k0 : 0 < 1 / (1 - r) := by have : 0 < 1 - r := by linarith
                                  positivity
  set k := 1 / (1 - r) with hk
  set z := fun a => ∑ b, Rm T a b * y b with hz
  have cs := sum_mul_sq_le_sq_mul_sq univ y z
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine cs.trans ?_
  calc _ ≤ (∑ a, y a ^ 2) * (k ^ 2 * ∑ a, y a ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem commS : blk T * Rm T = Rm T * blk T := by
  obtain ⟨h1, h2⟩ := unitS H
  rw [Matrix.add_mul, Matrix.one_mul] at h1
  rw [Matrix.mul_add, Matrix.mul_one] at h2
  have : Rm T + blk T * Rm T = Rm T + Rm T * blk T := by rw [h1, h2]
  exact add_left_cancel this

theorem step1 : blk T * Rm T = blk T - blk T ^ 2 * Rm T := by
  obtain ⟨h1, h2⟩ := unitS H
  have := congrArg (fun M => blk T * M) h1
  simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one] at this
  rw [sq, Matrix.mul_assoc]; rw [eq_sub_iff_add_eq]; exact this

theorem Bf_eq : Bf T = blk T * Rm T := rfl

/-- B - S. -/
theorem F_eq : Bf T - blk T = -(Rm T * blk T ^ 2) := by
  rw [Bf_eq H, step1 H, sq, ← Matrix.mul_assoc, ← commS H, Matrix.mul_assoc, Matrix.mul_assoc, ← commS H]; abel

theorem F_frob : ∑ a, ∑ b, (Bf T - blk T) a b ^ 2 ≤ (1 / (1 - r)) ^ 2 * t4 T := by
  rw [F_eq H, t4, sum_comm, sum_comm (f := fun a b => (blk T ^ 2) a b ^ 2), mul_sum]
  refine sum_le_sum fun b _ => ?_
  have := R_op H fun c => (blk T ^ 2) c b
  refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) this
  rw [Matrix.neg_apply, neg_sq, Matrix.mul_apply]

/-- The error on the diagonal. -/
def er (T : Matrix (Fin n) (Fin n) ℝ) (a : Fin n ⊕ Fin n) : ℝ := Bf T a a + (blk T ^ 2) a a

omit H in
theorem odd_diag (a : Fin n ⊕ Fin n) : blk T a a = 0 ∧ (blk T ^ 3) a a = 0 := by
  have h : blk T ^ 2 = Matrix.fromBlocks (T * T.transpose) 0 0 (T.transpose * T) := by
    rw [sq, blk, Matrix.fromBlocks_multiply]; simp
  constructor
  · rcases a with i | i <;> simp [blk]
  · rw [show 3 = 2 + 1 by rfl, pow_succ, h, blk, Matrix.fromBlocks_multiply]
    rcases a with i | i <;> simp

theorem er_eq (a : Fin n ⊕ Fin n) : er T a = -∑ b, (blk T ^ 2) b a * ∑ c, Rm T b c * (blk T ^ 2) c a := by
  have h1 := step1 H
  have c := commS H
  have h2 : blk T ^ 2 * Rm T = blk T ^ 2 - blk T ^ 3 + blk T ^ 2 * Rm T * blk T ^ 2 := by
    generalize blk T = S at *
    generalize Rm T = R at *
    have c2 : R * S ^ 2 = S ^ 2 * R := by
      rw [sq, ← mul_assoc, ← c, mul_assoc, ← c, mul_assoc]
    have e2 : S ^ 2 * R = S ^ 2 - S ^ 3 * R := by
      calc _ = S * (S * R) := by noncomm_ring
        _ = _ := by rw [h1]; noncomm_ring
    have e3 : S ^ 3 * R = S ^ 3 - S ^ 4 * R := by
      calc _ = S ^ 2 * (S * R) := by noncomm_ring
        _ = _ := by rw [h1]; noncomm_ring
    rw [mul_assoc, c2, e2, e3]
    have e4 : S ^ 2 * (S ^ 2 - (S ^ 3 - S ^ 4 * R)) = S ^ 4 * R := by
      calc _ = S ^ 2 * (S ^ 2 * R) := by rw [e2, e3]
        _ = _ := by noncomm_ring
    rw [e4]; abel
  have h3 : Bf T a a + (blk T ^ 2) a a = -(blk T ^ 2 * Rm T * blk T ^ 2) a a := by
    have q := congrFun (congrFun h2 a) a
    rw [Matrix.add_apply, Matrix.sub_apply] at q
    rw [Bf_eq H, h1, Matrix.sub_apply, q]
    rw [(odd_diag a).1, (odd_diag a).2]; ring
  rw [er, h3, Matrix.mul_assoc, Matrix.mul_apply]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  have hs : (blk T ^ 2) a b = (blk T ^ 2) b a := by
    have : (blk T ^ 2).transpose = blk T ^ 2 := by rw [Matrix.transpose_pow, symT]
    exact congrFun (congrFun this b) a
  rw [hs, Matrix.mul_apply]

theorem er_sum : ∑ a, |er T a| ≤ 1 / (1 - r) * t4 T := by
  rw [t4, sum_comm, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [er_eq H, abs_neg]
  exact R_pair H fun b => (blk T ^ 2) b a

/-- The pairing of S with B - S. -/
theorem SF : ∑ a, ∑ b, blk T a b * (Bf T - blk T) a b = -∑ a, er T a := by
  have h : ∑ a, ∑ b, blk T a b * (Bf T - blk T) a b = ((Bf T - blk T) * blk T).trace := by
    rw [Matrix.trace]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun b _ => by rw [blk_symm T b a]; ring
  have h1 : (Bf T - blk T) * blk T = blk T - Bf T - blk T ^ 2 := by
    rw [Matrix.sub_mul, Bf_eq H, ← sq, commS H, Matrix.mul_assoc, ← sq]
    have := step1 H
    have c : blk T ^ 2 * Rm T = Rm T * blk T ^ 2 := by
      rw [sq, Matrix.mul_assoc, commS H, ← Matrix.mul_assoc, commS H, Matrix.mul_assoc]
    rw [← commS H, this, c]; abel
  rw [h, h1, Matrix.trace, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.sub_apply, Matrix.sub_apply, (odd_diag a).1, er]; ring

theorem B_kernel (x : Fin n ⊕ Fin n → ℝ) (hx : ∀ a, ∑ b, blk T a b * x b = 0) (a : Fin n ⊕ Fin n) : ∑ b, Bf T a b * x b = 0 := by
  have h : (Bf T).mulVec x = 0 := by
    rw [Bf_eq H, commS H, ← Matrix.mulVec_mulVec]
    have : (blk T).mulVec x = 0 := funext hx
    rw [this, Matrix.mulVec_zero]
  exact congrFun h a

theorem B_symm (a b : Fin n ⊕ Fin n) : Bf T a b = Bf T b a := by
  have : (Bf T).transpose = Bf T := by
    rw [Bf_eq H, Matrix.transpose_mul, symT, Rm, Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one, symT]
    exact (commS H).symm
  exact congrFun (congrFun this b) a

end DiagonalLog
