module

public import Review.DiagonalSecondProof.Value

@[expose] public section

/-! # Close tables have close traces

With ε = |T - T'|_F: |t4 - t4'| ≤ c s^2 ε, |t6 - t6'| ≤ c s^4 ε, |K3 - K3'| ≤ c s^4 ε. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalGiven
open Finset DiagonalExpansion DiagonalLog DiagonalSecond
open scoped Classical

section frob
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Frobenius norm. -/
def fr (M : Matrix V V ℝ) : ℝ := √(∑ i, ∑ j, M i j ^ 2)

theorem fr0 (M : Matrix V V ℝ) : 0 ≤ fr M := Real.sqrt_nonneg _
theorem fr_sq (M : Matrix V V ℝ) : fr M ^ 2 = ∑ i, ∑ j, M i j ^ 2 := Real.sq_sqrt (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _)

theorem fr_le {M : Matrix V V ℝ} {c : ℝ} (c0 : 0 ≤ c) (h : ∑ i, ∑ j, M i j ^ 2 ≤ c ^ 2) : fr M ≤ c := Real.sqrt_le_iff.mpr ⟨c0, h⟩

theorem fr_t (M : Matrix V V ℝ) : fr M.transpose = fr M := by rw [fr, fr, sum_comm]; rfl

/-- Cauchy-Schwarz. -/
theorem fr_cs (M N : Matrix V V ℝ) : ∑ i, ∑ j, |M i j| * |N i j| ≤ fr M * fr N := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V)) (fun p => |M p.1 p.2|) (fun p => |N p.1 p.2|)
  simp only [Fintype.sum_prod_type, sq_abs] at h
  rw [← fr_sq, ← fr_sq, ← mul_pow] at h
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h (mul_nonneg (fr0 _) (fr0 _)))

theorem tr_cs (M N : Matrix V V ℝ) : |(M * N).trace| ≤ fr M * fr N := by
  rw [← fr_t N]
  refine le_trans ?_ (fr_cs M N.transpose)
  rw [Matrix.trace]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]; rfl

theorem fr_add (M N : Matrix V V ℝ) : fr (M + N) ≤ fr M + fr N := by
  refine fr_le (add_nonneg (fr0 _) (fr0 _)) ?_
  have h := fr_cs M N
  have e : ∑ i, ∑ j, (M + N) i j ^ 2 ≤ ∑ i, ∑ j, (M i j ^ 2 + 2 * (|M i j| * |N i j|) + N i j ^ 2) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [Matrix.add_apply, ← abs_mul]; nlinarith [le_abs_self (M i j * N i j)]
  refine e.trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  rw [← fr_sq, ← fr_sq]; nlinarith

/-- Multiplication by a matrix of operator norm at most r. -/
theorem fr_mul {S M : Matrix V V ℝ} {r : ℝ} (r0 : 0 ≤ r) (h : ∀ x : V → ℝ, ∑ i, (∑ j, S i j * x j) ^ 2 ≤ r ^ 2 * ∑ j, x j ^ 2) :
    fr (S * M) ≤ r * fr M := by
  refine fr_le (mul_nonneg r0 (fr0 _)) ?_
  rw [mul_pow, fr_sq, sum_comm, sum_comm (f := fun i j => M i j ^ 2), mul_sum]
  exact sum_le_sum fun j _ => by simpa [Matrix.mul_apply] using h fun k => M k j

theorem fr_mul' {S M : Matrix V V ℝ} {r : ℝ} (r0 : 0 ≤ r) (sy : S.transpose = S) (h : ∀ x : V → ℝ, ∑ i, (∑ j, S i j * x j) ^ 2 ≤ r ^ 2 * ∑ j, x j ^ 2) :
    fr (M * S) ≤ r * fr M := by
  rw [← fr_t, Matrix.transpose_mul, sy, ← fr_t M]; exact fr_mul r0 h

end frob

variable {A : ℝ} {x : Ctx}

/-- |T - T'|_F. -/
def dist2 (x : Ctx) (T' : Matrix (Fin x.n) (Fin x.n) ℝ) : ℝ := √(∑ i, ∑ j, (x.T i j - T' i j) ^ 2)

theorem fr_blk (x : Ctx) (T' : Matrix (Fin x.n) (Fin x.n) ℝ) : fr (blk x.T - blk T') ≤ 2 * dist2 x T' := by
  refine fr_le (by unfold dist2; positivity) ?_
  rw [mul_pow, dist2, Real.sq_sqrt (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _), Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, blk, Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.transpose_apply, sub_self]
  rw [sum_comm (f := fun x_1 y => (x.T y x_1 - T' y x_1) ^ 2) |>.symm] 
  have : 0 ≤ ∑ i, ∑ j, (x.T i j - T' i j) ^ 2 := by positivity
  simp
  have e : ∑ i, ∑ j, (x.T j i - T' j i) ^ 2 = ∑ i, ∑ j, (x.T i j - T' i j) ^ 2 := sum_comm
  linarith

theorem fr_S2 (h : Ok A x) : fr (x.S ^ 2) ≤ 2 * A ^ 2 * x.s := by
  have hs := h.s0; have hA := h.A1
  refine fr_le (by positivity) ((sum_le_sum fun i _ => S2_row h i).trans ?_)
  rw [card_V h]
  have := h.ns
  calc _ = 2 * A ^ 4 * x.s ^ 2 * (x.n * x.s ^ 2) := by ring
    _ ≤ _ := by rw [this]; nlinarith [show 0 ≤ A ^ 4 * x.s ^ 2 by positivity]

theorem S2_abs (h : Ok A x) (i j : x.V) : |(x.S ^ 2) i j| ≤ (A * x.s) ^ 2 := by
  have h1 := (single_le_sum (f := fun j => (x.S ^ 2) i j ^ 2) (fun _ _ => by positivity) (mem_univ j)).trans (pow_row h 1 i)
  exact abs_le_of_sq_le_sq (h1.trans (le_of_eq (by ring))) (by positivity)

theorem close (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : Ctx) (T' : Matrix (Fin x.n) (Fin x.n) ℝ), Ok A x → Ok A (tab x T') →
    |tS x 4 - tS (tab x T') 4| ≤ c * (x.s ^ 2 * dist2 x T') ∧ |tS x 6 - tS (tab x T') 6| ≤ c * (x.s ^ 4 * dist2 x T') ∧
    |K3 x - K3 (tab x T')| ≤ c * (x.s ^ 4 * dist2 x T') := by
  refine ⟨100 * |A| ^ 5 + 100 * |A| ^ 3, by positivity, fun x T' hx hy => ?_⟩
  have hs := hx.s0; have hA := hx.A1
  rw [abs_of_nonneg (by linarith : 0 ≤ A)]
  have ox := fun y => blk_op hx.good y
  have oy := fun y => blk_op hy.good y
  have fx := fr_S2 hx
  have fy : fr (blk T' ^ 2) ≤ 2 * A ^ 2 * x.s := fr_S2 hy
  have ax := S2_abs hx
  have ay : ∀ i j, |(blk T' ^ 2) i j| ≤ (A * x.s) ^ 2 := S2_abs hy
  have b := fr_blk x T'
  set ε := dist2 x T' with hε
  have ε0 : 0 ≤ ε := Real.sqrt_nonneg _
  change ∀ y, _ ≤ (A * x.s) ^ 2 * _ at ox
  change ∀ y : x.V → ℝ, ∑ a, (∑ b, blk T' a b * y b) ^ 2 ≤ (A * x.s) ^ 2 * _ at oy
  have r0 : 0 ≤ A * x.s := by positivity
  change fr (blk x.T ^ 2) ≤ _ at fx
  change ∀ i j, |(blk x.T ^ 2) i j| ≤ _ at ax
  have t1 : tS x 4 = (blk x.T ^ 4).trace := rfl
  have t2 : tS (tab x T') 4 = (blk T' ^ 4).trace := rfl
  have t3 : tS x 6 = (blk x.T ^ 6).trace := rfl
  have t4 : tS (tab x T') 6 = (blk T' ^ 6).trace := rfl
  have t5 : K3 x = ∑ i, ∑ j, (blk x.T ^ 2) i j ^ 3 := rfl
  have t6 : K3 (tab x T') = ∑ i, ∑ j, (blk T' ^ 2) i j ^ 3 := rfl
  rw [t1, t2, t3, t4, t5, t6]
  have sx : (blk x.T).transpose = blk x.T := symT
  have sy : (blk T').transpose = blk T' := symT
  set S := blk x.T
  set S' := blk T'
  have f2 : ∀ M, fr (S ^ 2 * M) ≤ (A * x.s) ^ 2 * fr M := fun M => by
    rw [pow_two, mul_assoc]
    calc _ ≤ A * x.s * fr (S * M) := fr_mul r0 ox
      _ ≤ A * x.s * (A * x.s * fr M) := by gcongr; exact fr_mul r0 ox
      _ = _ := by ring
  have f2' : ∀ M, fr (S' ^ 2 * M) ≤ (A * x.s) ^ 2 * fr M := fun M => by
    rw [pow_two, mul_assoc]
    calc _ ≤ A * x.s * fr (S' * M) := fr_mul r0 oy
      _ ≤ A * x.s * (A * x.s * fr M) := by gcongr; exact fr_mul r0 oy
      _ = _ := by ring
  have D : fr (S ^ 2 - S' ^ 2) ≤ 4 * A * (x.s * ε) := by
    rw [show S ^ 2 - S' ^ 2 = S * (S - S') + (S - S') * S' by noncomm_ring]
    refine (fr_add _ _).trans ?_
    calc _ ≤ A * x.s * fr (S - S') + A * x.s * fr (S - S') := add_le_add (fr_mul r0 ox) (fr_mul' r0 sy oy)
      _ ≤ A * x.s * (2 * ε) + A * x.s * (2 * ε) := by gcongr
      _ = _ := by ring
  set P := S ^ 2 with hP
  set P' := S' ^ 2 with hP'
  have D0 := fr0 (P - P')
  have A3 : 0 ≤ A ^ 3 * (x.s ^ 2 * ε) := by positivity
  have A5 : 0 ≤ A ^ 5 * (x.s ^ 4 * ε) := by positivity
  have A3' : 0 ≤ A ^ 3 * (x.s ^ 4 * ε) := by positivity
  have A5' : 0 ≤ A ^ 5 * (x.s ^ 2 * ε) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have e : (S ^ 4).trace - (S' ^ 4).trace = ((P - P') * P).trace + ((P - P') * P').trace := by
      have : (P' * (P - P')).trace = ((P - P') * P').trace := Matrix.trace_mul_comm _ _
      rw [← this, ← Matrix.trace_sub, ← Matrix.trace_add]; congr 1; rw [hP, hP']; noncomm_ring
    rw [e]
    calc _ ≤ fr (P - P') * fr P + fr (P - P') * fr P' := (abs_add_le _ _).trans (add_le_add (tr_cs _ _) (tr_cs _ _))
      _ ≤ 4 * A * (x.s * ε) * (2 * A ^ 2 * x.s) + 4 * A * (x.s * ε) * (2 * A ^ 2 * x.s) := by gcongr <;> exact fr0 _
      _ = 16 * (A ^ 3 * (x.s ^ 2 * ε)) := by ring
      _ ≤ _ := by nlinarith
  · have e : (S ^ 6).trace - (S' ^ 6).trace = ((P - P') * (P * P)).trace + ((P - P') * (P * P')).trace + ((P - P') * (P' * P')).trace := by
      have k1 : (P' * ((P - P') * P)).trace = ((P - P') * (P * P')).trace := by rw [Matrix.trace_mul_comm, mul_assoc]
      have k2 : (P' * P' * (P - P')).trace = ((P - P') * (P' * P')).trace := Matrix.trace_mul_comm _ _
      rw [← k1, ← k2, ← Matrix.trace_sub, ← Matrix.trace_add, ← Matrix.trace_add]; congr 1; rw [hP, hP']; noncomm_ring
    rw [e]
    have g1 : fr (P * P) ≤ (A * x.s) ^ 2 * (2 * A ^ 2 * x.s) := (f2 P).trans (by gcongr)
    have g2 : fr (P * P') ≤ (A * x.s) ^ 2 * (2 * A ^ 2 * x.s) := (f2 P').trans (by gcongr)
    have g3 : fr (P' * P') ≤ (A * x.s) ^ 2 * (2 * A ^ 2 * x.s) := (f2' P').trans (by gcongr)
    set G := (A * x.s) ^ 2 * (2 * A ^ 2 * x.s) with hG
    calc _ ≤ fr (P - P') * fr (P * P) + fr (P - P') * fr (P * P') + fr (P - P') * fr (P' * P') :=
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (tr_cs _ _) (tr_cs _ _))) (tr_cs _ _))
      _ ≤ 4 * A * (x.s * ε) * G + 4 * A * (x.s * ε) * G + 4 * A * (x.s * ε) * G := by gcongr <;> exact fr0 _
      _ = 24 * (A ^ 5 * (x.s ^ 4 * ε)) := by rw [hG]; ring
      _ ≤ _ := by nlinarith
  · rw [← sum_sub_distrib]
    simp only [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans ?_)
    have e : ∀ i j, |P i j ^ 3 - P' i j ^ 3| ≤ 2 * (A * x.s) ^ 2 * (|(P - P') i j| * |P i j| + |(P - P') i j| * |P' i j|) := by
      intro i j
      have a1 := ax i j; have a2 := ay i j
      rw [show P i j ^ 3 - P' i j ^ 3 = (P - P') i j * (P i j * P i j + P i j * P' i j + P' i j * P' i j) by rw [Matrix.sub_apply]; ring, abs_mul]
      have q : |P i j * P i j + P i j * P' i j + P' i j * P' i j| ≤ 2 * (A * x.s) ^ 2 * (|P i j| + |P' i j|) := by
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        rw [abs_mul, abs_mul, abs_mul]
        nlinarith [abs_nonneg (P i j), abs_nonneg (P' i j)]
      calc _ ≤ |(P - P') i j| * (2 * (A * x.s) ^ 2 * (|P i j| + |P' i j|)) := by gcongr
        _ = _ := by ring
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => e i j).trans ?_
    simp only [← mul_sum, sum_add_distrib]
    calc _ ≤ 2 * (A * x.s) ^ 2 * (fr (P - P') * fr P + fr (P - P') * fr P') := by gcongr <;> exact fr_cs _ _
      _ ≤ 2 * (A * x.s) ^ 2 * (4 * A * (x.s * ε) * (2 * A ^ 2 * x.s) + 4 * A * (x.s * ε) * (2 * A ^ 2 * x.s)) := by gcongr <;> exact fr0 _
      _ = 32 * (A ^ 5 * (x.s ^ 4 * ε)) := by ring
      _ ≤ _ := by nlinarith

end DiagonalGiven
