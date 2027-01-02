module

public import Review.ExpansionProof.LinkDefs

@[expose] public section

/-!
# Removing a sign border in rectangular dimensions

The square normalization in FiniteMath.Corank.Normalize extends to a
rectangle. Here true denotes the positive sign. The parity of the four
corners of each rectangle through the origin is still its interior bit.
The normalized matrix and its bit interior have isomorphic right kernels.
-/

noncomputable section
namespace FiniteMath.Boundary.Links.Border

open Matrix

variable {m n : ℕ}

/-- The border is the first column and the first row without the corner. -/
abbrev Edge (m n : ℕ) := (Fin (m+1) → Bool) × (Fin n → Bool)

def edge (x : Fin (m+1) → Fin (n+1) → Bool) : Edge m n :=
  (fun i => x i 0, fun j => x 0 j.succ)

def interior (x : Fin (m+1) → Fin (n+1) → Bool) : Fin m → Fin n → Bool :=
  fun i j => x i.succ j.succ ^^ (x i.succ 0 ^^ (x 0 0 ^^ x 0 j.succ))

private def sign (x : Bool) : ℝ := if x then 1 else -1

private theorem sign_sq (x : Bool) : sign x * sign x = 1 := by
  cases x <;> simp [sign]

private theorem sign_ne (x : Bool) : sign x ≠ 0 := by
  cases x <;> simp [sign]

private theorem parity (a b c d : Bool) :
    sign b * sign a * (sign c * sign d) =
      1 - 2 * (if a ^^ (b ^^ (c ^^ d)) then 1 else 0) := by
  have h : (1:ℝ)-2 = -1 := by
    rw [← one_add_one_eq_two, ← sub_sub, sub_self, zero_sub]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [sign, h]

/-- All entries along the new top and left edges equal one. -/
def framed (B : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin (m+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => Fin.cases 1 (fun s => Fin.cases 1 (fun t => 1 - 2 * B s t) j) i

private theorem normalize (x : Fin (m+1) → Fin (n+1) → Bool) :
    diagonal (fun i => sign (x i 0)) * array false x *
      diagonal (fun j => sign (x 0 0) * sign (x 0 j)) =
        framed (array true (interior x)) := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  change sign (x i 0) * sign (x i j) * (sign (x 0 0) * sign (x 0 j)) = _
  cases i using Fin.cases with
  | zero => rw [mul_mul_mul_comm, sign_sq, sign_sq, one_mul]; rfl
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [sign_sq, sign_sq, one_mul]; rfl
    | succ j => exact parity _ _ _ _

variable (B : Matrix (Fin m) (Fin n) ℝ)

private theorem framed_row (v : Fin (n+1) → ℝ) (i : Fin m) :
    (framed B *ᵥ v) i.succ = (framed B *ᵥ v) 0 - 2 * (B *ᵥ Fin.tail v) i := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, framed, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, one_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc,
    Finset.mul_sum, Fin.tail, add_sub_assoc]

private theorem framed_ker (v : Fin (n+1) → ℝ) :
    v ∈ (framed B).mulVecLin.ker ↔
      v 0 = -(∑ j : Fin n, v j.succ) ∧ Fin.tail v ∈ B.mulVecLin.ker := by
  have first : (framed B *ᵥ v) 0 = 0 ↔ v 0 = -(∑ j : Fin n, v j.succ) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, framed, Matrix.of_apply,
      Fin.cases_zero, one_mul, eq_neg_iff_add_eq_zero]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    refine ⟨first.mp (congrFun hv 0), ?_⟩
    funext i
    have hi := congrFun hv i.succ
    rw [framed_row, hv, Pi.zero_apply, Pi.zero_apply, zero_sub, neg_eq_zero,
      mul_eq_zero, or_iff_right two_ne_zero] at hi
    exact hi
  · rintro ⟨hs, ht⟩
    funext i
    cases i using Fin.cases with
    | zero => exact first.mpr hs
    | succ i => rw [framed_row, first.mpr hs, ht, Pi.zero_apply, mul_zero, sub_zero, Pi.zero_apply]

/-- The first coordinate is determined by the sum of the remaining ones. -/
private def kernelEquiv : (framed B).mulVecLin.ker ≃ₗ[ℝ] B.mulVecLin.ker where
  toFun v := ⟨Fin.tail v.val, ((framed_ker B v.val).mp v.property).2⟩
  invFun w := ⟨Fin.cons (-(∑ j, w.val j)) w.val, by
    rw [framed_ker B, Fin.cons_zero, Fin.tail_cons]
    simp only [Fin.cons_succ, w.property, and_self]⟩
  left_inv v := by
    apply Subtype.ext
    change Fin.cons (-(∑ j : Fin n, v.val j.succ)) (Fin.tail v.val) = v.val
    rw [← ((framed_ker B v.val).mp v.property).1, Fin.cons_self_tail]
  right_inv w := by
    apply Subtype.ext
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_framed : (framed B).rank = B.rank + 1 := by
  have hb := (framed B).mulVecLin.finrank_range_add_finrank_ker
  have hi := B.mulVecLin.finrank_range_add_finrank_ker
  rw [(kernelEquiv B).finrank_eq, Module.finrank_pi, Fintype.card_fin] at hb
  rw [Module.finrank_pi, Fintype.card_fin] at hi
  simp only [← Matrix.finrank_range_mulVecLin]
  omega

/-- No positivity assumption on either interior dimension is needed. -/
theorem rank_sign (x : Fin (m+1) → Fin (n+1) → Bool) :
    (array false x).rank = (array true (interior x)).rank + 1 := by
  rw [← rank_framed, ← normalize, rank_mul_eq_left_of_det_ne_zero,
    rank_mul_eq_right_of_det_ne_zero]
  · rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => sign_ne _
  · rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => mul_ne_zero (sign_ne _) (sign_ne _)

end FiniteMath.Boundary.Links.Border
end
