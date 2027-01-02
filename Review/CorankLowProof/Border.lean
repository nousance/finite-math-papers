module

public import Review.CorankLowProof.Errors
public import Review.CorankExtraProof.Laws

@[expose] public section

/-! # The border identity for rectangles -/

noncomputable section
namespace CorankLow

open Finset Matrix
open scoped Classical

variable {m n : ℕ}

/-- The first row and column are all ones. -/
def bordered (B : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => Fin.cases 1 (fun s => Fin.cases 1 (fun t => 1 - 2 * B s t) j) i

variable (B : Matrix (Fin m) (Fin n) ℝ)

theorem bordered_row (v : Fin (n + 1) → ℝ) (i : Fin m) :
    (bordered B *ᵥ v) i.succ = (bordered B *ᵥ v) 0 - 2 * (B *ᵥ Fin.tail v) i := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, bordered, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, one_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc,
    Finset.mul_sum, Fin.tail, add_sub_assoc]

theorem mem_bordered_ker (v : Fin (n + 1) → ℝ) :
    v ∈ (bordered B).mulVecLin.ker ↔
      v 0 = -(∑ j : Fin n, v j.succ) ∧ Fin.tail v ∈ B.mulVecLin.ker := by
  have first : (bordered B *ᵥ v) 0 = 0 ↔ v 0 = -(∑ j : Fin n, v j.succ) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, bordered, Matrix.of_apply,
      Fin.cases_zero, one_mul, eq_neg_iff_add_eq_zero]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    refine ⟨first.mp (congrFun hv 0), ?_⟩
    funext i
    have hi := congrFun hv i.succ
    rw [bordered_row, hv, Pi.zero_apply, Pi.zero_apply, zero_sub, neg_eq_zero,
      mul_eq_zero, or_iff_right two_ne_zero] at hi
    exact hi
  · rintro ⟨hs, ht⟩
    funext i
    cases i using Fin.cases with
    | zero => exact first.mpr hs
    | succ i => rw [bordered_row, first.mpr hs, ht, Pi.zero_apply, mul_zero, sub_zero, Pi.zero_apply]

def kerEquiv : (bordered B).mulVecLin.ker ≃ₗ[ℝ] B.mulVecLin.ker where
  toFun v := ⟨Fin.tail v.val, ((mem_bordered_ker B v.val).mp v.property).2⟩
  invFun w := ⟨Fin.cons (-(∑ j, w.val j)) w.val, by
    rw [mem_bordered_ker B, Fin.cons_zero, Fin.tail_cons]
    simp only [Fin.cons_succ, w.property, and_self]⟩
  left_inv v := by
    apply Subtype.ext
    change Fin.cons (-(∑ j : Fin n, v.val j.succ)) (Fin.tail v.val) = v.val
    rw [← ((mem_bordered_ker B v.val).mp v.property).1, Fin.cons_self_tail]
  right_inv w := by
    apply Subtype.ext
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_bordered : (bordered B).rank = B.rank + 1 := by
  have hb := (bordered B).mulVecLin.finrank_range_add_finrank_ker
  have hi := B.mulVecLin.finrank_range_add_finrank_ker
  rw [(kerEquiv B).finrank_eq, Module.finrank_pi, Fintype.card_fin] at hb
  rw [Module.finrank_pi, Fintype.card_fin] at hi
  simp only [← Matrix.finrank_range_mulVecLin]
  omega

/-- The interior after the signs of the first row and column are removed. -/
def inner (x : Rows (m+1) (n+1)) : Rows m n := fun i j =>
  xor (xor (x i.succ 0) (x 0 0)) (xor (x 0 j.succ) (x i.succ j.succ))

theorem rank_inner (x : Rows (m+1) (n+1)) : (mat x).rank = (CorankExtra.mat (inner x)).rank + 1 := by
  let y : Rows (m+1) (n+1) := build id (fun i => xor (x i 0) (x 0 0))
    (tr (build id (fun j => x 0 j) (tr x)))
  have hy : (mat y).rank = (mat x).rank := by
    rw [rank_build Function.surjective_id, rank_tr, rank_build Function.surjective_id, rank_tr]
  have e : mat y = bordered (CorankExtra.mat (inner x)) := by
    ext i j
    change sg (xor (xor (x i 0) (x 0 0)) (xor (x 0 j) (x i j))) = _
    cases i using Fin.cases with
    | zero =>
      change _ = (1:ℝ)
      cases x 0 0 <;> cases x 0 j <;> norm_num [sg]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        change _ = (1:ℝ)
        cases x 0 0 <;> cases x i.succ 0 <;> norm_num [sg]
      | succ j =>
        change sg (inner x i j) = 1 - 2 * CorankExtra.bit (inner x i j)
        cases inner x i j <;> norm_num [sg, CorankExtra.bit]
  rw [← hy, e, rank_bordered]

/-- An array is determined by its first row and column and its interior. -/
def borderEquiv (m n : ℕ) :
    Rows (m+1) (n+1) ≃ Rows m n × ((Fin (n+1) → Bool) × (Fin m → Bool)) where
  toFun x := (inner x, (x 0, fun i => x i.succ 0))
  invFun z := fun i => Fin.cases z.2.1 (fun i j => Fin.cases (z.2.2 i) (fun j =>
    xor (xor (z.2.2 i) (z.2.1 0)) (xor (z.2.1 j.succ) (z.1 i j))) j) i
  left_inv x := by
    funext i j
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        change xor (xor (x i.succ 0) (x 0 0)) (xor (x 0 j.succ)
          (xor (xor (x i.succ 0) (x 0 0)) (xor (x 0 j.succ) (x i.succ j.succ)))) = x i.succ j.succ
        cases x i.succ 0 <;> cases x 0 0 <;> cases x 0 j.succ <;> cases x i.succ j.succ <;> rfl
  right_inv z := by
    refine Prod.ext (funext fun i => funext fun j => ?_) rfl
    change xor (xor (z.2.2 i) (z.2.1 0)) (xor (z.2.1 j.succ)
      (xor (xor (z.2.2 i) (z.2.1 0)) (xor (z.2.1 j.succ) (z.1 i j)))) = z.1 i j
    cases z.2.2 i <;> cases z.2.1 0 <;> cases z.2.1 j.succ <;> cases z.1 i j <;> rfl

theorem border_card (m n : ℕ) (P : ℕ → Prop) :
    #(univ.filter fun x : Rows (m+1) (n+1) => P (mat x).rank) =
      #(CorankExtra.words m n fun r => P (r+1)) * 2^(m+n+1) := by
  have e : #(univ.filter fun x : Rows (m+1) (n+1) => P (mat x).rank) =
      #((CorankExtra.words m n fun r => P (r+1)) ×ˢ
        (univ : Finset ((Fin (n+1) → Bool) × (Fin m → Bool)))) := by
    refine card_equiv (borderEquiv m n) fun x => ?_
    rw [mem_product, CorankExtra.mem_words, mem_filter, rank_inner]
    change _ ↔ P ((CorankExtra.mat (inner x)).rank + 1) ∧ _
    simp
  rw [e, card_product]
  congr 1
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin, ← pow_add]
  congr 1; ring

end CorankLow
