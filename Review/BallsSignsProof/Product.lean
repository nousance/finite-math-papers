module

public import Review.BallsSignsProof.Table
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! Display (3): two lists of labels in signed cubes with a binary pairing. -/

noncomputable section
namespace BallsSigns
open Finset Matrix Module
open scoped Classical

variable {t : ℕ}

/-- Points of a signed cube with all differences in U. -/
theorem cube_card (C : Finset (Fin t → ℝ)) (s : Fin t → ℝ) (cube : ∀ x ∈ C, ∀ a, x a = 0 ∨ x a = s a)
    (U : Submodule ℝ (Fin t → ℝ)) (diff : ∀ x ∈ C, ∀ y ∈ C, x - y ∈ U) : #C ≤ 2 ^ finrank ℝ U := by
  let l : Fin t → Dual ℝ U := fun a => (LinearMap.proj a : (Fin t → ℝ) →ₗ[ℝ] ℝ).domRestrict U
  obtain ⟨T, sub, -, span, ind⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (Set.range l)
  have small : #T ≤ finrank ℝ U := by
    rw [← Subspace.dual_finrank_eq (K := ℝ) (V := U)]
    have h := LinearIndependent.fintype_card_le_finrank ind
    simpa using h
  rcases isEmpty_or_nonempty (Fin t) with emp | non
  · have : #C ≤ 1 := card_le_one.mpr fun x _ y _ => funext fun a => (emp.false a).elim
    exact this.trans (Nat.one_le_two_pow)
  choose! a ha using fun x (h : x ∈ T) => sub h
  have inj : Set.InjOn (fun (x : Fin t → ℝ) => T.filter (fun l' => x (a l') = 0)) C := by
    intro x hx y hy h
    have mem := diff x hx y hy
    have zero : ∀ l' ∈ Set.range l, l' ⟨x - y, mem⟩ = 0 := by
      have : Submodule.span ℝ (Set.range l) ≤ LinearMap.ker (Dual.eval ℝ U ⟨x - y, mem⟩) := by
        rw [← span, Submodule.span_le]
        intro l' hl
        have hl' : l' ∈ T := hl
        have e := ha l' hl'
        have h' := Finset.ext_iff.mp h l'
        simp only [mem_filter, hl', true_and] at h'
        have : l' ⟨x - y, mem⟩ = x (a l') - y (a l') :=
          (LinearMap.congr_fun e.symm ⟨x - y, mem⟩ : _)
        simp only [SetLike.mem_coe, LinearMap.mem_ker, Dual.eval_apply, this]
        rcases cube x hx (a l') with p | p
        · rw [p, h'.mp p, sub_zero]
        · rcases cube y hy (a l') with q | q
          · rw [q, h'.mpr q, sub_zero]
          · rw [p, q, sub_self]
      intro l' hl; exact this (Submodule.subset_span hl)
    funext b
    have := zero (l b) ⟨b, rfl⟩
    have e : l b ⟨x - y, mem⟩ = x b - y b := rfl
    linarith
  calc #C ≤ #T.powerset := card_le_card_of_injOn _ (fun x _ => mem_powerset.mpr (filter_subset _ _)) inj
    _ = 2 ^ #T := card_powerset _
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) small

/-- Labels against the number of different rows of the pairing. -/
theorem classes {κ : Type} [Fintype κ] (A : Finset (Fin t → ℝ)) (s : Fin t → ℝ)
    (cube : ∀ x ∈ A, ∀ a, x a = 0 ∨ x a = s a) (N : Matrix κ (Fin t) ℝ) :
    #A ≤ 2 ^ (finrank ℝ (Submodule.span ℝ (A : Set (Fin t → ℝ))) -
      finrank ℝ (Submodule.span ℝ (N.mulVecLin '' A))) * #(A.image N.mulVecLin) := by
  apply card_le_mul_card_image
  rintro b -
  set W := Submodule.span ℝ (A : Set (Fin t → ℝ))
  set U : Submodule ℝ (Fin t → ℝ) := (LinearMap.ker (N.mulVecLin.domRestrict W)).map W.subtype
  have dim : finrank ℝ U = finrank ℝ W - finrank ℝ (Submodule.span ℝ (N.mulVecLin '' A)) := by
    have h1 : finrank ℝ U = finrank ℝ (LinearMap.ker (N.mulVecLin.domRestrict W)) :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ W.subtype_injective _)).symm
    have h2 := (N.mulVecLin.domRestrict W).finrank_range_add_finrank_ker
    have h3 : LinearMap.range (N.mulVecLin.domRestrict W) = Submodule.span ℝ (N.mulVecLin '' A) := by
      rw [LinearMap.range_domRestrict, Submodule.map_span]
    rw [h3] at h2; omega
  rw [← dim]
  apply cube_card _ s
  · intro x hx; exact cube x (mem_filter.mp hx).1
  · intro x hx y hy
    obtain ⟨hx, ex⟩ := mem_filter.mp hx
    obtain ⟨hy, ey⟩ := mem_filter.mp hy
    have mem : x - y ∈ W := W.sub_mem (Submodule.subset_span hx) (Submodule.subset_span hy)
    refine ⟨⟨x - y, mem⟩, ?_, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.domRestrict_apply, map_sub, ex, ey, sub_self]

/-- The matrix with the given list of rows. -/
def list (A : Finset (Fin t → ℝ)) : Matrix A (Fin t) ℝ := Matrix.of fun x a => x.1 a

theorem list_rank (A : Finset (Fin t → ℝ)) :
    (list A).rank = finrank ℝ (Submodule.span ℝ (A : Set (Fin t → ℝ))) := by
  have e : Set.range (list A).row = (A : Set (Fin t → ℝ)) := ?_
  · rw [← finrank_span_range_row, e]
  ext x; constructor
  · rintro ⟨a, rfl⟩; exact a.2
  · intro h; exact ⟨⟨x, h⟩, rfl⟩

theorem product (A B : Finset (Fin t → ℝ)) (s s' : Fin t → ℝ) (R : Matrix (Fin t) (Fin t) ℝ)
    (inv : IsUnit R.det) (ca : ∀ x ∈ A, ∀ a, x a = 0 ∨ x a = s a) (cb : ∀ x ∈ B, ∀ a, x a = 0 ∨ x a = s' a)
    (pair : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ R *ᵥ y = 0 ∨ x ⬝ᵥ R *ᵥ y = 1) :
    #A * #B ≤ (t + 1) * 2 ^ t ∧ (#A * #B = (t + 1) * 2 ^ t →
      Submodule.span ℝ (A : Set (Fin t → ℝ)) = ⊤ ∧ Submodule.span ℝ (B : Set (Fin t → ℝ)) = ⊤) := by
  set G : Matrix A B ℝ := list A * R * (list B)ᵀ with hG
  have entry (x : A) (y : B) : G x y = x.1 ⬝ᵥ R *ᵥ y.1 := by
    rw [hG, Matrix.mul_assoc, Matrix.mul_apply_eq_vecMul, Matrix.vecMul_eq_sum]
    simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, list, Finset.sum_apply]
  have hR : R.rank = t := by simpa using rank_of_isUnit R ((isUnit_iff_isUnit_det R).mpr inv)
  have sylv : (list A).rank + (list B).rank ≤ G.rank + t := by
    have h1 := rank_mul_ge (list A * R) (list B)ᵀ
    have h2 : (list A * R).rank = (list A).rank := rank_mul_eq_left_of_isUnit_det R _ inv
    rw [h2, rank_transpose, ← hG] at h1; simpa using h1
  have la : G.rank ≤ (list A).rank := by
    rw [hG, Matrix.mul_assoc]; exact rank_mul_le_left _ _
  have lb : G.rank ≤ (list B).rank := by
    rw [hG, ← rank_transpose (list B)]; exact rank_mul_le_right _ _
  set N : Matrix B (Fin t) ℝ := list B * Rᵀ
  set N' : Matrix A (Fin t) ℝ := list A * R
  have hN (x : A) : N.mulVecLin x.1 = G x := by
    funext y
    rw [entry, mulVecLin_apply, ← mulVec_mulVec, mulVec_transpose]
    change y.1 ⬝ᵥ x.1 ᵥ* R = _
    rw [dotProduct_comm, dotProduct_mulVec]
  have hN' (y : B) : N'.mulVecLin y.1 = Gᵀ y := by
    funext x
    rw [transpose_apply, entry, mulVecLin_apply, ← mulVec_mulVec]; rfl
  have ka := classes A s ca N
  have kb := classes B s' cb N'
  have ra : finrank ℝ (Submodule.span ℝ (N.mulVecLin '' A)) = G.rank := by
    have e : N.mulVecLin '' A = Set.range G.row := ?_
    · rw [← finrank_span_range_row, e]
    ext v; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, (hN ⟨x, hx⟩).symm⟩
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, hN x⟩
  have rb : finrank ℝ (Submodule.span ℝ (N'.mulVecLin '' B)) = G.rank := by
    have e : N'.mulVecLin '' B = Set.range Gᵀ.row := ?_
    · rw [← rank_transpose, ← finrank_span_range_row, e]
    ext v; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, (hN' ⟨x, hx⟩).symm⟩
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, hN' x⟩
  rw [ra, ← list_rank] at ka
  rw [rb, ← list_rank] at kb
  have tab : #(A.image N.mulVecLin) * #(B.image N'.mulVecLin) ≤ (G.rank + 1) * 2 ^ G.rank := by
    choose p hp using fun r : A.image N.mulVecLin => mem_image.mp r.2
    choose q hq using fun r : B.image N'.mulVecLin => mem_image.mp r.2
    have h := table (G.submatrix (fun r => ⟨p r, (hp r).1⟩) (fun r => ⟨q r, (hq r).1⟩))
      (fun i j => by rw [submatrix_apply, entry]; exact pair _ (hp i).1 _ (hq j).1) ?_ ?_
      (rank_submatrix_le _ _ _)
    · simpa using h
    · intro r r' h
      apply Subtype.ext
      rw [← (hp r).2, ← (hp r').2, hN ⟨p r, (hp r).1⟩, hN ⟨p r', (hp r').1⟩]
      funext y
      have hy : N'.mulVecLin y.1 ∈ B.image N'.mulVecLin := mem_image_of_mem _ y.2
      have e : ∀ z : A, G z ⟨q ⟨_, hy⟩, (hq ⟨_, hy⟩).1⟩ = G z y := fun z => by
        have := (hq ⟨_, hy⟩).2
        have w := congrFun ((hN' ⟨q ⟨_, hy⟩, (hq ⟨_, hy⟩).1⟩).symm.trans (this.trans (hN' y))) z
        exact w
      have := congrFun h ⟨_, hy⟩
      simp only [submatrix_apply] at this
      rw [e, e] at this; exact this
    · intro r r' h
      apply Subtype.ext
      rw [← (hq r).2, ← (hq r').2, hN' ⟨q r, (hq r).1⟩, hN' ⟨q r', (hq r').1⟩]
      funext x
      have hx : N.mulVecLin x.1 ∈ A.image N.mulVecLin := mem_image_of_mem _ x.2
      have e : ∀ z : B, G ⟨p ⟨_, hx⟩, (hp ⟨_, hx⟩).1⟩ z = G x z := fun z => by
        have := (hp ⟨_, hx⟩).2
        exact congrFun ((hN ⟨p ⟨_, hx⟩, (hp ⟨_, hx⟩).1⟩).symm.trans (this.trans (hN x))) z
      have := congrFun h ⟨_, hx⟩
      simp only [submatrix_apply, transpose_apply] at this
      rw [e, e] at this; exact this
  set u := G.rank
  have main : #A * #B ≤ (u + 1) * 2 ^ t := by
    calc #A * #B ≤ (2 ^ ((list A).rank - u) * #(A.image N.mulVecLin)) *
          (2 ^ ((list B).rank - u) * #(B.image N'.mulVecLin)) := Nat.mul_le_mul ka kb
      _ = 2 ^ ((list A).rank - u) * 2 ^ ((list B).rank - u) *
          (#(A.image N.mulVecLin) * #(B.image N'.mulVecLin)) := by ring
      _ ≤ 2 ^ ((list A).rank - u) * 2 ^ ((list B).rank - u) * ((u + 1) * 2 ^ u) :=
          Nat.mul_le_mul_left _ tab
      _ = (u + 1) * 2 ^ ((list A).rank - u + ((list B).rank - u) + u) := by rw [pow_add, pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have at' : (list A).rank ≤ t := by simpa using rank_le_card_width (list A)
  have bt : (list B).rank ≤ t := by simpa using rank_le_card_width (list B)
  refine ⟨main.trans (Nat.mul_le_mul_right _ (by omega)), fun eq => ?_⟩
  rw [eq] at main
  have := Nat.le_of_mul_le_mul_right main (by positivity)
  constructor <;> apply Submodule.eq_top_of_finrank_eq <;> rw [← list_rank] <;> simp <;> omega

end BallsSigns
