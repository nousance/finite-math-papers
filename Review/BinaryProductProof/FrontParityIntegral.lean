module

public import Review.BinaryProductProof.FrontParityTriangle
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-! # An actual integral basis, valid over every integral domain -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {m : ℕ} {X Y : Type} [Fintype X]

/-- Real columns forming a full minor span all columns. -/
private theorem factor_columns (A : Matrix X Y ℝ) (r : Fin m → X) (c : Fin m → Y)
    (det : (A.submatrix r c).det = 1) (rank : A.rank = m) :
    A = A.submatrix id c * ((A.submatrix r c).adjugate * A.submatrix r id) := by
  let U := A.submatrix id c
  have le : m ≤ U.rank := by
    have bound := U.rank_submatrix_le r id
    change (A.submatrix r c).rank ≤ U.rank at bound
    rwa [Matrix.rank_of_det_ne_zero (by rw [det]; norm_num), Fintype.card_fin] at bound
  have eq : Submodule.span ℝ (range U.col) = Submodule.span ℝ (range A.col) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_mono ?_) ?_
    · rintro _ ⟨i,rfl⟩
      exact ⟨c i,rfl⟩
    · rw [Matrix.finrank_span_range_col, Matrix.finrank_span_range_col U, rank]
      exact le
  have each (y : Y) : A.col y ∈ LinearMap.range U.mulVecLin := by
    rw [Matrix.range_mulVecLin, eq]
    exact Submodule.subset_span (mem_range_self y)
  choose b h using each
  let B : Matrix (Fin m) Y ℝ := Matrix.of fun i j => b j i
  have fac : A = U * B := by
    ext i j
    exact (congrFun (h j) i).symm
  have sub : A.submatrix r id = A.submatrix r c * B :=
    congrArg (fun N : Matrix X Y ℝ => N.submatrix r id) fac
  rw [sub, ← Matrix.mul_assoc _ (A.submatrix r c) B, Matrix.adjugate_mul, det, one_smul,
    Matrix.one_mul]
  exact fac

/-- Cast one exact column factorization back to the integers. -/
theorem integer_factor (A : Matrix X Y ℤ) (rank : (A.map (Int.castRingHom ℝ)).rank = m)
    (r : Fin m → X) (c : Fin m → Y) (det : (A.submatrix r c).det = 1) :
    ∃ C : Matrix (Fin m) Y ℤ, A = A.submatrix id c * C := by
  let f := Int.castRingHom ℝ
  have d : ((A.map f).submatrix r c).det = 1 := by
    change (f.mapMatrix (A.submatrix r c)).det = 1
    rw [← f.map_det, det, map_one]
  have fac := factor_columns (A.map f) r c d rank
  let C := (A.submatrix r c).adjugate * A.submatrix r id
  refine ⟨C,?_⟩
  have eq : A.map f = (A.submatrix id c * C).map f := by
    dsimp only [C]
    rw [Matrix.map_mul, Matrix.map_mul]
    rw [show (A.submatrix r c).adjugate.map f =
      ((A.map f).submatrix r c).adjugate from f.map_adjugate _]
    exact fac
  ext i j
  exact Int.cast_injective (α := ℝ) (congrArg (fun N : Matrix X Y ℝ => N i j) eq)

def integers (M : Matrix X Y ℝ) : Matrix X Y ℤ :=
  Matrix.of fun i j => if M i j = 0 then 0 else 1

variable [Fintype Y]

theorem Extreme.integer_basis {M : Matrix X Y ℝ} (e : Extreme M m) :
    ∃ (x : Fin m ↪ X) (y : Fin m ↪ Y) (C : Matrix (Fin m) Y ℤ),
      ((integers M).submatrix x y).det = 1 ∧ integers M = (integers M).submatrix id y * C := by
  obtain ⟨x,y,diag,low⟩ := e.triangle
  have det : ((integers M).submatrix x y).det = 1 := by
    have tri : ((integers M).submatrix x y).IsUpperTriangular :=
      fun {i j} lt => by simp [integers,low i j lt]
    rw [Matrix.det_of_isUpperTriangular tri]
    exact Finset.prod_eq_one fun i _ => by simp [integers,diag i]
  have recover' : (integers M).map (Int.castRingHom ℝ) = M := by
    ext i j
    rcases e.bits i j with h | h <;> simp [integers,h]
  obtain ⟨C,fac⟩ := integer_factor (integers M) (by rw [recover']; exact e.rank) x y det
  exact ⟨x,y,C,det,fac⟩

theorem Extreme.every_domain {M : Matrix X Y ℝ} (e : Extreme M m)
    (R : Type*) [CommRing R] [IsDomain R] :
    (Matrix.of fun i j => if M i j = 0 then (0 : R) else 1).rank = m := by
  obtain ⟨x,y,C,det,fac⟩ := e.integer_basis
  let f := Int.castRingHom R
  have bits : (Matrix.of fun i j => if M i j = 0 then (0 : R) else 1) = (integers M).map f := by
    ext i j
    by_cases h : M i j = 0 <;> simp [integers,f,h]
  rw [bits]
  apply le_antisymm
  · rw [fac, Matrix.map_mul]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq
      (Fintype.card_fin m))
  · have d : (((integers M).map f).submatrix x y).det = 1 := by
      change (f.mapMatrix ((integers M).submatrix x y)).det = 1
      rw [← f.map_det, det, map_one]
    have bound := ((integers M).map f).rank_submatrix_le x y
    rwa [Matrix.rank_of_det_ne_zero (by rw [d]; norm_num), Fintype.card_fin] at bound

end SignProjection.Front.Parity
