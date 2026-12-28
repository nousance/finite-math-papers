module

public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-! # A short list of generators

The rows of a nonsingular zero-one matrix of order `d` generate a lattice of index at most
`d ^ (d / 2)`. Each further generator that is not in the lattice halves the index. -/

noncomputable section
namespace SignProjection.Complete

open Set Module

/-- Add generators one at a time. -/
theorem short_list {G : Type*} [AddCommGroup G] (S : Set G) (n : ℕ) (H : AddSubgroup G)
    (pos : H.index ≠ 0) (lt : H.index < 2^(n+1)) :
    ∃ l : Fin n → G, (∀ i, l i ∈ S ∨ l i = 0) ∧ S ⊆ ((H ⊔ AddSubgroup.closure (range l) :
      AddSubgroup G) : Set G) := by
  induction n generalizing H with
  | zero =>
    have one : H.index = 1 := by omega
    rw [AddSubgroup.index_eq_one] at one
    exact ⟨Fin.elim0, fun i => i.elim0, fun x _ => by simp [one]⟩
  | succ n ih =>
    by_cases sub : S ⊆ (H : Set G)
    · exact ⟨0, fun i => Or.inr rfl, fun x hx => (le_sup_left : H ≤ _) (sub hx)⟩
    obtain ⟨x, hx, no⟩ := not_subset.1 sub
    let K := H ⊔ AddSubgroup.closure {x}
    have le : H ≤ K := le_sup_left
    have mem : x ∈ K := (le_sup_right : _ ≤ K) (AddSubgroup.subset_closure rfl)
    have mul := AddSubgroup.relIndex_mul_index le
    have ne : H.relIndex K ≠ 1 := fun h => no (AddSubgroup.relIndex_eq_one.1 h mem)
    have nz : H.relIndex K ≠ 0 := fun h => pos (by rw [← mul, h, zero_mul])
    have nz' : K.index ≠ 0 := fun h => pos (by rw [← mul, h, mul_zero])
    have two : 2 * K.index ≤ H.index := by
      rw [← mul]; exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨l, hl, cover⟩ := ih K nz' (by rw [pow_succ] at lt; omega)
    refine ⟨Fin.cons x l, Fin.cases (Or.inl hx) hl, ?_⟩
    rw [Fin.range_cons, insert_eq, AddSubgroup.closure_union, ← sup_assoc]
    exact cover

/-- Hadamard's inequality for zero-one matrices. -/
theorem det_sq_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (bits : ∀ i j, A i j = 0 ∨ A i j = 1) :
    A.det ^ 2 ≤ (d : ℝ) ^ d := by
  let E := EuclideanSpace ℝ (Fin d)
  let b : OrthonormalBasis (Fin d) ℝ E := EuclideanSpace.basisFun (Fin d) ℝ
  have : Fact (finrank ℝ E = d) := ⟨by simp [E]⟩
  let v : Fin d → E := fun i => WithLp.toLp 2 (A i)
  have le := (b.toBasis.orientation).abs_volumeForm_apply_le v
  rw [Orientation.volumeForm_robust' _ b] at le
  have eq : b.toBasis.det v = A.det := by
    rw [Basis.det_apply, ← Matrix.det_transpose A]
    congr 1
  rw [eq] at le
  have norm (i : Fin d) : ‖v i‖ ^ 2 ≤ d := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j, ‖v i j‖ ^ 2 ≤ ∑ _j : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          change ‖A i j‖ ^ 2 ≤ 1
          rcases bits i j with h | h <;> simp [h]
      _ = d := by simp
  calc A.det ^ 2 = |A.det| ^ 2 := (sq_abs _).symm
    _ ≤ (∏ i, ‖v i‖) ^ 2 := by gcongr
    _ = ∏ i, ‖v i‖ ^ 2 := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ _i : Fin d, (d : ℝ) := Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ => norm i
    _ = (d : ℝ) ^ d := by simp

/-- The number of generators that are stored besides the first `d`. -/
def extra (d : ℕ) : ℕ := ⌊(d/2 : ℝ) * Real.logb 2 d⌋₊

theorem lt_extra {d n : ℕ} (h : (n : ℝ) ^ 2 ≤ (d : ℝ) ^ d) : n < 2 ^ (extra d + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · positivity
  have hd : (0 : ℝ) < (d : ℝ) ^ d := lt_of_lt_of_le (by positivity) h
  have hn : (0 : ℝ) < n := by exact_mod_cast pos
  have log := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h
  rw [Real.logb_pow, Real.logb_pow] at log
  have lt := Nat.lt_floor_add_one ((d/2 : ℝ) * Real.logb 2 d)
  have : Real.logb 2 n < (extra d + 1 : ℕ) := by
    push_cast at log ⊢
    unfold extra
    linarith
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) hn, Real.rpow_natCast] at this
  exact_mod_cast this

/-- The lattice of a set that contains the rows of the matrix. -/
theorem generators {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (bits : ∀ i j, A i j = 0 ∨ A i j = 1)
    (nz : A.det ≠ 0) (S : Set (Fin d → ℤ)) (sub : range A.row ⊆ S) :
    ∃ l : Fin (extra d) → Fin d → ℤ, (∀ i, l i ∈ S ∨ l i = 0) ∧
      AddSubgroup.closure (range (Sum.elim A.row l)) = AddSubgroup.closure S := by
  let H := AddSubgroup.closure (range A.row)
  have ind : LinearIndependent ℤ A.row := Matrix.linearIndependent_rows_of_det_ne_zero nz
  let bN : Basis (Fin d) ℤ (Submodule.span ℤ (range A.row)) := Basis.span ind
  have index : H.index = A.det.natAbs := by
    have h := Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin d)) _ bN
    have e : (Pi.basisFun ℤ (Fin d)).det ((↑) ∘ bN) = A.det := by
      have : ((↑) ∘ bN : Fin d → Fin d → ℤ) = A.row := funext fun i => congrArg Subtype.val (Basis.span_apply ind i)
      rw [this, Pi.basisFun_det]
      rfl
    rw [e] at h
    rw [h]
    have : H = (Submodule.span ℤ (range A.row)).toAddSubgroup :=
      (Submodule.span_int_eq_addSubgroupClosure _).symm
    rw [this]
    rfl
  have small : H.index < 2 ^ (extra d + 1) := by
    refine lt_extra ?_
    rw [index]
    have h := det_sq_le (A.map (Int.castRingHom ℝ)) fun i j => by
      rcases bits i j with e | e <;> simp [e]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
    have e : ((A.det.natAbs : ℕ) : ℝ) ^ 2 = (A.det : ℝ) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [e]
    exact h
  obtain ⟨l, hl, cover⟩ := short_list S (extra d) H (by rw [index]; simpa) small
  refine ⟨l, hl, ?_⟩
  rw [Sum.elim_range, AddSubgroup.closure_union]
  refine le_antisymm (sup_le (AddSubgroup.closure_mono sub) ?_)
    ((AddSubgroup.closure_le _).2 cover)
  rw [AddSubgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  rcases hl i with h | h
  · exact AddSubgroup.subset_closure h
  · simp [h]

end SignProjection.Complete
