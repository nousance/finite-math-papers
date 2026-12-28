module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Enlarging the pivot square

Paper 8, Section 11.3, "One step": bases of the rows and of the columns which
extend maximal independent sets of the old lines. -/

noncomputable section
namespace MarginEntropy
open Finset Matrix
open scoped Classical

variable {F : Type*} [Field F] {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

/-- Keep the rows in X. -/
def rowPart (X : Finset M) (A : Matrix M N F) : Matrix M N F := Matrix.of fun i j => if i ∈ X then A i j else 0

omit [Fintype M] [Fintype N] in
lemma span_rowPart (X : Finset M) (A : Matrix M N F) :
    Submodule.span F (Set.range (rowPart X A).row) = Submodule.span F (A '' X) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases h : i ∈ X
    · have : (rowPart X A).row i = A i := by funext j; simp [rowPart, Matrix.row, h]
      rw [this]; exact Submodule.subset_span ⟨i, h, rfl⟩
    · have : (rowPart X A).row i = 0 := by funext j; simp [rowPart, Matrix.row, h]
      rw [this]; exact Submodule.zero_mem _
  · apply Submodule.span_mono
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, by funext j; simp [rowPart, Matrix.row, mem_coe.1 hi]⟩

lemma rank_rowPart (X : Finset M) (A : Matrix M N F) :
    (rowPart X A).rank = Module.finrank F (Submodule.span F (A '' X)) := by
  rw [← finrank_span_range_row, span_rowPart]

/-- A basis of the rows extending a maximal independent set in X. -/
lemma extend_rows (A : Matrix M N F) {X X' : Finset M} (hX : X ⊆ X') (supp : ∀ i, i ∉ X' → A i = 0) :
    ∃ I ⊆ X', #I = A.rank ∧ #(I \ X) + (rowPart X A).rank = A.rank ∧
      ∀ i, A i ∈ Submodule.span F (A '' I) := by
  obtain ⟨S₀, s1, -, s2, s3⟩ := exists_linearIndepOn_extension (K := F) (v := fun i => A i)
    (linearIndepOn_empty F _) (Set.empty_subset (X : Set M))
  obtain ⟨S, t1, t0, t2, t3⟩ := exists_linearIndepOn_extension s3 (s1.trans (coe_subset.2 hX))
  have card : ∀ T : Set M, LinearIndepOn F (fun i => A i) T →
      #T.toFinset = Module.finrank F (Submodule.span F ((fun i => A i) '' T)) := by
    intro T hT
    have := finrank_span_eq_card (R := F) (b := fun i : T => A i) hT
    rw [show Set.range (fun i : T => A i) = (fun i => A i) '' T by rw [Set.image_eq_range]] at this
    rw [this, Set.toFinset_card]
  have all : ∀ i, A i ∈ Submodule.span F (A '' S.toFinset) := by
    intro i
    by_cases h : i ∈ X'
    · rw [Set.coe_toFinset]; exact t2 ⟨i, h, rfl⟩
    · rw [supp i h]; exact Submodule.zero_mem _
  have rk : #S.toFinset = A.rank := by
    rw [card S t3, ← finrank_span_range_row]
    have e : Submodule.span F ((fun i => A i) '' S) = Submodule.span F (Set.range A.row) := by
      apply le_antisymm
      · apply Submodule.span_mono; rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        have := all i; rwa [Set.coe_toFinset] at this
    rw [e]
  refine ⟨S.toFinset, by intro i hi; exact t1 (Set.mem_toFinset.1 hi), rk, ?_, all⟩
  have sp : Submodule.span F ((fun i => A i) '' S₀) = Submodule.span F (A '' X) := by
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_mono s1)
    · rw [Submodule.span_le]; exact s2
  have r0 : #S₀.toFinset = (rowPart X A).rank := by
    rw [card S₀ s3, rank_rowPart, sp]
  have inter : S.toFinset ∩ X = S₀.toFinset := by
    symm
    apply eq_of_subset_of_card_le
    · intro i hi
      have := Set.mem_toFinset.1 hi
      exact mem_inter.2 ⟨Set.mem_toFinset.2 (t0 this), s1 this⟩
    · have ind : LinearIndepOn F (fun i => A i) (S ∩ (X : Set M)) := t3.mono Set.inter_subset_left
      have c : #(S.toFinset ∩ X) = Module.finrank F (Submodule.span F ((fun i => A i) '' (S ∩ (X : Set M)))) := by
        rw [← card _ ind]; congr 1; ext; simp
      rw [c, card S₀ s3]
      apply Submodule.finrank_mono
      rw [sp]
      exact Submodule.span_mono (Set.image_mono Set.inter_subset_right)
  rw [← r0, ← inter, ← rk, card_sdiff_add_card_inter]

omit [Fintype M] in
/-- Bases of the rows and of the columns meet in an invertible square, which determines the matrix. -/
lemma pivot_identity (A : Matrix M N F) {R : ℕ} (r : Fin R → M) (c : Fin R → N) (hR : A.rank = R)
    (hr : ∀ i, A i ∈ Submodule.span F (Set.range fun k => A (r k)))
    (hc : ∀ j, Aᵀ j ∈ Submodule.span F (Set.range fun k => Aᵀ (c k))) :
    IsUnit (A.submatrix r c) ∧ A = A.submatrix id c * (A.submatrix r c)⁻¹ * A.submatrix r id := by
  have h1 : ∀ i, ∃ d : Fin R → F, ∑ k, d k • A (r k) = A i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun F).1 (hr i)
  have h2 : ∀ j, ∃ d : Fin R → F, ∑ k, d k • Aᵀ (c k) = Aᵀ j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun F).1 (hc j)
  choose C hC using h1
  choose E hE using h2
  have a1 : A = Matrix.of C * A.submatrix r id := by
    ext i j
    rw [Matrix.mul_apply, ← congrFun (hC i) j]; simp
  have a2 : A = A.submatrix id c * (Matrix.of E)ᵀ := by
    ext i j
    have := congrFun (hE j) i
    rw [transpose_apply] at this
    rw [Matrix.mul_apply, ← this]; simp [mul_comm]
  set P := A.submatrix r c with hP
  have b1 : A.submatrix id c = Matrix.of C * P := by
    ext i j
    have := congrFun (congrFun a1 i) (c j)
    rw [Matrix.mul_apply] at this ⊢; exact this
  have b2 : A.submatrix r id = P * (Matrix.of E)ᵀ := by
    ext i j
    have := congrFun (congrFun a2 (r i)) j
    rw [Matrix.mul_apply] at this ⊢; exact this
  have a3 : A = Matrix.of C * (P * (Matrix.of E)ᵀ) := by rw [← b2]; exact a1
  have rP : R ≤ P.rank := by
    have : A.rank ≤ P.rank := (congrArg Matrix.rank a3).le.trans
      ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))
    omega
  have uP : IsUnit P := by
    rw [← mulVec_surjective_iff_isUnit]
    have : LinearMap.range P.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      apply le_antisymm (Submodule.finrank_le _)
      rw [Module.finrank_fin_fun, finrank_range_mulVecLin]; exact rP
    exact LinearMap.range_eq_top.1 this
  refine ⟨uP, ?_⟩
  have ud := (isUnit_iff_isUnit_det _).1 uP
  rw [b1, b2, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P⁻¹, nonsing_inv_mul _ ud, Matrix.one_mul]
  exact a3

end MarginEntropy
