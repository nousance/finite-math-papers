module

public import Review.BinaryProductProof.Fibre

@[expose] public section

/-!
# Deleting projective types

On a reduced matrix, deleting a type means deleting one row. After
doubling the orientations its size is two. Adding columns in the
column span preserves every lower bound on the size of a support.
-/

noncomputable section
namespace SignProjection
open Finset Module
open scoped Classical

variable {I J : Type} [Fintype I]

def Survives (M : Matrix I J ℝ) (l : ℕ) : Prop :=
  ∀ E : Finset I, #E < l →
    (M.submatrix (Subtype.val : ↥(Eᶜ : Finset I) → I) id).rank = M.rank

private lemma ker_positive {V W : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W) {v : V} (mem : v ∈ LinearMap.ker L)
    (nz : v ≠ 0) : 0 < finrank ℝ (LinearMap.ker L) := by
  have u : Nontrivial (LinearMap.ker L) := ⟨⟨⟨v,mem⟩,0,fun e => nz (congrArg Subtype.val e)⟩⟩
  exact finrank_pos_iff.mpr u

theorem Survives.width {M : Matrix I J ℝ} {l : ℕ} (survive : Survives M l) :
    Width l (Submodule.span ℝ (Set.range M.col)) := by
  intro f hf nz
  by_contra! small
  let E := disagreements f 0
  let N := M.submatrix (Subtype.val : ↥(Eᶜ : Finset I) → I) id
  let V := Submodule.span ℝ (Set.range M.col)
  let L := (restrict Eᶜ).domRestrict V
  have eq : LinearMap.range L = Submodule.span ℝ (Set.range N.col) := by
    unfold L V
    rw [LinearMap.range_domRestrict,Submodule.map_span,← Set.range_comp]
    rfl
  have null := L.finrank_range_add_finrank_ker
  rw [eq,N.finrank_span_range_col,show N.rank = M.rank from survive E small,
    show finrank ℝ V = M.rank from M.finrank_span_range_col] at null
  have mem : (⟨f,hf⟩ : V) ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    funext i
    exact not_not.mp (fun e => mem_compl.mp i.property ((mem_disagreements i.val f 0).mpr e))
  have pos := ker_positive L mem (fun e => nz (congrArg Subtype.val e))
  omega

/-- Fill all admissible columns in place. No interchange of sides is
allowed because the protection against deletion concerns the rows. -/
theorem System.fill (S : System) {l : ℕ} (hw : Width l (space S.B)) :
    ∃ T : System, T.a = S.a ∧ S.b ≤ T.b ∧ T.rank ≤ S.rank ∧
      T.Saturated ∧ Width l (space T.B) := by
  let C := (cube S.I).filter fun f => f ∈ space S.B
  have sub : S.B ⊆ C := fun f hf =>
    mem_filter.mpr ⟨mem_cube.mpr (S.signs f hf),Submodule.subset_span hf⟩
  have in_space : (C : Set (S.I → ℝ)) ⊆ space S.B :=
    fun _ hf => (mem_filter.mp hf).2
  have le : space C ≤ space S.B := Submodule.span_le.mpr in_space
  have sign : Signs C := fun _ hf => mem_cube.mp (mem_filter.mp hf).1
  have closed : Closed C := fun f hf =>
    mem_filter.mpr ⟨mem_cube.mpr fun i => (sign f hf i).neg,(space S.B).neg_mem (in_space hf)⟩
  let T : System := {
    I := S.I
    B := C
    has := S.has.mono sub
    signs := sign
    closed := closed
    sep := fun i j eq => S.sep i j (fun f hf => eq f (sub hf))
    refl := reflects_mono S.refl in_space
  }
  exact ⟨T,rfl,Nat.div_le_div_right (card_le_card sub),Submodule.finrank_mono le,
    fun f hf hs => mem_filter.mpr ⟨mem_cube.mpr hs,le hf⟩, fun f hf => hw f (le hf)⟩

theorem Cut.minimum_support (D : Cut) {l : ℕ} (hw : Width (2*l) (space D.S.B)) :
    l ≤ D.a₁ := by
  obtain ⟨z,hm,hz,hs⟩ := D.contrast_exists
  have ne : z ≠ 0 := fun e => sign_ne_zero (hs D.i D.hi) (congrFun e D.i)
  have sub : disagreements z 0 ⊆ D.s := by
    intro i hi
    by_contra no
    exact (mem_disagreements i z 0).mp hi (congrFun hz ⟨i,mem_compl.mpr no⟩)
  have le := (hw z hm ne).trans (card_le_card sub)
  rw [D.a₁_count] at le
  omega

end SignProjection
