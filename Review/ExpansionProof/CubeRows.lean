module

public import Review.ExpansionProof.CubeDefs
public import Review.ExpansionProof.Deletion

@[expose] public section

/-!
# Vertices contributed by the sampled rows

The count uses actual points of the real cube. A full-rank sample contributes
two distinct vertices per row without zeros. The remaining points can be
counted by testing an additional row.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset Matrix
open scoped Classical

variable {m l : ℕ}

theorem cubeVertex_injective : Function.Injective (cubeVertex (l := l)) := by
  intro b c h
  funext j
  have he := congrFun h j
  cases hb : b j <;> cases hc : c j <;> first | rfl | norm_num [cubeVertex, hb, hc] at he

theorem cubeWord_vertex (b : Fin l → Bool) (j : Fin l) :
    (vector (cubeWord b) j : ℝ) = cubeVertex b j := by
  cases h : b j <;> norm_num [vector, cubeWord, letter, cubeVertex, h]

theorem cubeWord_injective : Function.Injective (cubeWord (l := l)) := by
  intro b c h
  apply cubeVertex_injective
  funext j
  rw [← cubeWord_vertex, ← cubeWord_vertex, h]

/-- Boolean labels give precisely the distinct real vertices in the section. -/
theorem cubeS_eq_ncard (x : Sample m l) :
    cubeS x = {y : Fin l → ℝ | (∀ j, y j = 1 ∨ y j = -1) ∧ y ∈ cubeSpan x}.ncard := by
  let C := univ.filter fun b : Fin l → Bool => cubeVertex b ∈ cubeSpan x
  have he : {y : Fin l → ℝ | (∀ j, y j = 1 ∨ y j = -1) ∧ y ∈ cubeSpan x} =
      cubeVertex '' (C : Set (Fin l → Bool)) := by
    ext y
    constructor
    · rintro ⟨hy, hs⟩
      let b := fun j => decide (y j = 1)
      have hb : cubeVertex b = y := by
        funext j
        rcases hy j with h | h <;> norm_num [cubeVertex, b, h]
      exact ⟨b, by simp [C, hb, hs], hb⟩
    · rintro ⟨b, hb, rfl⟩
      refine ⟨fun j => ?_, (mem_filter.mp hb).2⟩
      cases h : b j <;> simp [cubeVertex, h]
  rw [he, Set.ncard_image_of_injective _ cubeVertex_injective]
  exact (Set.ncard_coe_finset C).symm

namespace Cube

def sectionBits (x : Sample m l) : Finset (Fin l → Bool) :=
  univ.filter fun b => cubeVertex b ∈ cubeSpan x

theorem row_mem (x : Sample m l) (i : Fin m) : cubeRow x i ∈ cubeSpan x :=
  Submodule.subset_span (Set.mem_range_self i)

theorem span_finrank (x : Sample m l) :
    Module.finrank ℝ (cubeSpan x) = ((mat x).map (Int.castRingHom ℝ)).rank :=
  Matrix.finrank_span_range_row _

/-- Both orientations of a sampled row. -/
def signedRow (x : Sample m l) (p : Fin m × Bool) : Fin l → ℝ :=
  if p.2 then cubeRow x p.1 else -cubeRow x p.1

theorem signedRow_mem (x : Sample m l) (p : Fin m × Bool) : signedRow x p ∈ cubeSpan x := by
  unfold signedRow
  split
  · exact row_mem x _
  · exact (cubeSpan x).neg_mem (row_mem x _)

private theorem single_signedRow (x : Sample m l) (p : Fin m × Bool) :
    (Pi.single p.1 (if p.2 then 1 else -1 : ℝ)) ᵥ* (mat x).map (Int.castRingHom ℝ) =
      signedRow x p := by
  rw [Matrix.single_vecMul]
  cases h : p.2 <;> simp [signedRow, h] <;> rfl

/-- Independence separates all signed rows, including the two orientations
of a single row. -/
theorem signedRow_injective {x : Sample m l} (hx : full (mat x)) :
    Function.Injective (signedRow x) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  rw [← single_signedRow, ← single_signedRow] at h
  have he := congrFun ((full_iff_real_vecMul_injective _).mp hx h) i
  by_cases hij : i = j
  · subst j
    cases s <;> cases t <;> first | rfl | norm_num [Pi.single_apply] at he
  · cases s <;> norm_num [Pi.single_apply, hij] at he

/-- Existing vertices are the rows of either sign which lie in the cube. -/
def existing (x : Sample m l) (b : Fin l → Bool) : Prop :=
  ∃ p, signedRow x p = cubeVertex b

private theorem signedRow_is_vertex (x : Sample m l) (p : Fin m × Bool) :
    (∃ b, signedRow x p = cubeVertex b) ↔ ∀ j, x j p.1 ≠ 0 := by
  constructor
  · rintro ⟨b, hb⟩ j hj
    have he := congrFun hb j
    cases hs : p.2 <;> cases ht : b j <;>
      norm_num [signedRow, cubeRow, vector, letter, cubeVertex, hj, hs, ht] at he
  · intro hp
    refine ⟨fun j => decide (signedRow x p j = 1), ?_⟩
    funext j
    have hj := hp j
    have hy : signedRow x p j = 1 ∨ signedRow x p j = -1 := by
      cases hs : p.2 <;> simp [signedRow, hs, cubeRow, vector] <;>
        generalize x j p.1 = a at hj ⊢ <;> fin_cases a <;> norm_num [letter] at *
    rcases hy with h | h <;> norm_num [cubeVertex, h]

theorem card_existing {x : Sample m l} (hx : full (mat x)) :
    ((sectionBits x).filter (existing x)).card = cubeX x := by
  let R := (univ.filter fun i => ∀ j, x j i ≠ 0) ×ˢ (univ : Finset Bool)
  have hR : R.card = cubeX x := by
    simp only [R, card_product, card_univ, Fintype.card_bool, cubeX, zeroFreeRows, mul_comm]
  have hv (p : Fin m × Bool) (hp : p ∈ R) : ∃ b, signedRow x p = cubeVertex b :=
    (signedRow_is_vertex x p).mpr (mem_filter.mp (mem_product.mp hp).1).2
  choose f hf using hv
  rw [← hR, eq_comm]
  refine card_bij f ?_ ?_ ?_
  · intro p hp
    have hmem : cubeVertex (f p hp) ∈ cubeSpan x := (hf p hp) ▸ signedRow_mem x p
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hmem⟩, p, hf p hp⟩
  · intro p hp q hq he
    apply signedRow_injective hx
    rw [hf p hp, hf q hq, he]
  · intro b hb
    obtain ⟨p, hp⟩ := (mem_filter.mp hb).2
    have hmem : p ∈ R := mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, (signedRow_is_vertex x p).mp ⟨b, hp⟩⟩, mem_univ _⟩
    exact ⟨p, hmem, cubeVertex_injective ((hf p hmem).symm.trans hp)⟩

/-- Extra vertices are counted with multiplicity one, without orienting
the first coordinate or identifying antipodes. -/
theorem card_split {x : Sample m l} (hx : full (mat x)) :
    cubeS x = cubeX x + ((sectionBits x).filter fun b => ¬existing x b).card := by
  rw [← card_existing hx, card_filter_add_card_filter_not]
  rfl

end Cube
end FiniteMath.Boundary
end
