module

public import Review.ExpansionProof.SixLabelBasis

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

namespace FourCube

/-!
# Multiplicity of a basis presentation

Each allowed space occurs once for each ordering and orientation of its
four sign pairs. The identification is made on the labelled rows themselves,
including arrays with repeated projective columns.
-/

abbrev Reordering := Equiv.Perm Index × (Index → Bool)

def reorder (A : Rows m) (u : Reordering) : Rows m :=
  fun i => signedRow A (u.1 i, u.2 i)

theorem reorder_injective {A : Rows m} (h : Good (rays A)) : Injective (reorder A) := by
  intro u v he
  have hq (i : Index) : (u.1 i, u.2 i) = (v.1 i, v.2 i) :=
    signedRow_injective (synth_injective h) (congrFun he i)
  exact Prod.ext (Equiv.ext fun i => congrArg Prod.fst (hq i))
    (funext fun i => congrArg Prod.snd (hq i))

theorem recover (A B : Rows m) (i : Index) (q : Choice)
    (he : B i = signedRow A q) :
    signedRow B (i,q.2) = A q.1 := by
  funext j
  simp [signedRow, he]

theorem rowSpan_reorder (A : Rows m) (u : Reordering) :
    rowSpan (reorder A u) = rowSpan A := by
  apply le_antisymm
  · exact rowSpan_le.mpr fun i => mem_accepted.mp (signedRow_mem A (u.1 i,u.2 i))
  · apply rowSpan_le.mpr
    intro i
    obtain ⟨j,rfl⟩ := u.1.surjective i
    have he := recover A (reorder A u) j (u.1 j,u.2 j) rfl
    exact mem_accepted.mp (he ▸ signedRow_mem (reorder A u) (j,u.2 j))

theorem exists_reorder {A B : Rows m} (ha : Good (rays A))
    (h : rowSpan B = rowSpan A) : ∃ u, reorder A u = B := by
  have hb := good_iff.mpr (h.symm ▸ good_iff.mp ha)
  have hs (i : Index) : ∃ q, B i = signedRow A q := by
    have hi := row_mem B i
    rw [h, accepted_of_good ha] at hi
    obtain ⟨q,-,hq⟩ := mem_image.mp hi
    exact ⟨q,hq.symm⟩
  choose q hq using hs
  have hj : Injective (fun i => (q i).1) := by
    intro i j e
    change (q i).1 = (q j).1 at e
    have he : signedRow B (i,(q i).2) = signedRow B (j,(q j).2) := by
      rw [recover A B i (q i) (hq i), recover A B j (q j) (hq j), e]
    exact congrArg Prod.fst (signedRow_injective (synth_injective hb) he)
  let p : Equiv.Perm Index := Equiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hj,rfl⟩)
  exact ⟨(p, fun i => (q i).2), funext fun i => (hq i).symm⟩

def arrays (m : ℕ) : Finset (Rows m) := univ.filter (fun A => Good (rays A))

@[simp] theorem mem_arrays {A : Rows m} :
    A ∈ arrays m ↔ rowSpan A ∈ fourSpaces m := by simp [arrays, good_iff]

theorem array_fiber {V : Space m} (h : V ∈ fourSpaces m) :
    ((arrays m).filter (fun A => rowSpan A = V)).card = 384 := by
  obtain ⟨A,rfl⟩ := exists_rows h
  have ha := good_iff.mpr h
  have he : (arrays m).filter (fun B => rowSpan B = rowSpan A) =
      univ.image (reorder A) := by
    ext B
    rw [mem_filter, mem_arrays, mem_image]
    constructor
    · rintro ⟨-,he⟩
      obtain ⟨u,rfl⟩ := exists_reorder ha he
      exact ⟨u,mem_univ _,rfl⟩
    · rintro ⟨u,-,rfl⟩
      rw [rowSpan_reorder]
      exact ⟨h,rfl⟩
  rw [he, card_image_of_injective _ (reorder_injective ha), card_univ]
  simp only [Reordering, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  decide

theorem arrays_card (m : ℕ) :
    (arrays m).card = (fourSpaces m).card * 384 := by
  have ht : Set.MapsTo (rowSpan (m := m)) (↑(arrays m)) (↑(fourSpaces m)) :=
    fun _ h => mem_arrays.mp h
  rw [card_eq_sum_card_fiberwise ht, sum_congr rfl (fun _ h => array_fiber h)]
  simp

end FourCube

end FiniteMath.Boundary.Expansion.Sixth
end
