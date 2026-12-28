module

public import Review.ExpansionProof.SixLabel
public import Review.ExpansionProof.CoreHalf

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

namespace FourCube

/-!
# Signed copies in the four-row presentation

The projective column of a label records its coordinate functional up
to sign. Thus reduced spaces correspond precisely to injections into
the eight projective columns.
-/

def ray (A : Rows m) (j : Fin m) : Ray := (col A j).1

theorem ray_assemble (z : (Fin m → Ray) × (Fin m → Bool)) :
    ray (assemble m z) = z.1 := by
  funext j
  change (columnEquiv.symm (columnEquiv (z.1 j, z.2 j))).1 = _
  rw [Equiv.symm_apply_apply]

theorem copy_iff {A : Rows m} {i j : Fin m} :
    CopyAt (rowSpan A) i j ↔ ray A i = ray A j := by
  constructor
  · rintro ⟨b,hb⟩
    have h : decode (col A i) = decode ((col A j).1,twist b (col A j).2) := by
      apply signs_injective
      rw [signs_decode, signs_decode]
      simp only [sign_twist, mul_smul]
      rw [← signs_col, ← signs_col]
      exact funext fun k => hb _ (mem_accepted.mp (row_mem A k))
    have hi := decode_bijective.injective h
    have hh := congrArg Prod.fst hi
    exact hh
  · intro he
    refine ⟨twist (col A i).2 (col A j).2, ?_⟩
    rintro _ ⟨x,rfl⟩
    unfold ray at he
    rw [synth_apply, synth_apply, sign_twist, he]
    rw [mul_assoc, ← mul_assoc (sign (col A j).2), Core.sign_mul_self, one_mul]

theorem reduced_iff {A : Rows m} (ha : Good (rays A)) :
    Reduced (rowSpan A) ↔ Injective (ray A) := by
  constructor
  · exact fun hr i j he => hr.2 i j (copy_iff.mpr he)
  · exact fun hi => ⟨fun i => by rw [active_rowSpan ha]; exact mem_univ _,
      fun _ _ he => hi (copy_iff.mp he)⟩

def reducedArrays (m : ℕ) : Finset (Rows m) :=
  (arrays m).filter (fun A => Injective (ray A))

@[simp] theorem mem_reducedArrays {A : Rows m} :
    A ∈ reducedArrays m ↔ rowSpan A ∈ (fourSpaces m).filter Reduced := by
  rw [reducedArrays, mem_filter, mem_arrays, mem_filter]
  exact and_congr_right fun h => (reduced_iff (good_iff.mpr h)).symm

theorem reducedArrays_card (m : ℕ) :
    (reducedArrays m).card = ((fourSpaces m).filter Reduced).card * 384 := by
  have ht : Set.MapsTo (rowSpan (m := m)) (↑(reducedArrays m))
      (↑((fourSpaces m).filter Reduced)) := fun _ h => mem_reducedArrays.mp h
  have hf (V : Space m) (h : V ∈ (fourSpaces m).filter Reduced) :
      ((reducedArrays m).filter (fun A => rowSpan A = V)).card = 384 := by
    have he : (reducedArrays m).filter (fun A => rowSpan A = V) =
        (arrays m).filter (fun A => rowSpan A = V) := by
      ext A
      rw [mem_filter, mem_reducedArrays, mem_filter, mem_filter, mem_arrays]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,
        fun hA => ⟨⟨hA.1,hA.2.symm ▸ (mem_filter.mp h).2⟩,hA.2⟩⟩
    rw [he, array_fiber (mem_filter.mp h).1]
  rw [card_eq_sum_card_fiberwise ht, sum_congr rfl hf]
  simp

theorem reduced_size {V : Space m} (h : V ∈ (fourSpaces m).filter Reduced) : m ≤ 8 := by
  obtain ⟨A,rfl⟩ := exists_rows (mem_filter.mp h).1
  have hi := (reduced_iff (good_iff.mpr (mem_filter.mp h).1)).mp (mem_filter.mp h).2
  simpa [Ray, Index] using Fintype.card_le_of_injective _ hi

end FourCube

end FiniteMath.Boundary.Expansion.Sixth
end
