module

public import Review.ExpansionProof.DirectionNormalize

@[expose] public section

/-!
# Simultaneous reversal and the number of representatives per space

The zero in every block determines the block offsets of a normalized word.
The common multiplier of a nonbinary word leaves only the choice of sign.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Finset
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k) {a b : Word m} {V : Space m}

def blockMax (a : Word m) (j : Fin k) : ℕ :=
  (univ.filter fun i => C.block i = j).sup (fun i => (a i).val)

theorem blockMax_lt (a : Word m) (j : Fin k) : C.blockMax a j < 3 :=
  (Finset.sup_lt_iff (by decide : (⊥ : ℕ) < 3)).mpr fun i _ => (a i).isLt

theorem le_blockMax (a : Word m) (i : Fin m) : (a i).val ≤ C.blockMax a (C.block i) :=
  le_sup (f := fun i => (a i).val) (mem_filter.mpr ⟨mem_univ _, rfl⟩)

def reverse (a : Word m) : Word m :=
  fun i => ⟨C.blockMax a (C.block i) - (a i).val,
    (Nat.sub_le _ _).trans_lt (C.blockMax_lt _ _)⟩

theorem reverse_val (a : Word m) (i : Fin m) :
    ((C.reverse a i).val : ℝ) = (C.blockMax a (C.block i) : ℝ) - (a i).val :=
  Nat.cast_sub (C.le_blockMax _ _)

theorem reverse_normalized (a : Word m) : C.normalized (C.reverse a) := by
  intro j
  let S := univ.filter (fun i => C.block i = j)
  have hs : S.Nonempty := ⟨C.rep j, mem_filter.mpr ⟨mem_univ _, C.block_rep _⟩⟩
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup S hs (fun i => (a i).val)
  have hij := (mem_filter.mp hi).2
  refine ⟨i, hij, Fin.ext ?_⟩
  change C.blockMax a (C.block i) - (a i).val = 0
  rw [hij, show C.blockMax a j = _ from he, Nat.sub_self]

theorem extend_reverse (a : Word m) :
    C.extend (C.direction (C.reverse a)) = C.extend (C.direction a) := by
  let v := fun j => (C.blockMax a j : ℝ) - 1
  apply le_antisymm <;>
    refine C.extend_le.mpr ⟨C.le_extend _, C.mem_extend_direction.mpr ⟨-1, v, fun i => ?_⟩⟩ <;>
    rw [C.orient_direction, C.reverse_val] <;> unfold v <;> ring

theorem reverse_nonbinary (ha : C.nonbinary a) : C.nonbinary (C.reverse a) := by
  apply C.nonbinary_of_not_spanned (C.reverse_normalized a)
  rw [C.extend_reverse, C.direction_span ha]
  exact fun he => C.direction_not_mem ha (he.symm ▸ C.mem_extend _)

theorem reverse_ne (ha : C.nonbinary a) : C.reverse a ≠ a := by
  intro he
  obtain ⟨i, hi⟩ := ha.2.1
  obtain ⟨j, hj, hz⟩ := ha.1 (C.block i)
  have h1 := C.reverse_val a i
  have h0 := C.reverse_val a j
  rw [he, hi] at h1
  rw [he, hz, hj] at h0
  norm_num at h1 h0
  linarith

/-- Translation within blocks does not identify distinct normalized words. -/
theorem normalized_eq (ha : C.normalized a) (hb : C.normalized b) {v : Fin k → ℝ}
    (h : ∀ i, ((a i).val : ℝ) = v (C.block i) + (b i).val) : a = b := by
  have hv (j) : v j = 0 := by
    obtain ⟨i, hi, h0⟩ := ha j
    obtain ⟨t, ht, h1⟩ := hb j
    have h' := h i
    have h'' := h t
    rw [hi, h0] at h'
    rw [ht, h1] at h''
    simp only [Fin.val_zero, Nat.cast_zero] at h' h''
    linarith [Nat.cast_nonneg (α := ℝ) (b i).val, Nat.cast_nonneg (α := ℝ) (a t).val]
  funext i
  apply Fin.ext
  exact Nat.cast_injective (R := ℝ) (by rw [h, hv, zero_add])

theorem direction_eq_iff (ha : C.nonbinary a) (hb : C.nonbinary b) :
    C.extend (C.direction a) = C.extend (C.direction b) ↔ a = b ∨ a = C.reverse b := by
  constructor
  · intro he
    have hm : C.direction a ∈ C.extend (C.direction b) := he ▸ C.mem_extend _
    obtain ⟨t, v, hv⟩ := C.mem_extend_direction.mp hm
    rcases C.multiplier hb (C.direction_ternary a) hv with rfl | rfl | rfl
    · exact (C.direction_not_mem ha (C.mem_space_iff_offsets.mpr
        ⟨v, fun i => by rw [hv, zero_mul, add_zero]⟩)).elim
    · left
      apply C.normalized_eq ha.1 hb.1 (v := fun j => v j + 1)
      intro i
      have h := hv i
      rw [C.orient_direction, one_mul] at h
      linarith
    · right
      apply C.normalized_eq ha.1 (C.reverse_normalized b)
        (v := fun j => v j + 1 - (C.blockMax b j : ℝ))
      intro i
      rw [C.reverse_val]
      have h := hv i
      rw [C.orient_direction] at h
      linarith
  · rintro (rfl | rfl)
    · rfl
    · exact C.extend_reverse b

theorem extra_fiber (h : V ∈ C.extra) :
    ((univ.filter C.nonbinary).filter (fun a => C.extend (C.direction a) = V)).card = 2 := by
  obtain ⟨a, ha, rfl⟩ := C.mem_extra.mp h
  have he : (univ.filter C.nonbinary).filter
      (fun b => C.extend (C.direction b) = C.extend (C.direction a)) = {a, C.reverse a} := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · exact fun ⟨hb, he⟩ => (C.direction_eq_iff hb ha).mp he
    · rintro (rfl | rfl)
      · exact ⟨ha, rfl⟩
      · exact ⟨C.reverse_nonbinary ha, C.extend_reverse a⟩
  rw [he, card_pair (C.reverse_ne ha).symm]

/-- Any further condition on spaces can be counted on normalized words and
divided by two. No invariance hypothesis on a separate code test is needed. -/
theorem card_extra_filter (P : Space m → Prop) [DecidablePred P] :
    2 * (C.extra.filter P).card =
      ((univ.filter C.nonbinary).filter (fun a => P (C.extend (C.direction a)))).card := by
  let f := fun a => C.extend (C.direction a)
  let S := univ.filter C.nonbinary
  have hm : Set.MapsTo f (↑(S.filter fun a => P (f a))) (↑(C.extra.filter P)) := by
    intro a ha
    obtain ⟨ha, hP⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ ha, hP⟩
  have hf (V) (hV : V ∈ C.extra.filter P) :
      ((S.filter fun a => P (f a)).filter (fun a => f a = V)).card = 2 := by
    obtain ⟨hV, hP⟩ := mem_filter.mp hV
    have he : (S.filter (fun a => P (f a))).filter (fun a => f a = V) =
        S.filter (fun a => f a = V) := by
      ext a
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hP⟩, h.2⟩⟩
    rw [he]
    exact C.extra_fiber hV
  have he := card_eq_sum_card_fiberwise hm
  rw [sum_congr rfl hf, sum_const, smul_eq_mul, mul_comm] at he
  exact he.symm

theorem card_extra_words :
    2 * C.extra.card = (univ.filter C.nonbinary).card := by
  simpa using C.card_extra_filter (fun _ => True)

end FiniteMath.Boundary.Core.SignedCopy
end
