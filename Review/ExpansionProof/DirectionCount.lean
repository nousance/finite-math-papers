module

public import Review.ExpansionProof.DirectionDefs

@[expose] public section

/-!
# Counting normalized ternary words

Count words hitting zero on every block over three letters, then remove the
two binary alphabets containing zero. Their overlap consists of the zero word.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Finset
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k)
variable {α β : Type}

private def avoidEquiv (z : α) :
    {a : β → α // ¬∃ i, a i = z} ≃ (β → {x : α // x ≠ z}) where
  toFun a i := ⟨a.val i, fun he => a.property ⟨i, he⟩⟩
  invFun b := ⟨fun i => (b i).val, fun ⟨i, he⟩ => (b i).property he⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_hits [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (z : α) :
    Fintype.card {a : β → α // ∃ i, a i = z} =
      Fintype.card α ^ Fintype.card β - (Fintype.card α - 1) ^ Fintype.card β := by
  have h := Fintype.card_subtype_compl (fun a : β → α => ∃ i, a i = z)
  have hle := Fintype.card_subtype_le (fun a : β → α => ∃ i, a i = z)
  rw [Fintype.card_congr (avoidEquiv z), Fintype.card_fun, Fintype.card_fun,
    Fintype.card_subtype_compl (fun x => x = z), Fintype.card_subtype_eq] at h
  rw [Fintype.card_fun] at hle
  omega

/-- Separate blocks without forgetting the original coordinate labels. -/
private def blocksEquiv (z : α) :
    {a : Fin m → α // ∀ j, ∃ i, C.block i = j ∧ a i = z} ≃
      ((j : Fin k) → {b : C.Block j → α // ∃ i, b i = z}) where
  toFun a j := ⟨fun i => a.val i.val, by
    obtain ⟨i, hi, he⟩ := a.property j
    exact ⟨⟨i, hi⟩, he⟩⟩
  invFun b := ⟨fun i => (b (C.block i)).val ⟨i, rfl⟩, by
    intro j
    obtain ⟨⟨i, hi⟩, he⟩ := (b j).property
    subst j
    exact ⟨i, rfl, he⟩⟩
  left_inv _ := rfl
  right_inv b := by
    funext j
    apply Subtype.ext
    funext i
    rcases i with ⟨i, rfl⟩
    rfl

theorem card_block_hits [Fintype α] [DecidableEq α] (z : α) :
    Fintype.card {a : Fin m → α // ∀ j, ∃ i, C.block i = j ∧ a i = z} =
      ∏ j, (Fintype.card α ^ C.size j - (Fintype.card α - 1) ^ C.size j) := by
  rw [Fintype.card_congr (C.blocksEquiv z), Fintype.card_pi]
  exact prod_congr rfl fun j _ => card_hits z

theorem card_normalized :
    (univ.filter C.normalized).card = ∏ j, (3^C.size j - 2^C.size j) := by
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr (Equiv.subtypeEquivRight
    (fun a : Word m => show C.normalized a ↔ ∀ j, ∃ i, C.block i = j ∧ a i = 0 from Iff.rfl))).trans
    (by simpa only [Fintype.card_fin] using C.card_block_hits (0 : Fin 3))

def avoiding (z : Fin 3) : Finset (Word m) :=
  univ.filter fun a => C.normalized a ∧ ∀ i, a i ≠ z

private def avoidingEquiv {z : Fin 3} (hz : z ≠ 0) :
    {a : Word m // C.normalized a ∧ ∀ i, a i ≠ z} ≃
      {a : Fin m → {u : Fin 3 // u ≠ z} //
        ∀ j, ∃ i, C.block i = j ∧ a i = ⟨0, hz.symm⟩} where
  toFun a := ⟨fun i => ⟨a.val i, a.property.2 i⟩, fun j => by
    obtain ⟨i, hi, h0⟩ := a.property.1 j
    exact ⟨i, hi, Subtype.ext h0⟩⟩
  invFun a := ⟨fun i => (a.val i).val, (fun j => by
    obtain ⟨i, hi, h0⟩ := a.property j
    exact ⟨i, hi, congrArg Subtype.val h0⟩), fun i => (a.val i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_avoiding {z : Fin 3} (hz : z ≠ 0) :
    (C.avoiding z).card = ∏ j, (2^C.size j - 1) := by
  rw [avoiding, ← Fintype.card_subtype, Fintype.card_congr (C.avoidingEquiv hz),
    C.card_block_hits (⟨0, hz.symm⟩ : {u : Fin 3 // u ≠ z}),
    Fintype.card_subtype_compl (fun u => u = z), Fintype.card_subtype_eq, Fintype.card_fin]
  norm_num

theorem avoiding_inter : C.avoiding 1 ∩ C.avoiding 2 = {0} := by
  ext a
  simp only [avoiding, mem_inter, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨⟨_, h⟩, _, h'⟩
    funext i
    have h1 := h i
    have h2 := h' i
    change a i = 0
    omega
  · rintro rfl
    have hn : C.normalized 0 := fun j => ⟨C.rep j, C.block_rep _, rfl⟩
    exact ⟨⟨hn, fun _ => by simp⟩, hn, fun _ => by simp⟩

theorem card_nonbinary :
    (univ.filter C.nonbinary).card + 2 * (∏ j, (2^C.size j - 1)) =
      (∏ j, (3^C.size j - 2^C.size j)) + 1 := by
  have he : univ.filter C.nonbinary =
      (univ.filter C.normalized) \ (C.avoiding 1 ∪ C.avoiding 2) := by
    ext a
    simp only [avoiding, nonbinary, mem_sdiff, mem_union, mem_filter, mem_univ, true_and]
    push Not
    tauto
  have hs : C.avoiding 1 ∪ C.avoiding 2 ⊆ univ.filter C.normalized := by
    intro a ha
    rcases mem_union.mp ha with h | h <;> exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
  have h := card_union_add_card_inter (C.avoiding 1) (C.avoiding 2)
  rw [C.avoiding_inter, card_singleton, C.card_avoiding (by decide : (1 : Fin 3) ≠ 0),
    C.card_avoiding (by decide : (2 : Fin 3) ≠ 0)] at h
  have hle := card_le_card hs
  rw [he, card_sdiff_of_subset hs, ← C.card_normalized]
  omega

end FiniteMath.Boundary.Core.SignedCopy
end
