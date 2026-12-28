module

public import Review.BlocksBudgetProof.Shorten
public import Mathlib.Data.Finset.Sort

set_option linter.unusedSectionVars false
@[expose] public section

/-! # A long enough group of every block for every size -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Budget
open Rates Fit Transfer Design

variable {ι : Type*} [Fintype ι] {b : ℕ}

theorem early {n : ℕ} (S : Finset (Fin n)) {i c : ℕ} (h : i+1 ≤ (S.filter fun j => j.val < c).card)
    (hi : i < S.card) : (S.orderEmbOfFin rfl ⟨i, hi⟩).val < c := by
  by_contra no
  push Not at no
  have sub : (S.filter fun j => j.val < c) ⊆
      ((univ : Finset (Fin S.card)).filter fun a => a.val < i).image (S.orderEmbOfFin rfl) := by
    intro j hj
    obtain ⟨jS, jc⟩ := Finset.mem_filter.mp hj
    obtain ⟨a, rfl⟩ : j ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact jS
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩)
    have : S.orderEmbOfFin rfl a < S.orderEmbOfFin rfl ⟨i, hi⟩ := Fin.lt_def.mpr (jc.trans_le no)
    exact (S.orderEmbOfFin rfl).lt_iff_lt.mp this
  have c1 := (Finset.card_le_card sub).trans Finset.card_image_le
  have c2 : ((univ : Finset (Fin S.card)).filter fun a => a.val < i).card ≤ i := by
    calc _ ≤ (range i).card := Finset.card_le_card_of_injOn (fun a => a.val)
          (fun a ha => by simpa using ha) (Fin.val_injective.injOn)
      _ = i := card_range i
  omega

theorem served_places {K k : ℕ} {β : Fin (K*k) → Blk ι b} (h : served K β) :
    ∃ f : Blk ι b × Fin k → Fin (K*k), Function.Injective f ∧
      ∀ B i, β (f (B, i)) = B ∧ (f (B, i)).val < K*(i.val+1) := by
  let S (B : Blk ι b) : Finset (Fin (K*k)) := univ.filter fun j => β j = B
  have cnt (B) (i : Fin k) : i.val+1 ≤ ((S B).filter fun j => j.val < K*(i.val+1)).card := by
    refine (h B i).trans ?_
    unfold times
    refine Finset.card_le_card_of_injOn (Fin.castLE (Nat.mul_le_mul_left K i.2)) (fun j hj => ?_)
      (Fin.castLE_injective _).injOn
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj
    simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨hj, j.2⟩
  have big (B) (i : Fin k) : i.val < (S B).card :=
    lt_of_lt_of_le (Nat.lt_succ_self _) ((cnt B i).trans (Finset.card_le_card (Finset.filter_subset _ _)))
  let f (x : Blk ι b × Fin k) : Fin (K*k) := (S x.1).orderEmbOfFin rfl ⟨x.2.val, big x.1 x.2⟩
  have blk (B) (i) : β (f (B, i)) = B :=
    (Finset.mem_filter.mp ((S B).orderEmbOfFin_mem rfl ⟨i.val, big B i⟩)).2
  refine ⟨f, fun x y e => ?_, fun B i => ⟨blk B i, early (S B) (cnt B i) (big B i)⟩⟩
  obtain ⟨B, i⟩ := x
  obtain ⟨B', i'⟩ := y
  obtain rfl : B = B' := by rw [← blk B i, ← blk B' i', e]
  have := ((S B).orderEmbOfFin rfl).injective e
  exact Prod.ext rfl (Fin.ext (by simpa using this))

end Budget
end ChangingBlocks
