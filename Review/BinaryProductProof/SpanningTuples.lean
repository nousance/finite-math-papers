module

public import Review.BinaryProductProof.SpanningSubsets
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! # Sets and their ordered, oriented versions -/

noncomputable section
namespace SignProjection.Spanning

open Finset
open scoped Classical Nat

variable {r b : ℕ}

/-- No two entries are equal or opposite. -/
def Dis {V : Type*} [Neg V] {b : ℕ} (C : Fin b → V) : Prop := ∀ i j, i ≠ j → C i ≠ C j ∧ C i ≠ -C j

def signed (S : Finset (Space r)) (b : ℕ) : Finset (Fin b → Space r) :=
  (Fintype.piFinset fun _ => S ∪ S.image Neg.neg).filter Dis

def pick (S : Finset (Space r)) (x : Space r) : Space r := if x ∈ S then x else -x

def trace (S : Finset (Space r)) (C : Fin b → Space r) : Finset (Space r) :=
  univ.image fun i => pick S (C i)

theorem mem_signed {S : Finset (Space r)} {C : Fin b → Space r} :
    C ∈ signed S b ↔ (∀ i, C i ∈ S ∨ -C i ∈ S) ∧ Dis C := by
  rw [signed, mem_filter, Fintype.mem_piFinset]
  refine and_congr (forall_congr' fun i => ?_) Iff.rfl
  rw [mem_union, mem_image]
  exact or_congr Iff.rfl ⟨fun ⟨y, hy, e⟩ => by rwa [← e, neg_neg], fun h => ⟨_, h, neg_neg _⟩⟩

variable {S : Finset (Space r)}

theorem pick_mem {x : Space r} (h : x ∈ S ∨ -x ∈ S) : pick S x ∈ S := by
  unfold pick
  split
  · exact ‹_›
  · exact h.resolve_left ‹_›

theorem pick_eq (x : Space r) : pick S x = x ∨ pick S x = -x := by
  unfold pick
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem pick_injective {C : Fin b → Space r} (h : Dis C) :
    Function.Injective fun i => pick S (C i) := by
  intro i j e
  by_contra ne
  have h' := h i j ne
  change pick S (C i) = pick S (C j) at e
  rcases pick_eq (S := S) (C i) with a | a <;> rcases pick_eq (S := S) (C j) with c | c <;>
    rw [a, c] at e
  · exact h'.1 e
  · exact h'.2 e
  · exact h'.2 (by rw [← e, neg_neg])
  · exact h'.1 (neg_injective e)

theorem trace_mem {C : Fin b → Space r} (h : C ∈ signed S b) : trace S C ∈ S.powersetCard b := by
  obtain ⟨mem, dis⟩ := mem_signed.mp h
  rw [mem_powersetCard]
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact pick_mem (mem i)
  · rw [trace, card_image_of_injective _ (pick_injective dis), card_univ, Fintype.card_fin]

variable (hS : ∀ x ∈ S, -x ∉ S)
include hS

theorem pick_self {x : Space r} (h : x ∈ S) (c : Bool) : pick S (if c then x else -x) = x := by
  cases c <;> simp [pick, h, hS x h]

theorem fibre_card {P : Finset (Space r)} (hP : P ∈ S.powersetCard b) :
    #((signed S b).filter fun C => trace S C = P) = 2^b * b ! := by
  obtain ⟨sub, card⟩ := mem_powersetCard.mp hP
  have size : Fintype.card ((Fin b → Bool) × (Fin b ≃ P)) = 2^b * b ! := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_equiv ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card])).symm),
      Fintype.card_fin]
  rw [← size, ← card_univ]
  symm
  refine card_nbij (fun p i => if p.1 i then (p.2 i).val else -(p.2 i).val) ?_ ?_ ?_
  · intro p _
    have inS : ∀ i, (p.2 i).val ∈ S := fun i => sub (p.2 i).property
    rw [mem_coe, mem_filter, mem_signed]
    refine ⟨⟨fun i => ?_, fun i j ne => ?_⟩, ?_⟩
    · cases h : p.1 i <;> simp [h, inS]
    · have a : (p.2 i).val ≠ (p.2 j).val := fun e => ne (p.2.injective (Subtype.ext e))
      have b : (p.2 i).val ≠ -(p.2 j).val := fun e => hS _ (inS j) (e ▸ inS i)
      have c : -(p.2 i).val ≠ (p.2 j).val := fun e => b (by rw [← e, neg_neg])
      cases h : p.1 i <;> cases h' : p.1 j <;> simp [h, h', a, b, c]
    · ext x
      simp only [trace, mem_image, mem_univ, true_and, pick_self hS (inS _)]
      constructor
      · rintro ⟨i, rfl⟩
        exact (p.2 i).property
      · intro hx
        exact ⟨p.2.symm ⟨x, hx⟩, by simp⟩
  · intro p _ q _ e
    have same : ∀ i, (p.2 i).val = (q.2 i).val := by
      intro i
      have h := congrArg (pick S) (congrFun e i)
      simpa only [pick_self hS (sub (p.2 i).property), pick_self hS (sub (q.2 i).property)] using h
    refine Prod.ext (funext fun i => ?_) (Equiv.ext fun i => Subtype.ext (same i))
    have h := congrFun e i
    have n : (q.2 i).val ≠ -(q.2 i).val := fun e =>
      hS _ (sub (q.2 i).property) (e ▸ sub (q.2 i).property)
    simp only [same i] at h
    cases a : p.1 i <;> cases c : q.1 i <;> simp [a, c] at h ⊢
    · exact n h.symm
    · exact n h
  · intro C hC
    rw [mem_coe, mem_filter] at hC
    obtain ⟨hC, tr⟩ := hC
    obtain ⟨mem, dis⟩ := mem_signed.mp hC
    have inP : ∀ i, pick S (C i) ∈ P := fun i => tr ▸ mem_image_of_mem _ (mem_univ i)
    let e : Fin b ≃ P := Equiv.ofBijective (fun i => ⟨pick S (C i), inP i⟩) (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => ?_, ?_⟩
      · exact pick_injective dis (congrArg Subtype.val h)
      · rw [Fintype.card_fin, Fintype.card_coe, card])
    refine ⟨(fun i => decide (C i ∈ S), e), mem_coe.mpr (mem_univ _), funext fun i => ?_⟩
    change (if decide (C i ∈ S) = true then pick S (C i) else -pick S (C i)) = C i
    by_cases h : C i ∈ S <;> simp [pick, h]

/-- Every set of `b` elements has `2^b b!` ordered and oriented versions. -/
theorem sum_signed (ψ : Finset (Space r) → ℚ) :
    ∑ C ∈ signed S b, ψ (trace S C) = (2^b * b ! : ℕ) * ∑ P ∈ S.powersetCard b, ψ P := by
  rw [← sum_fiberwise_of_maps_to (g := trace S) (t := S.powersetCard b) fun C hC => trace_mem hC,
    mul_sum]
  refine sum_congr rfl fun P hP => ?_
  rw [sum_congr rfl fun C hC => by rw [(mem_filter.mp hC).2], sum_const, fibre_card hS hP,
    nsmul_eq_mul]

omit hS in
theorem span_trace (C : Fin b → Space r) :
    Spans (trace S C) ↔ Submodule.span ℝ (Set.range C) = ⊤ := by
  have e : Submodule.span ℝ (trace S C : Set (Space r)) = Submodule.span ℝ (Set.range C) := by
    apply le_antisymm <;> refine Submodule.span_le.mpr ?_
    · intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      have h : C i ∈ Submodule.span ℝ (Set.range C) := Submodule.subset_span ⟨i, rfl⟩
      rcases pick_eq (S := S) (C i) with a | a <;> rw [a]
      · exact h
      · exact Submodule.neg_mem _ h
    · rintro _ ⟨i, rfl⟩
      have h : pick S (C i) ∈ Submodule.span ℝ (trace S C : Set (Space r)) :=
        Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _ (mem_univ i)))
      rcases pick_eq (S := S) (C i) with a | a <;> rw [a] at h
      · exact h
      · exact (Submodule.neg_mem_iff _).mp h
  unfold Spans
  rw [e]

end SignProjection.Spanning
