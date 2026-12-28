module

public import Review.CliqueCountProof.CliquePadding
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Order.Antichain
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Order.UpperLowerSetTopology

@[expose] public section

/-! # Topologies, orders and graphs on `n` points

The open sets of a finite topology are the lower sets of a preorder. For a T₀ topology the preorder
is an order, and its lower sets correspond to its antichains. -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical Topology

/-- The number of open sets of a topology on `n` points. -/
def openCount {n : ℕ} (t : TopologicalSpace (Fin n)) : ℕ := {U : Set (Fin n) | IsOpen[t] U}.ncard

/-- The numbers of open sets of all topologies on `n` points. -/
def T (n : ℕ) : Set ℕ := {k | ∃ t : TopologicalSpace (Fin n), openCount t = k}

/-- The numbers of open sets of the T₀ topologies on `n` points. -/
def T₀ (n : ℕ) : Set ℕ := {k | ∃ t : TopologicalSpace (Fin n), @T0Space (Fin n) t ∧ openCount t = k}

/-- The number of antichains of an order on `n` points, counting the empty one. -/
def antichainCount {n : ℕ} (P : PartialOrder (Fin n)) : ℕ :=
  {S : Set (Fin n) | IsAntichain P.le S}.ncard

/-- The same for an order on any type. -/
def anti (α : Type*) [PartialOrder α] : ℕ := {S : Set α | IsAntichain (· ≤ ·) S}.ncard

/-- The number of open sets of a space. -/
def opens (X : Type*) [TopologicalSpace X] : ℕ := {U : Set X | IsOpen U}.ncard

/-- Lower sets correspond to antichains. -/
theorem lower_count (α : Type*) [PartialOrder α] [Finite α] :
    {U : Set α | IsLowerSet U}.ncard = anti α := by
  symm
  refine Set.ncard_congr (fun S _ => {x | ∃ y ∈ S, x ≤ y}) ?_ ?_ ?_
  · rintro S - x y hyx ⟨z, hz, hxz⟩
    exact ⟨z, hz, hyx.trans hxz⟩
  · intro S S' hS hS' h
    have key : ∀ A B : Set α, IsAntichain (· ≤ ·) A → {x | ∃ y ∈ A, x ≤ y} = {x | ∃ y ∈ B, x ≤ y} →
        IsAntichain (· ≤ ·) B → A ⊆ B := by
      intro A B hA hAB hB a ha
      obtain ⟨b, hb, hab⟩ : a ∈ {x | ∃ y ∈ B, x ≤ y} := hAB ▸ ⟨a, ha, le_rfl⟩
      obtain ⟨c, hc, hbc⟩ : b ∈ {x | ∃ y ∈ A, x ≤ y} := hAB ▸ ⟨b, hb, le_rfl⟩
      have h1 : a = c := hA.eq ha hc (hab.trans hbc)
      have h2 : a = b := le_antisymm hab (h1 ▸ hbc)
      exact h2 ▸ hb
    exact Set.Subset.antisymm (key S S' hS h hS') (key S' S hS' h.symm hS)
  · intro U hU
    refine ⟨{x | Maximal (· ∈ U) x}, ?_, ?_⟩
    · intro a ha b hb hab hle
      exact hab (le_antisymm hle (ha.2 hb.1 hle))
    · ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        exact hU hxy hy.1
      · intro hx
        obtain ⟨y, hxy, hy⟩ := (Set.toFinite U).exists_le_maximal hx
        exact ⟨y, hy, hxy⟩

/-- The order of a finite T₀ space: `x ≤ y` if every open set with `y` contains `x`. -/
@[instance_reducible] def belowOrder (X : Type*) [TopologicalSpace X] [T0Space X] : PartialOrder X where
  le x y := x ⤳ y
  le_refl x := specializes_rfl
  le_trans x y z h h' := h.trans h'
  le_antisymm x y h h' := (h.antisymm h').eq

theorem opens_eq (X : Type*) [TopologicalSpace X] [T0Space X] [Finite X] :
    opens X = @anti X (belowOrder X) := by
  let _ := belowOrder X
  rw [← lower_count]
  unfold opens
  congr 1
  ext U
  exact isOpen_iff_forall_specializes.trans
    ⟨fun h a b hba ha => h b a hba ha, fun h x y hxy hy => h hxy hy⟩

/-- The lower sets of an order form a T₀ topology. -/
theorem lower_t0 (α : Type*) [P : PartialOrder α] : @T0Space α (Topology.lowerSet α) := by
  let _ := Topology.lowerSet α
  refine ⟨fun x y h => ?_⟩
  have key : ∀ a b : α, Inseparable a b → a ≤ b := fun a b h =>
    (h.mem_open_iff (s := Set.Iic b) (IsLowerSet.Iic b)).mpr (Set.mem_Iic.mpr le_rfl)
  exact le_antisymm (key x y h) (key y x h.symm)

theorem lower_opens (α : Type*) [P : PartialOrder α] [Finite α] :
    @opens α (Topology.lowerSet α) = anti α := lower_count α

/-- The first part of the proposition on topologies and orders. -/
theorem T₀_eq (n : ℕ) : T₀ n = {k | ∃ P : PartialOrder (Fin n), antichainCount P = k} := by
  ext k
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨@belowOrder (Fin n) t ht, (@opens_eq (Fin n) t ht _).symm⟩
  · rintro ⟨P, rfl⟩
    exact ⟨@Topology.lowerSet (Fin n) P.toPreorder, @lower_t0 (Fin n) P, @lower_opens (Fin n) P _⟩

/-- An order isomorphism keeps the number of antichains. -/
theorem anti_congr {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α ≃o β) :
    anti α = anti β := by
  refine Set.ncard_congr (fun S _ => e '' S) ?_ ?_ ?_
  · intro S hS
    exact hS.image_iso e
  · intro S S' _ _ h
    exact e.injective.image_injective h
  · intro S hS
    exact ⟨e.symm '' S, hS.image_iso e.symm, by simp [Set.image_image]⟩

/-- An order on a type with `n` elements gives an element of `T₀(n)`. -/
theorem anti_mem {n : ℕ} (α : Type*) [P : PartialOrder α] [Finite α] (h : Nat.card α = n) :
    ∃ P : PartialOrder (Fin n), antichainCount P = anti α := by
  let e : α ≃ Fin n := Finite.equivFinOfCardEq h
  let Q : PartialOrder (Fin n) := PartialOrder.lift e.symm e.symm.injective
  exact ⟨Q, (@anti_congr (Fin n) α Q P
    { toEquiv := e.symm, map_rel_iff' := Iff.rfl })⟩

/-- The incomparability graph. -/
def incomparable {n : ℕ} (P : PartialOrder (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := ¬P.le a b ∧ ¬P.le b a
  symm := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  loopless := ⟨fun a h => h.1 (P.le_refl a)⟩

/-- The antichains of an order are the cliques of its incomparability graph. -/
theorem clique_eq_antichain {n : ℕ} (P : PartialOrder (Fin n)) :
    #(CliqueCounts.cliques (incomparable P)) = antichainCount P := by
  unfold antichainCount
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun S _ => (S : Set (Fin n))) ?_ (fun _ _ _ _ h => Finset.coe_injective h) ?_
  · intro S hS a ha b hb hab
    have h : (incomparable P).IsClique (S : Set (Fin n)) := by simpa [CliqueCounts.cliques] using hS
    exact (h ha hb hab).1
  · intro S hS
    refine ⟨S.toFinset, ?_, by simp⟩
    have h : (incomparable P).IsClique S := fun a ha b hb hab => ⟨hS ha hb hab, hS hb ha hab.symm⟩
    simpa [CliqueCounts.cliques] using h

theorem T₀_sub (n : ℕ) : T₀ n ⊆ (CliqueCounts.spectrum n : Set ℕ) := by
  rw [T₀_eq]
  rintro k ⟨P, rfl⟩
  rw [← clique_eq_antichain]
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨incomparable P, Finset.mem_univ _, rfl⟩)

/-! ## All topologies -/

/-- A surjection carries a topology back, with the same number of open sets. -/
theorem opens_induced {X Y : Type*} (t : TopologicalSpace Y) {f : X → Y} (hf : f.Surjective) :
    @opens X (TopologicalSpace.induced f t) = opens Y := by
  symm
  refine Set.ncard_congr (fun U _ => f ⁻¹' U) ?_ ?_ ?_
  · intro U hU
    exact ⟨U, hU, rfl⟩
  · intro U U' _ _ h
    exact hf.preimage_injective h
  · rintro _ ⟨U, hU, rfl⟩
    exact ⟨U, hU, rfl⟩

/-- Points in the same open sets are identified. -/
theorem opens_quotient (X : Type*) [TopologicalSpace X] :
    opens (SeparationQuotient X) = opens X := by
  rw [← opens_induced _ SeparationQuotient.surjective_mk, ← SeparationQuotient.isInducing_mk.eq_induced]

/-- The topologies on `n` points have the numbers of the T₀ topologies on `1, …, n` points. -/
theorem T_eq {n : ℕ} (hn : 1 ≤ n) : T n = ⋃ i ∈ Set.Icc 1 n, T₀ i := by
  ext k
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, rfl⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Finite (SeparationQuotient (Fin n)) := Finite.of_surjective _ SeparationQuotient.surjective_mk
    refine ⟨Nat.card (SeparationQuotient (Fin n)), ⟨Nat.card_pos, ?_⟩, ?_⟩
    · have h := Nat.card_le_card_of_surjective _ (SeparationQuotient.surjective_mk (X := Fin n))
      simpa using h
    · obtain ⟨P, hP⟩ := @anti_mem _ (SeparationQuotient (Fin n)) (belowOrder _) _ rfl
      rw [T₀_eq]
      refine ⟨P, hP.trans ?_⟩
      rw [← opens_eq, opens_quotient]
      rfl
  · rintro ⟨i, ⟨hi, hin⟩, t, -, rfl⟩
    let f : Fin n → Fin i := fun x => if h : x.val < i then ⟨x, h⟩ else ⟨0, hi⟩
    have hf : f.Surjective := fun y => ⟨⟨y, y.2.trans_le hin⟩, by simp [f]⟩
    exact ⟨TopologicalSpace.induced f t, opens_induced t hf⟩

/-- A chain of `n` points has `n + 1` antichains. -/
theorem chain_count (n : ℕ) : antichainCount (inferInstance : PartialOrder (Fin n)) = n+1 := by
  have h : {S : Set (Fin n) | IsAntichain (· ≤ ·) S} = insert ∅ (Set.range fun x => {x}) := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_range]
    constructor
    · intro hS
      rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
      · exact Or.inl h
      · refine Or.inr ⟨x, (Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => ?_⟩).symm⟩
        rcases le_total x y with h | h
        · exact (hS.eq hx hy h).symm
        · exact hS.eq hy hx h
    · rintro (rfl | ⟨x, rfl⟩)
      · exact IsAntichain.empty
      · exact IsAntichain.singleton
  change {S : Set (Fin n) | IsAntichain (· ≤ ·) S}.ncard = n+1
  rw [h, Set.ncard_insert_of_notMem (by simp), Set.ncard_range_of_injective (Set.singleton_injective)]
  simp

theorem T_sup {n : ℕ} (hn : 1 ≤ n) : T₀ n ∪ Set.Icc 2 (n+1) ⊆ T n := by
  rw [T_eq hn]
  rintro k (hk | ⟨h2, hk⟩)
  · exact Set.mem_biUnion (Set.mem_Icc.mpr ⟨hn, le_rfl⟩) hk
  · refine Set.mem_biUnion (x := k-1) (Set.mem_Icc.mpr ⟨by omega, by omega⟩) ?_
    rw [T₀_eq]
    exact ⟨_, (chain_count (k-1)).trans (by omega)⟩

theorem two_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ∈ T n) : 2 ≤ k := by
  obtain ⟨t, rfl⟩ := hk
  have h : ({∅, Set.univ} : Set (Set (Fin n))) ⊆ {U : Set (Fin n) | IsOpen[t] U} := by
    rintro U (rfl | rfl)
    · exact @isOpen_empty _ t
    · exact @isOpen_univ _ t
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h2 := Set.ncard_le_ncard h (Set.toFinite _)
  rwa [Set.ncard_pair Set.empty_ne_univ] at h2

theorem T_sub {n : ℕ} (hn : 1 ≤ n) : T n ⊆ (CliqueCounts.spectrum n : Set ℕ) ∪ Set.Icc 2 n := by
  intro k hk
  by_cases h : k ≤ n
  · exact Or.inr ⟨two_le hn hk, h⟩
  · rw [T_eq hn] at hk
    obtain ⟨i, hi, hk⟩ := Set.mem_iUnion₂.mp hk
    exact Or.inl (Finset.mem_coe.mpr
      (CliqueCounts.pad hi.2 (not_le.mp h) (Finset.mem_coe.mp (T₀_sub i hk))))

end CliqueTopology
