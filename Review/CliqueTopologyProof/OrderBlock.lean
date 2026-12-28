module

public import Review.CliqueTopologyProof.Frame
public import Review.CliqueTopologyProof.OrderAddresses

@[expose] public section

/-! # One block of an order

The points of a block, the groups of core points that they see, and the number of core points that a
set of points of the block sees. -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

variable {C X : Type} {ℓ t g : ℕ}

/-- The points of a block: the set `P` and `2t` selectors, numbered from 0. -/
abbrev Block (ℓ t g : ℕ) := Names ℓ g ⊕ Fin (2*t)

/-- The groups of core points for one block, as in the table. -/
inductive Group (ℓ t g : ℕ)
  | shift
  | offset (j : Fin (2*t-1))
  | group (p : Names ℓ g)
  | data (r : Fin (2^ℓ))
  | outside

/-- The points of the block that see a core point of the given group. -/
def seenBy (c : ℕ → ℕ → Bool) : Group ℓ t g → Block ℓ t g → Prop
  | .shift, _ => True
  | .offset _, .inl _ => True
  | .offset j, .inr i => j.val + 1 ≤ i.val
  | .group p, .inl p' => p' ≠ p
  | .group _, .inr _ => True
  | .data r, .inl p => p ∈ address ℓ g r
  | .data r, .inr i => ∃ i' < t, i.val = 2*i' + (c i' r).toNat
  | .outside, _ => False

/-- The sizes of the groups. -/
def Sizes [Fintype C] (h : ℕ) (group : C → Group ℓ t g) : Prop :=
  #{c | group c = .shift} = h ∧ (∀ j, #{c | group c = .offset j} = 1) ∧
  (∀ p, #{c | group c = .group p} = weight t p) ∧ ∀ r, #{c | group c = .data r} = 1

/-- The block is the set of all points of one level of the frame. -/
def IsBlock [Fintype C] (F : Frame C X) (h : ℕ) (group : C → Group ℓ t g) (at_ : Block ℓ t g → X)
    (c : ℕ → ℕ → Bool) : Prop :=
  Sizes h group ∧ at_.Injective ∧
  (∀ p x, F.level x = F.level (at_ p) ↔ x ∈ Set.range at_) ∧
  ∀ k p, k ∈ F.sees (at_ p) ↔ seenBy c (group k) p

/-! ## Counting core points by their groups -/

/-- The groups as a sum of types. -/
def Group.equiv : Group ℓ t g ≃ Bool ⊕ Fin (2*t-1) ⊕ Names ℓ g ⊕ Fin (2^ℓ) where
  toFun
    | .shift => .inl true
    | .outside => .inl false
    | .offset j => .inr (.inl j)
    | .group p => .inr (.inr (.inl p))
    | .data r => .inr (.inr (.inr r))
  invFun
    | .inl true => .shift
    | .inl false => .outside
    | .inr (.inl j) => .offset j
    | .inr (.inr (.inl p)) => .group p
    | .inr (.inr (.inr r)) => .data r
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _) | _ | _ | _) <;> rfl

instance : Fintype (Group ℓ t g) := Fintype.ofEquiv _ Group.equiv.symm

theorem Group.sum (f : Group ℓ t g → ℕ) : ∑ γ, f γ =
    f .shift + f .outside + (∑ j, f (.offset j) + (∑ p, f (.group p) + ∑ r, f (.data r))) := by
  rw [← Group.equiv.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_bool]
  rfl

theorem count_groups [Fintype C] {h : ℕ} {group : C → Group ℓ t g} (sizes : Sizes h group)
    (Q : Group ℓ t g → Prop) (shift : Q .shift) (outside : ¬Q .outside) :
    #{c | Q (group c)} = h + #{j | Q (.offset j)} + ∑ p with Q (.group p), weight t p +
      #{r | Q (.data r)} := by
  have key (γ : Group ℓ t g) : #{c ∈ univ.filter (fun c => Q (group c)) | group c = γ} =
      if Q γ then #{c | group c = γ} else 0 := by
    split
    · rename_i hγ
      congr 1
      ext c
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hγ, h⟩⟩
    · rename_i hγ
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun c hc e => hγ ?_)
      exact e ▸ (mem_filter.mp hc).2
  rw [card_eq_sum_card_fiberwise (f := group) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _),
    sum_congr rfl fun γ _ => key γ, Group.sum]
  simp only [shift, outside, ite_true, ite_false, sizes.1, sizes.2.1, sizes.2.2.1, sizes.2.2.2]
  rw [card_filter, card_filter, sum_filter]
  omega

theorem fin_card (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : #{j : Fin n | P j.val} = #{j ∈ range n | P j} := by
  rw [card_filter, card_filter, Fin.sum_univ_eq_sum_range fun j => if P j then 1 else 0]

/-- The selectors that the data point `r` sees. -/
def selectors (t : ℕ) (c : ℕ → ℕ → Bool) (r : ℕ) : Finset ℕ :=
  (range t).image fun i => 2*i + (c i r).toNat

/-- The number of offset points that all selectors of `J` see. -/
def off (t : ℕ) (J : Finset ℕ) : ℕ := #{j ∈ range (2*t-1) | ∀ i ∈ J, j < i}

/-- The number of data points that all of `A` and `J` see. -/
def inside (t : ℕ) (c : ℕ → ℕ → Bool) (A : Finset (Names ℓ g)) (J : Finset ℕ) : ℕ :=
  #{r ∈ range (2^ℓ) | A ⊆ address ℓ g r ∧ J ⊆ selectors t c r}

/-- The number of core points that all of `A` and `J` see. -/
def seen (h t : ℕ) (c : ℕ → ℕ → Bool) (A : Finset (Names ℓ g)) (J : Finset ℕ) : ℕ :=
  h + off t J + ∑ p ∈ Aᶜ, weight t p + inside t c A J

theorem common_block [Fintype C] {h : ℕ} {group : C → Group ℓ t g} (sizes : Sizes h group)
    (c : ℕ → ℕ → Bool) {S : Finset (Block ℓ t g)} (hS : S.Nonempty) :
    #{k | ∀ y ∈ S, seenBy c (group k) y} =
      seen h t c S.toLeft (S.toRight.map Fin.valEmbedding) := by
  refine Eq.trans (by congr!) ((count_groups sizes (fun γ => ∀ y ∈ S, seenBy c γ y)
    (fun _ _ => trivial) (fun h => h _ hS.choose_spec)).trans ?_)
  unfold seen
  congr 1
  · congr 1
    · congr 1
      unfold off
      rw [← fin_card (2*t-1) fun j => ∀ i ∈ S.toRight.map Fin.valEmbedding, j < i]
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_map, mem_toRight, Fin.valEmbedding_apply,
        forall_exists_index, and_imp]
      constructor
      · rintro h _ i hi rfl
        exact h _ hi
      · rintro h (p | i) hi
        · trivial
        · exact h _ i hi rfl
    · refine sum_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_compl, mem_toLeft]
      constructor
      · intro h hp
        exact h _ hp rfl
      · rintro h (p' | i) hi
        · exact fun e => h (e ▸ hi)
        · trivial
  · unfold inside
    rw [← fin_card (2^ℓ) fun r => S.toLeft ⊆ address ℓ g r ∧
      S.toRight.map Fin.valEmbedding ⊆ selectors t c r]
    congr 1
    ext r
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun p hp => h _ (mem_toLeft.mp hp), fun i hi => ?_⟩
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hi
      obtain ⟨i', hi', e⟩ := h _ (mem_toRight.mp hk)
      exact mem_image.mpr ⟨i', mem_range.mpr hi', e.symm⟩
    · rintro ⟨h1, h2⟩ (p | i) hi
      · exact h1 (mem_toLeft.mpr hi)
      · obtain ⟨i', hi', e⟩ := mem_image.mp (h2 (mem_map_of_mem _ (mem_toRight.mpr hi)))
        exact ⟨i', mem_range.mp hi', e.symm⟩

/-! ## The sum over all sets of points -/

/-- The sum of `2^seen` over all sets of points of the block, the empty one included. -/
def blockAll (h ℓ t g : ℕ) (c : ℕ → ℕ → Bool) : ℕ :=
  ∑ A : Finset (Names ℓ g), ∑ J ∈ (range (2*t)).powerset, 2^seen h t c A J

/-- The term of the empty set. -/
def emptyTerm (h ℓ t g : ℕ) : ℕ := 2^(h + (2*t-1) + ∑ p : Names ℓ g, weight t p + 2^ℓ)

theorem seen_empty (h : ℕ) (c : ℕ → ℕ → Bool) :
    2^seen h t c (∅ : Finset (Names ℓ g)) ∅ = emptyTerm h ℓ t g := by
  simp [seen, emptyTerm, off, inside]

theorem same_eq [Fintype C] [Fintype X] {F : Frame C X} {h : ℕ} {group : C → Group ℓ t g}
    {at_ : Block ℓ t g → X} {c : ℕ → ℕ → Bool} (block : IsBlock F h group at_ c)
    (p : Block ℓ t g) : F.same (at_ p) = univ.map ⟨at_, block.2.1⟩ := by
  ext x
  rw [F.mem_same, block.2.2.1]
  simp

/-- The contribution of a block. -/
theorem block_part [Fintype C] [Fintype X] {F : Frame C X} {h : ℕ} {group : C → Group ℓ t g}
    {at_ : Block ℓ t g → X} {c : ℕ → ℕ → Bool} (block : IsBlock F h group at_ c) :
    F.part (univ.map ⟨at_, block.2.1⟩) + emptyTerm h ℓ t g = blockAll h ℓ t g c := by
  let G : Finset (Block ℓ t g) → ℕ := fun S =>
    2^seen h t c S.toLeft (S.toRight.map Fin.valEmbedding)
  have h1 : F.part (univ.map ⟨at_, block.2.1⟩) = ∑ S with S.Nonempty, G S := by
    rw [F.part_map, powerset_univ]
    refine sum_congr rfl fun S hS => ?_
    simp only [Function.Embedding.coeFn_mk, block.2.2.2]
    rw [common_block block.1 c (mem_filter.mp hS).2]
  have h2 : ∑ S with ¬S.Nonempty, G S = emptyTerm h ℓ t g := by
    rw [sum_eq_single (∅ : Finset (Block ℓ t g))]
    · exact seen_empty h c
    · intro S hS hne
      exact absurd (mem_filter.mp hS).2 (not_not.mpr (ne_empty_iff_nonempty.mp hne))
    · intro h
      exact absurd (mem_filter.mpr ⟨mem_univ _, by simp⟩) h
  rw [h1, ← h2, sum_filter_add_sum_filter_not]
  unfold blockAll
  rw [← sum_product']
  refine sum_bij (fun S _ => (S.toLeft, S.toRight.map Fin.valEmbedding)) ?_ ?_ ?_ ?_
  · intro S _
    refine mem_product.mpr ⟨mem_univ _, mem_powerset.mpr fun i hi => ?_⟩
    obtain ⟨i, -, rfl⟩ := mem_map.mp hi
    exact mem_range.mpr i.2
  · intro S _ S' _ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    rw [← S.toLeft_disjSum_toRight, ← S'.toLeft_disjSum_toRight]
    exact congrArg₂ _ h1 (map_injective _ h2)
  · rintro ⟨A, J⟩ hJ
    have hJ := mem_powerset.mp (mem_product.mp hJ).2
    refine ⟨A.disjSum (univ.filter fun i => i.val ∈ J), mem_univ _, ?_⟩
    simp only [toLeft_disjSum, toRight_disjSum, Prod.mk.injEq, true_and]
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hi
      exact ⟨⟨i, mem_range.mp (hJ hi)⟩, hi, rfl⟩
  · intro S _
    rfl

/-! ## The size of a block -/

theorem weight_sum (hℓ : 1 ≤ ℓ) : ∑ p : Names ℓ g, weight t p + 2*t = 5*t + t*2^ℓ + 4*t*g := by
  have geometric (n : ℕ) : (∑ i ∈ range n, (2:ℕ)^(i+1)) + 2 = 2^(n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_range_succ, pow_succ 2 (n+1)]; omega
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [weight, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    smul_eq_mul, ite_true]
  rw [Fin.sum_univ_eq_sum_range (fun i => t*2^(i+1)), ← mul_sum]
  have h := geometric (ℓ-1)
  rw [Nat.sub_add_cancel hℓ] at h
  rw [← h]
  simp
  ring

/-- The number of points of a block and the number of its active core points. -/
theorem block_numbers (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) : Fintype.card (Block ℓ t g) = ℓ+1+2*g+2*t ∧
    (2*t-1) + ∑ p : Names ℓ g, weight t p + 2^ℓ = (t+1)*2^ℓ + t*(4*g+5) - 1 := by
  constructor
  · simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod]
    omega
  · have h := weight_sum (t := t) (g := g) hℓ
    have e1 : (t+1)*2^ℓ = t*2^ℓ + 2^ℓ := by ring
    have e2 : t*(4*g+5) = 4*t*g + 5*t := by ring
    omega

end CliqueTopology
