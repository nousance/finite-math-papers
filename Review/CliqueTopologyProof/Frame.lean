module

public import Review.CliqueTopologyProof.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Orders with a core

A frame has a core and further points with levels. Its relation is an order, and the antichains are
counted level by level. -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

variable {C X : Type}

/-- A frame with core `C` and further points `X`. Nearer points on a side see more. -/
structure Frame (C X : Type) where
  level : X → ℝ
  sees : X → Finset C
  level_ne : ∀ x, level x ≠ 0
  nested : ∀ x y, (0 < level x ↔ 0 < level y) → |level x| < |level y| → sees y ⊆ sees x

namespace Frame

/-- The further points of the same level as `x`. -/
def same [Fintype X] (F : Frame C X) (x : X) : Finset X :=
  univ.filter fun y => F.level y = F.level x

/-- The core points that every point of `S` sees. -/
def common [Fintype C] (F : Frame C X) (S : Finset X) : Finset C :=
  univ.filter fun c => ∀ x ∈ S, c ∈ F.sees x

/-- The sum of `2^|common S|` over the nonempty subsets `S` of `R`. -/
def part [Fintype C] (F : Frame C X) (R : Finset X) : ℕ :=
  ∑ S ∈ R.powerset with S.Nonempty, 2^#(F.common S)

/-- The sum of these numbers over the sets `R` of all further points of one level. -/
def meeting [Fintype C] [Fintype X] (F : Frame C X) : ℕ :=
  ∑ R ∈ univ.image F.same, F.part R

/-- The number of antichains of a frame. -/
def count [Fintype C] [Fintype X] (F : Frame C X) : ℕ := 2^Fintype.card C + F.meeting

/-! ## The order -/

/-- The strict relation of a frame. -/
def lt (F : Frame C X) : C ⊕ X → C ⊕ X → Prop
  | .inl _, .inl _ => False
  | .inl c, .inr x => 0 < F.level x ∧ c ∉ F.sees x
  | .inr x, .inl c => F.level x < 0 ∧ c ∉ F.sees x
  | .inr x, .inr y => F.level x < F.level y

theorem lt_irrefl (F : Frame C X) : ∀ a, ¬F.lt a a
  | .inl _ => id
  | .inr _ => _root_.lt_irrefl _

theorem lt_trans (F : Frame C X) : ∀ a b c, F.lt a b → F.lt b c → F.lt a c
  | .inl _, .inl _, _ => fun h => h.elim
  | .inl _, .inr _, .inl _ => fun h h' => absurd h.1 (not_lt.mpr h'.1.le)
  | .inl c, .inr x, .inr y => fun h h' => by
    have hy : 0 < F.level y := h.1.trans h'
    refine ⟨hy, fun hc => h.2 (F.nested x y ⟨fun _ => hy, fun _ => h.1⟩ ?_ hc)⟩
    rw [abs_of_pos h.1, abs_of_pos hy]
    exact h'
  | .inr _, .inl _, .inl _ => fun _ h' => h'.elim
  | .inr _, .inl _, .inr _ => fun h h' => h.1.trans h'.1
  | .inr x, .inr y, .inl c => fun h h' => by
    have hx : F.level x < 0 := _root_.lt_trans h h'.1
    refine ⟨hx, fun hc => h'.2 (F.nested y x ⟨fun h => absurd h (not_lt.mpr h'.1.le),
      fun h => absurd h (not_lt.mpr hx.le)⟩ ?_ hc)⟩
    rw [abs_of_neg h'.1, abs_of_neg hx]
    exact neg_lt_neg h
  | .inr _, .inr _, .inr _ => fun h h' => _root_.lt_trans h h'

/-- The order of a frame. -/
@[instance_reducible] def order (F : Frame C X) : PartialOrder (C ⊕ X) where
  le a b := a = b ∨ F.lt a b
  lt := F.lt
  le_refl _ := .inl rfl
  le_trans a b c := by
    rintro (rfl | h) (rfl | h')
    · exact .inl rfl
    · exact .inr h'
    · exact .inr h
    · exact .inr (F.lt_trans _ _ _ h h')
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨.inr h, ?_⟩
      rintro (rfl | h')
      · exact F.lt_irrefl _ h
      · exact F.lt_irrefl _ (F.lt_trans _ _ _ h h')
    · rintro ⟨rfl | h, h'⟩
      · exact absurd (.inl rfl) h'
      · exact h
  le_antisymm a b := by
    rintro (h | h) (h' | h')
    · exact h
    · exact h
    · exact h'.symm
    · exact absurd (F.lt_trans _ _ _ h h') (F.lt_irrefl _)

/-- The antichains of a frame. -/
theorem antichain_iff (F : Frame C X) (A : Set (C ⊕ X)) : IsAntichain F.order.le A ↔
    (∀ x y, .inr x ∈ A → .inr y ∈ A → F.level x = F.level y) ∧
    ∀ c x, .inl c ∈ A → .inr x ∈ A → c ∈ F.sees x := by
  constructor
  · intro h
    constructor
    · intro x y hx hy
      by_contra hne
      have hxy : x ≠ y := fun e => hne (e ▸ rfl)
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact h hx hy (fun e => hxy (Sum.inr.inj e)) (.inr hl)
      · exact h hy hx (fun e => hxy (Sum.inr.inj e).symm) (.inr hl)
    · intro c x hc hx
      by_contra hne
      rcases lt_or_gt_of_ne (F.level_ne x) with hl | hl
      · exact h hx hc Sum.inr_ne_inl (.inr ⟨hl, hne⟩)
      · exact h hc hx Sum.inl_ne_inr (.inr ⟨hl, hne⟩)
  · rintro ⟨h, h'⟩ a ha b hb hab (e | hlt)
    · exact hab e
    · rcases a with c | x <;> rcases b with d | y
      · exact hlt
      · exact hlt.2 (h' c y ha hb)
      · exact hlt.2 (h' d x hb ha)
      · exact (h x y ha hb).not_lt hlt

/-! ## The number of antichains -/

/-- All points of `S` have the same level. -/
def Flat (F : Frame C X) (S : Finset X) : Prop := ∀ x ∈ S, ∀ y ∈ S, F.level x = F.level y

theorem mem_common [Fintype C] (F : Frame C X) {S : Finset X} {c : C} :
    c ∈ F.common S ↔ ∀ x ∈ S, c ∈ F.sees x := by
  simp [common]

/-- The antichains whose further points form a set with the property `q`. -/
theorem count_where [Fintype C] [Fintype X] (F : Frame C X) (q : Finset X → Prop) :
    {A : Set (C ⊕ X) | IsAntichain F.order.le A ∧ q (univ.filter fun x => Sum.inr x ∈ A)}.ncard =
      ∑ S with F.Flat S ∧ q S, 2^#(F.common S) := by
  have h : ∑ S with F.Flat S ∧ q S, 2^#(F.common S) =
      #((univ.filter fun S => F.Flat S ∧ q S).sigma fun S => (F.common S).powerset) := by
    rw [card_sigma]
    exact sum_congr rfl fun S _ => (card_powerset _).symm
  rw [h, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun a _ => {z | z.elim (· ∈ a.2) (· ∈ a.1)}) ?_ ?_ ?_
  · rintro ⟨S, T⟩ ha
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and,
      mem_powerset] at ha
    obtain ⟨⟨hS, hq⟩, hT⟩ := ha
    refine ⟨(F.antichain_iff _).mpr ⟨fun x y hx hy => hS x hx y hy, fun c x hc hx => ?_⟩, ?_⟩
    · exact F.mem_common.mp (hT hc) x hx
    · convert hq using 1
      ext x
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  · rintro ⟨S, T⟩ ⟨S', T'⟩ _ _ he
    have h1 : S = S' := by
      ext x
      exact Set.ext_iff.mp he (.inr x)
    have h2 : T = T' := by
      ext x
      exact Set.ext_iff.mp he (.inl x)
    rw [h1, h2]
  · rintro A ⟨hA, hq⟩
    obtain ⟨h1, h2⟩ := (F.antichain_iff A).mp hA
    refine ⟨⟨univ.filter fun x => .inr x ∈ A, univ.filter fun c => .inl c ∈ A⟩, ?_, ?_⟩
    · simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and,
        mem_powerset]
      refine ⟨⟨fun x hx y hy => ?_, hq⟩, fun c hc => ?_⟩
      · exact h1 x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
      · exact F.mem_common.mpr fun x hx =>
          h2 c x (mem_filter.mp hc).2 (mem_filter.mp hx).2
    · ext (c | x) <;> simp

/-- The sum over the levels can be taken along any list of disjoint sets that contains every
nonempty set of points of one level. -/
theorem parts_sum [Fintype C] [Fintype X] (F : Frame C X) {ι : Type*} (I : Finset ι)
    (R : ι → Finset X) (disjoint : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ R i, x ∈ R j → i = j)
    (all : ∀ S : Finset X, S.Nonempty → (F.Flat S ↔ ∃ i ∈ I, S ⊆ R i)) :
    ∑ i ∈ I, F.part (R i) = ∑ S with F.Flat S ∧ S.Nonempty, 2^#(F.common S) := by
  unfold part
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [mem_biUnion, mem_filter, mem_powerset, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, hS, hne⟩
      exact ⟨(all S hne).mpr ⟨i, hi, hS⟩, hne⟩
    · rintro ⟨hS, hne⟩
      obtain ⟨i, hi, h⟩ := (all S hne).mp hS
      exact ⟨i, hi, h, hne⟩
  · intro i hi j hj hij
    refine disjoint_left.mpr fun S hS hS' => hij ?_
    obtain ⟨hS, x, hx⟩ := mem_filter.mp hS
    exact disjoint i hi j hj x (mem_powerset.mp hS hx) (mem_powerset.mp (mem_filter.mp hS').1 hx)

theorem mem_same [Fintype X] (F : Frame C X) {x y : X} : y ∈ F.same x ↔ F.level y = F.level x := by
  simp [same]

theorem meeting_eq [Fintype C] [Fintype X] (F : Frame C X) :
    F.meeting = ∑ S with F.Flat S ∧ S.Nonempty, 2^#(F.common S) := by
  refine F.parts_sum (univ.image F.same) id ?_ ?_
  · intro R hR R' hR' x hx hx'
    obtain ⟨y, -, rfl⟩ := mem_image.mp hR
    obtain ⟨z, -, rfl⟩ := mem_image.mp hR'
    ext w
    rw [mem_same, mem_same, ← F.mem_same.mp hx, F.mem_same.mp hx']
  · rintro S ⟨x, hx⟩
    constructor
    · intro h
      exact ⟨F.same x, mem_image_of_mem _ (mem_univ x), fun y hy => F.mem_same.mpr (h y hy x hx)⟩
    · rintro ⟨R, hR, hS⟩ y hy z hz
      obtain ⟨w, -, rfl⟩ := mem_image.mp hR
      exact (F.mem_same.mp (hS hy)).trans (F.mem_same.mp (hS hz)).symm

/-- The number of antichains of a frame. -/
theorem count_eq [Fintype C] [Fintype X] (F : Frame C X) :
    {A : Set (C ⊕ X) | IsAntichain F.order.le A}.ncard = F.count := by
  have h := F.count_where fun _ => True
  simp only [and_true] at h
  rw [h, count, meeting_eq, ← sum_filter_add_sum_filter_not _ (fun S : Finset X => S.Nonempty),
    add_comm]
  congr 1
  · rw [sum_eq_single (∅ : Finset X)]
    · simp [common]
    · intro S hS hne
      exact absurd (mem_filter.mp hS).2 (not_not.mpr (ne_empty_iff_nonempty.mp hne))
    · intro h
      exact absurd (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [Flat]⟩, by simp⟩) h
  · exact sum_congr (by rw [filter_filter]) fun _ _ => rfl

theorem count_anti [Fintype C] [Fintype X] (F : Frame C X) : @anti (C ⊕ X) F.order = F.count :=
  F.count_eq

/-- The antichains that meet one level. -/
theorem part_eq [Fintype C] [Fintype X] (F : Frame C X) (x : X) :
    {A : Set (C ⊕ X) | IsAntichain F.order.le A ∧ ∃ y ∈ F.same x, .inr y ∈ A}.ncard =
      F.part (F.same x) := by
  have h := F.count_where fun S => ∃ y ∈ F.same x, y ∈ S
  simp only [mem_filter, mem_univ, true_and] at h
  rw [h, part]
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [mem_filter, mem_univ, true_and, mem_powerset]
  constructor
  · rintro ⟨hS, y, hy, hyS⟩
    exact ⟨fun z hz => F.mem_same.mpr ((hS z hz y hyS).trans (F.mem_same.mp hy)), y, hyS⟩
  · rintro ⟨hS, y, hy⟩
    exact ⟨fun z hz w hw => (F.mem_same.mp (hS hz)).trans (F.mem_same.mp (hS hw)).symm, y, hS hy, hy⟩

/-- The part of a set of further points that are named by another type. -/
theorem part_map [Fintype C] {Y : Type} (F : Frame C X) (f : Y ↪ X) (R : Finset Y) :
    F.part (R.map f) =
      ∑ S ∈ R.powerset with S.Nonempty, 2^#(univ.filter fun c => ∀ y ∈ S, c ∈ F.sees (f y)) := by
  unfold part
  symm
  refine sum_bij (fun S _ => S.map f) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS, hne⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hS)), hne.map⟩
  · intro S _ S' _ h
    exact map_injective f h
  · intro S hS
    obtain ⟨hS, hne⟩ := mem_filter.mp hS
    obtain ⟨S', hS', rfl⟩ := subset_map_iff.mp (mem_powerset.mp hS)
    exact ⟨S', mem_filter.mpr ⟨mem_powerset.mpr hS', map_nonempty.mp hne⟩, rfl⟩
  · intro S _
    congr 2
    ext c
    simp [common]

theorem part_single [Fintype C] (F : Frame C X) (x : X) : F.part {x} = 2^#(F.sees x) := by
  have h : ({x} : Finset X).powerset.filter (·.Nonempty) = {{x}} := by
    ext S
    simp only [mem_filter, mem_powerset, subset_singleton_iff, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · simp at h
      · rfl
    · rintro rfl
      simp
  rw [part, h, sum_singleton]
  congr 2
  ext c
  simp [common]

end Frame

/-- The lemma on frames, in all its parts. -/
theorem frame_count [Fintype C] [Fintype X] (F : Frame C X) :
    ∃ P : PartialOrder (C ⊕ X),
      (∀ c c', ¬P.lt (.inl c) (.inl c')) ∧
      (∀ x y, P.lt (.inr x) (.inr y) ↔ F.level x < F.level y) ∧
      (∀ c x, P.lt (.inl c) (.inr x) ↔ 0 < F.level x ∧ c ∉ F.sees x) ∧
      (∀ c x, P.lt (.inr x) (.inl c) ↔ F.level x < 0 ∧ c ∉ F.sees x) ∧
      (∀ A : Set (C ⊕ X), IsAntichain P.le A ↔
        (∀ x y, .inr x ∈ A → .inr y ∈ A → F.level x = F.level y) ∧
        ∀ c x, .inl c ∈ A → .inr x ∈ A → c ∈ F.sees x) ∧
      {A : Set (C ⊕ X) | IsAntichain P.le A}.ncard = F.count ∧
      ∀ x, {A : Set (C ⊕ X) | IsAntichain P.le A ∧ ∃ y ∈ F.same x, .inr y ∈ A}.ncard =
        F.part (F.same x) :=
  ⟨F.order, fun _ _ => id, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    F.antichain_iff, F.count_eq, F.part_eq⟩

end CliqueTopology
