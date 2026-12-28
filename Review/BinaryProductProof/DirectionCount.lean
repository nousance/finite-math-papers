module

public import Review.BinaryProductProof.PolytopeClass

@[expose] public section

/-! # The number of facet directions

Each direction gives one column of the sign table. With the constant column the
table has one column more and rank `d + 1`, so the hierarchy applies directly. -/

noncomputable section
namespace SignProjection.Polytope

open Set Module
open scoped Classical

variable {d k : ℕ} {K : Set (Space d)} {o y z : Space d}

/-- The linear hyperplanes parallel to a facet. -/
def directions (K : Set (Space d)) : Set (Submodule ℝ (Space d)) :=
  {W | ∃ F ∈ facets K, vectorSpan ℝ F = W}

def through (K : Set (Space d)) (x : Space d) : Set (Set (Space d)) := {F ∈ facets K | x ∈ F}

theorem Body.level_eq (h : Body K) (dp : 1 ≤ d) (hy : y ∈ normals K o) (hz : z ∈ normals K o) :
    level y = level z ↔ y = z ∨ Mate y z := by
  rw [← h.parallel_iff dp hy hz, Parallel, vectorSpan_face (h.tight_span hy),
    vectorSpan_face (h.tight_span hz)]
  constructor
  · intro e
    by_cases s : y = z
    · exact Or.inl s
    · exact Or.inr ⟨fun f => s (h.face_injective hy hz f), e⟩
  · rintro (rfl | e)
    · rfl
    · exact e.2

theorem Body.directions_eq (h : Body K) (dp : 1 ≤ d) (ho : o ∈ interior K) :
    directions K = range fun y : Direction K o => level y.val := by
  ext W; constructor
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h.exists_normal ho hF
    rw [vectorSpan_face (h.tight_span hy)]
    by_cases f : First K o y
    · exact ⟨⟨y, f⟩, rfl⟩
    · have : Paired K o y := by
        by_contra no
        exact f ⟨hy, fun z hz m => (no ⟨z, hz, m⟩).elim⟩
      obtain ⟨z, hz, m⟩ := this
      exact ⟨⟨z, (first_or hy hz m h dp).resolve_left f⟩,
        ((h.level_eq dp hy hz).2 (Or.inr m)).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, h.facet dp y.property.1, vectorSpan_face (h.tight_span y.property.1)⟩

theorem Body.directions_card (h : Body K) (dp : 1 ≤ d) (ho : o ∈ interior K)
    [Fintype (Direction K o)] : (directions K).ncard = Fintype.card (Direction K o) := by
  have inj : Function.Injective fun y : Direction K o => level y.val := by
    intro y z e
    rcases (h.level_eq dp y.property.1 z.property.1).1 e with e | m
    · exact Subtype.ext e
    · exact (not_both h dp y.property z.property m).elim
  rw [h.directions_eq dp ho, ← image_univ, inj.injOn.ncard_image, ncard_univ,
    Nat.card_eq_fintype_card]

/-- The table with the constant column. -/
theorem _root_.SignProjection.Slab.Table.reduced {I J : Type} [Fintype I] [Fintype J]
    {M : Matrix I J ℝ} {P : Finset J} (T : Slab.Table M P d) :
    Reduced (Slab.augment M).row ∧ Reduced (Slab.augment M).col := by
  have never : (1 : ℝ) ≠ -1 := by norm_num
  have : Nonempty I := by
    have h := T.rank.ge.trans (Slab.augment M).rank_le_card_height
    exact Fintype.card_pos_iff.mp ((Nat.succ_pos d).trans_le h)
  refine ⟨⟨fun i k same => T.rows (funext fun j => same (some j)), fun i k opp => never (opp none)⟩,
    ⟨?_, ?_⟩⟩
  · rintro (_ | j) (_ | k) same
    · rfl
    · obtain ⟨i⟩ := T.both k true
      exact (never ((same i.val).trans i.property)).elim
    · obtain ⟨i⟩ := T.both j true
      exact (never ((same i.val).symm.trans i.property)).elim
    · exact congrArg some (T.cols.1 j k same)
  · rintro (_ | j) (_ | k) opp
    · obtain ⟨i⟩ := this
      exact never (opp i)
    · obtain ⟨i⟩ := T.both k false
      exact never ((opp i.val).trans (congrArg Neg.neg i.property))
    · obtain ⟨i⟩ := T.both j false
      exact never (i.property.symm.trans (opp i.val))
    · exact T.cols.2 j k opp

/-- The doubled size test. Level zero needs none. -/
def Large (d k v w : ℕ) : Prop :=
  k ≤ d ∧ (k = 0 ∨ (2 ^ k * (d - k + 2) < 2 * v ∧ 2 ^ k * (d - k + 2) < 2 * w))

def size (d k : ℕ) := (2 ^ (d - k) + k) * 2 ^ k * (d - k + 1)

theorem size_eq (le : k ≤ d) : Slab.value (d + 1) k = size d k := by
  rw [Slab.value, size, show d + 1 - k - 1 = d - k by omega, show d + 1 - k = d - k + 1 by omega]
  ring

theorem Large.eligible {v w : ℕ} (t : Large d k v w) :
    Slab.Eligible (d + 1) k (2 * v) (2 * w) := by
  have e : (d + 1 - k + 1) * 2 ^ k = 2 ^ k * (d - k + 2) := by
    rw [show d + 1 - k + 1 = d - k + 2 by have := t.1; omega, mul_comm]
  exact ⟨by have := t.1; omega, t.2.imp_right fun h => by rwa [e]⟩

theorem TwoLevel.directions_le (h : TwoLevel K) (dp : 1 ≤ d)
    (test : Large d k (vertices K).ncard ((directions K).ncard + 1)) :
    (vertices K).ncard * ((directions K).ncard + 1) ≤ size d k := by
  obtain ⟨o, ho⟩ := h.1.interior_nonempty
  let _ := h.1.fintype_vertex
  let _ := h.1.fintype_direction (o := o)
  have T := h.table dp ho
  have e := size_eq test.1
  have t := test.eligible
  rw [h.1.directions_card dp ho, vertex_card] at test t ⊢
  rw [← Fintype.card_option] at t ⊢
  rw [← e]
  refine Slab.bound (M := Slab.augment (Polytope.table K o)) ?_ T.reduced.1 T.reduced.2 T.rank.le t
  rintro i (_ | j)
  · exact Or.inl rfl
  · exact T.signs i j

end SignProjection.Polytope
