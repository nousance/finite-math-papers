module

public import Review.CliqueTopologyProof.WalkSound

@[expose] public section

/-! # A point of largest degree meets many independent sets

Let `x` have the largest degree in a graph on at most 15 points, and at least one neighbour. Then at most 4/5
of the independent sets without `x` have no neighbour of `x`. So with `x` the number of independent sets grows
at most by the factor 9/5. For large graphs this is false. -/

noncomputable section
namespace CliqueTopology.Walk

open Finset
open scoped Classical

variable {V : Type*} {H : SimpleGraph V} {A N U W : Finset V} {x v : V}

/-- The number of independent sets inside of a set of points. -/
def cnt (H : SimpleGraph V) (U : Finset V) : ℕ := #(U.powerset.filter (Ind H))

/-- The points of a set that are not neighbours of `x`. -/
def off (H : SimpleGraph V) (U : Finset V) (x : V) : Finset V := U.filter fun y => ¬H.Adj x y

lemma off_sub : off H U x ⊆ U := filter_subset _ _

lemma mem_cnt {S : Finset V} : S ∈ U.powerset.filter (Ind H) ↔ S ⊆ U ∧ Ind H S := by rw [mem_filter, mem_powerset]

lemma ind_add {S : Finset V} : Ind H (insert x S) ↔ Ind H S ∧ ∀ y ∈ S, ¬H.Adj x y := by
  constructor
  · exact fun h => ⟨h.mono (subset_insert _ _), fun y hy => h x (mem_insert_self _ _) y (mem_insert_of_mem hy)⟩
  · rintro ⟨h, h'⟩ p hp q hq hl
    rcases mem_insert.mp hp with e | h1 <;> rcases mem_insert.mp hq with e' | h2
    · subst e; subst e'; exact H.irrefl hl
    · subst e; exact h' q h2 hl
    · subst e'; exact h' p h1 hl.symm
    · exact h p h1 q h2 hl

lemma cnt_mono (h : U ⊆ W) : cnt H U ≤ cnt H W :=
  card_le_card fun _ hS => mem_cnt.mpr ⟨(mem_cnt.mp hS).1.trans h, (mem_cnt.mp hS).2⟩

lemma cnt_pos : 1 ≤ cnt H U := card_pos.mpr ⟨∅, mem_cnt.mpr ⟨empty_subset _, ind_empty⟩⟩

lemma cnt_empty : cnt H ∅ = 1 := by
  rw [cnt, powerset_empty, filter_singleton, ite_eq_left ind_empty, card_singleton]

lemma cnt_ind (h : Ind H U) : cnt H U = 2^#U := by
  rw [cnt, filter_true_of_mem fun S hS => h.mono (mem_powerset.mp hS), card_powerset]

lemma cnt_le : cnt H U ≤ 2^#U := (card_filter_le _ _).trans (card_powerset _).le

/-- The sets with and without a point. -/
lemma cnt_insert (hx : x ∉ U) : cnt H (insert x U) = cnt H U + cnt H (off H U x) := by
  have e : ((U.powerset.filter (Ind H)).disjUnion (((off H U x).powerset.filter (Ind H)).image (insert x))
      (disjoint_left.mpr fun S h1 h2 => by
        obtain ⟨T, _, rfl⟩ := mem_image.mp h2
        exact hx ((mem_cnt.mp h1).1 (mem_insert_self _ _)))) = (insert x U).powerset.filter (Ind H) := by
    ext S
    rw [mem_disjUnion, mem_cnt, mem_cnt, mem_image]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨T, hT, rfl⟩)
      · exact ⟨h1.trans (subset_insert _ _), h2⟩
      · obtain ⟨h1, h2⟩ := mem_cnt.mp hT
        exact ⟨insert_subset_insert _ (h1.trans off_sub), ind_add.mpr ⟨h2, fun y hy => (mem_filter.mp (h1 hy)).2⟩⟩
    · rintro ⟨h1, h2⟩
      by_cases h : x ∈ S
      · refine .inr ⟨S.erase x, mem_cnt.mpr ⟨fun y hy => ?_, h2.mono (erase_subset _ _)⟩, insert_erase h⟩
        obtain ⟨h3, h4⟩ := mem_erase.mp hy
        exact mem_filter.mpr ⟨(mem_insert.mp (h1 h4)).resolve_left h3, h2 x h y h4⟩
      · exact .inl ⟨fun y hy => (mem_insert.mp (h1 hy)).resolve_left fun e => h (e ▸ hy), h2⟩
  rw [cnt, ← e, card_disjUnion, card_image_of_injOn, cnt, cnt]
  intro S hS T hT e
  have h : ∀ S ∈ (off H U x).powerset.filter (Ind H), x ∉ S := fun S hS h => hx (off_sub ((mem_cnt.mp hS).1 h))
  have e' : insert x S = insert x T := e
  rw [← erase_insert (h S hS), e', erase_insert (h T hT)]

/-- Without a set of points at least a share of `2^-#T` is left. -/
lemma cnt_sdiff (T : Finset V) : cnt H U ≤ 2^#T * cnt H (U \ T) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert y T hy ih =>
    rw [card_insert_of_notMem hy, pow_succ, mul_assoc]
    refine ih.trans (Nat.mul_le_mul_left _ ?_)
    by_cases h : y ∈ U \ T
    · have h1 : U \ insert y T = (U \ T).erase y := by
        ext z
        simp only [mem_sdiff, mem_insert, mem_erase, not_or]
        tauto
      have h2 := cnt_insert (H := H) (notMem_erase y (U \ T))
      rw [insert_erase h] at h2
      have h3 := cnt_mono (H := H) (off_sub (H := H) (U := (U \ T).erase y) (x := y))
      rw [h1]; omega
    · have h1 : U \ insert y T = U \ T := by
        ext z
        simp only [mem_sdiff, mem_insert, not_or] at h ⊢
        exact ⟨fun h' => ⟨h'.1, h'.2.2⟩, fun h' => ⟨h'.1, fun e => h (e ▸ h'), h'.2⟩⟩
      rw [h1]; omega

/-- Two sets of points without a common point have only the empty set in common. -/
lemma cnt_two (h : Disjoint N A) (h1 : N ⊆ U) (h2 : A ⊆ U) : cnt H A + cnt H N ≤ cnt H U + 1 := by
  have e : A.powerset.filter (Ind H) ∩ N.powerset.filter (Ind H) ⊆ {∅} := by
    intro S hS
    obtain ⟨h3, h4⟩ := mem_inter.mp hS
    rw [mem_singleton]
    exact disjoint_self_iff_empty S |>.mp (disjoint_of_subset_left (mem_cnt.mp h4).1 (disjoint_of_subset_right (mem_cnt.mp h3).1 h))
  have h3 := card_union_add_card_inter (A.powerset.filter (Ind H)) (N.powerset.filter (Ind H))
  have h4 := card_le_card e
  have h5 : #(A.powerset.filter (Ind H) ∪ N.powerset.filter (Ind H)) ≤ cnt H U :=
    card_le_card (union_subset (fun S hS => mem_cnt.mpr ⟨(mem_cnt.mp hS).1.trans h2, (mem_cnt.mp hS).2⟩)
      fun S hS => mem_cnt.mpr ⟨(mem_cnt.mp hS).1.trans h1, (mem_cnt.mp hS).2⟩)
  rw [card_singleton] at h4
  rw [cnt, cnt]
  omega

/-- The independent sets by their part in `N`: none, one point, or more. -/
lemma cnt_split (h : Disjoint N A) :
    cnt H A + ∑ v ∈ N, cnt H (off H A v) + cnt H N ≤ cnt H (N ∪ A) + #N + 1 := by
  induction N using Finset.induction_on with
  | empty => simp [cnt_empty]
  | insert v N hv ih =>
    obtain ⟨h1, h2⟩ := disjoint_insert_left.mp h
    have h3 : v ∉ N ∪ A := fun h => (mem_union.mp h).elim hv h1
    have h4 := cnt_two (H := H) (N := off H N v) (A := off H A v) (U := off H (N ∪ A) v)
      (disjoint_of_subset_left off_sub (disjoint_of_subset_right off_sub h2))
      (filter_subset_filter _ subset_union_left) (filter_subset_filter _ subset_union_right)
    have h5 := ih h2
    rw [insert_union, cnt_insert h3, cnt_insert hv, sum_insert hv, card_insert_of_notMem hv]
    omega

/-- The empty set and the points. -/
lemma cnt_points : 1 + #N ≤ cnt H N := by
  have h1 : insert ∅ (N.image fun w => ({w} : Finset V)) ⊆ N.powerset.filter (Ind H) := by
    intro S hS
    rcases mem_insert.mp hS with rfl | hS
    · exact mem_cnt.mpr ⟨empty_subset _, ind_empty⟩
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hS
      refine mem_cnt.mpr ⟨singleton_subset_iff.mpr hw, fun p hp q hq => ?_⟩
      rw [mem_singleton.mp hp, mem_singleton.mp hq]; exact H.irrefl
  have h2 := card_le_card h1
  rw [card_insert_of_notMem (by simp), card_image_of_injective _ singleton_injective] at h2
  rw [cnt]; omega

/-- The empty set, the points and the pairs without an edge. -/
lemma cnt_pairs : 2 + 2*#N + #N*(#N-1) ≤ 2*cnt H N + ∑ v ∈ N, #(N.filter (H.Adj v)) := by
  induction N using Finset.induction_on with
  | empty => simp [cnt_empty]
  | insert v N hv ih =>
    have h1 := cnt_points (H := H) (N := off H N v)
    have h2 : #(N.filter (H.Adj v)) + #(off H N v) = #N := card_filter_add_card_filter_not _
    have h3 : ∑ w ∈ insert v N, #((insert v N).filter (H.Adj w)) =
        2*#(N.filter (H.Adj v)) + ∑ w ∈ N, #(N.filter (H.Adj w)) := by
      have h4 : ∀ w ∈ N, #((insert v N).filter (H.Adj w)) = (if H.Adj v w then 1 else 0) + #(N.filter (H.Adj w)) := by
        intro w _
        rw [filter_insert]
        by_cases h : H.Adj v w
        · rw [ite_eq_left h.symm, ite_eq_left h, card_insert_of_notMem fun h' => hv (mem_filter.mp h').1, add_comm]
        · rw [ite_eq_right fun h' => h h'.symm, ite_eq_right h, zero_add]
      rw [sum_insert hv, sum_congr rfl h4, sum_add_distrib, filter_insert, ite_eq_right H.irrefl, ← card_filter]
      ring
    rw [cnt_insert hv, h3, card_insert_of_notMem hv, Nat.add_sub_cancel]
    have h6 : (#N+1)*#N = #N*(#N-1) + 2*#N := by
      rcases Nat.eq_zero_or_pos #N with h | h
      · rw [h]
      · obtain ⟨k, hk⟩ : ∃ k, #N = k+1 := ⟨#N-1, by omega⟩
        rw [hk, Nat.add_sub_cancel]; ring
    omega

/-- The arithmetic of `share`: `m` points outside of the neighbourhood, `d` neighbours with `e/2` edges. -/
lemma share_arith {a u c S e d m : ℕ} (hd : 1 ≤ d) (hm : m+d ≤ 14) (h1 : a+S+c ≤ u+d+1)
    (h2 : (d+e)*a ≤ 2^(d-1)*S) (h3 : d ≤ S) (h4 : a ≤ 2^m) (h5 : 2+2*d+d*(d-1) ≤ 2*c+e) (h6 : e = 0 → c = 2^d)
    (h7 : 1+d ≤ c) : 5*a ≤ 4*u := by
  have h4 : a ≤ 2^(14-d) := h4.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have big : ∀ k, k ≤ e → (d+k)*a ≤ 2^(d-1)*S := fun k hk =>
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left hk _)).trans h2
  have h0 := big 0 (Nat.zero_le _)
  have : d ≤ 14 := by omega
  interval_cases d <;> norm_num at h0 h2 h3 h4 h5 h6
  all_goals try omega
  · rcases Nat.lt_or_ge e 2 with he | he
    · interval_cases e
      · have := h6 rfl; omega
      · omega
    · have := big 2 he; norm_num at this; omega
  · rcases Nat.lt_or_ge e 9 with he | he
    · interval_cases e <;> omega
    · have := big 9 he; norm_num at this; omega
  · rcases Nat.lt_or_ge e 41 with he | he
    · omega
    · have := big 41 he; norm_num at this; omega

/-- Let `U` have at most 14 points. Let `x` have at least one neighbour in `U`, and none of them more neighbours than
`x` has. Then at most 4/5 of the independent sets in `U` have no neighbour of `x`. -/
theorem share (hU : #U ≤ 14) (pos : 1 ≤ #(U.filter (H.Adj x)))
    (deg : ∀ v ∈ U, H.Adj x v → #(U.filter (H.Adj v)) + 1 ≤ #(U.filter (H.Adj x))) :
    5*cnt H (off H U x) ≤ 4*cnt H U := by
  obtain ⟨N, hN⟩ : ∃ N, N = U.filter (H.Adj x) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = off H U x := ⟨_, rfl⟩
  have dis : Disjoint N A := by rw [hN, hA]; exact disjoint_filter_filter_not _ _ _
  have all : N ∪ A = U := by rw [hN, hA]; exact filter_union_filter_not_eq _ _
  have cards : #A + #N ≤ 14 := by rw [add_comm, ← card_union_of_disjoint dis, all]; exact hU
  rw [← hN] at pos deg
  rw [← hA]
  have h1 := cnt_split (H := H) dis
  rw [all] at h1
  have one : ∀ v ∈ N, (1 + #(N.filter (H.Adj v))) * cnt H A ≤ 2^(#N-1) * cnt H (off H A v) := by
    intro v hv
    have h2 := deg v (all ▸ mem_union_left _ hv) (mem_filter.mp (hN ▸ hv)).2
    rw [← all, filter_union, card_union_of_disjoint (disjoint_filter_filter dis)] at h2
    have h3 := cnt_sdiff (H := H) (U := A) (A.filter (H.Adj v))
    have h4 : A \ A.filter (H.Adj v) = off H A v := by
      ext z; simp only [off, mem_sdiff, mem_filter]; tauto
    rw [h4] at h3
    have h5 : 1 + #(N.filter (H.Adj v)) ≤ 2^#(N.filter (H.Adj v)) := by
      rw [add_comm]; exact Nat.lt_two_pow_self
    refine (Nat.mul_le_mul h5 h3).trans ?_
    rw [← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : (#N + ∑ v ∈ N, #(N.filter (H.Adj v))) * cnt H A ≤ 2^(#N-1) * ∑ v ∈ N, cnt H (off H A v) := by
    have h3 := sum_le_sum one
    rwa [← sum_mul, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h3
  have h3 : #N ≤ ∑ v ∈ N, cnt H (off H A v) := by
    rw [card_eq_sum_ones]; exact sum_le_sum fun _ _ => cnt_pos
  refine share_arith pos cards h1 h2 h3 cnt_le cnt_pairs (fun h => cnt_ind ?_) cnt_points
  intro p hp q hq hl
  have h4 := card_eq_zero.mp (sum_eq_zero_iff.mp h p hp)
  exact notMem_empty q (h4 ▸ mem_filter.mpr ⟨hq, hl⟩)

end CliqueTopology.Walk
