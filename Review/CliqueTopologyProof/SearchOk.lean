module

public import Review.CliqueTopologyProof.SearchWalk

@[expose] public section

/-! # The invariants of a state of the search -/

noncomputable section
namespace CliqueTopology.Search

open Finset
open CliqueMore (force_eq)
open scoped Classical

variable {α κ : Type*} {σ : Sys α κ} {K U b : ℕ} {l : List α} {x : α} {Q S : Finset α}

/-- The mask of a set of placed points: the sets that do not meet it. -/
def dmask (b : ℕ) (l : List α) (Q : Finset α) : ℕ := mask b l (fun S => Disjoint Q S)

/-- The set contains every placed point that a relation requires. -/
def Closed (r : α → α → Prop) (l : List α) (S : Finset α) : Prop := ∀ q ∈ S, ∀ p ∈ l, r p q → p ∈ S

/-- The list has the codes and the masks of all closed sets. -/
def Family (b : ℕ) (r : α → α → Prop) (l : List α) (L : List (ℕ × ℕ)) : Prop :=
  ∀ S ⊆ l.toFinset, Closed r l S → (code l S, dmask b l S) ∈ L

/-- The invariants. -/
structure Ok (σ : Sys α κ) (K U b : ℕ) (l : List α) (c v u a E dl sl ups : ℕ) (dn up : List (ℕ × ℕ))
    (T : List (ℕ × ℕ × ℕ)) : Prop where
  nodup : l.Nodup
  mem : ∀ p ∈ l, p ∈ σ.W
  core : #(σ.reach l.toFinset) ≤ c
  room : c ≤ U
  hv : v = vnum σ U b l
  hu : u = unum σ b l
  ha : #(l.toFinset.powerset.filter σ.AC) ≤ a
  hE : E * 2^K = 2^U * σ.rest K l
  pos : 1 ≤ dl
  last : ∀ x ∈ σ.W, x ∉ l → dl ≤ #(σ.near x) ∧ (#(σ.near x) = dl → sl ≤ σ.side x)
  order : ∀ x ∈ σ.W, x ∉ l → ∀ y ∈ l, (σ.up x → ¬σ.lt x y) ∧ (¬σ.up x → ¬σ.lt y x)
  hups : ups = code l (l.toFinset.filter σ.up)
  hdn : Family b σ.lt l dn
  hup : Family b (fun p q => σ.lt q p) l up
  kinds : Kinds σ b l T (σ.reach l.toFinset)

/-! ## The families of closed sets -/

lemma some_mem {X sh : ℕ} {p : ℕ → Bool} : ∀ {L : List (ℕ × ℕ)} {q : ℕ × ℕ}, q ∈ L →
    (q.1, wide sh q.2) ∈ growSome X sh p L ∧ (p q.1 = true → (q.1 + X, q.2) ∈ growSome X sh p L)
  | q' :: L, q, h => by
    have e : growSome X sh p (q' :: L) = (q'.1, wide sh q'.2) ::
        pick (p q'.1) ((q'.1 + X, q'.2) :: growSome X sh p L) (growSome X sh p L) := rfl
    have tail : ∀ {y : ℕ × ℕ}, y ∈ growSome X sh p L → y ∈ growSome X sh p (q' :: L) := by
      intro y hy
      rw [e, pick_eq]
      split_ifs
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)
      · exact List.mem_cons_of_mem _ hy
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨by rw [e]; exact List.mem_cons_self, fun hp => ?_⟩
      rw [e, pick_eq, ite_eq_left hp]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · obtain ⟨h1, h2⟩ := some_mem h
      exact ⟨tail h1, fun hp => tail (h2 hp)⟩

lemma all_mem {X sh : ℕ} {p : ℕ → Bool} : ∀ {L : List (ℕ × ℕ)} {q : ℕ × ℕ}, q ∈ L →
    (q.1 + X, q.2) ∈ growAll X sh p L ∧ (p q.1 = true → (q.1, wide sh q.2) ∈ growAll X sh p L)
  | q' :: L, q, h => by
    have e : growAll X sh p (q' :: L) = (q'.1 + X, q'.2) ::
        pick (p q'.1) ((q'.1, wide sh q'.2) :: growAll X sh p L) (growAll X sh p L) := rfl
    have tail : ∀ {y : ℕ × ℕ}, y ∈ growAll X sh p L → y ∈ growAll X sh p (q' :: L) := by
      intro y hy
      rw [e, pick_eq]
      split_ifs
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)
      · exact List.mem_cons_of_mem _ hy
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨by rw [e]; exact List.mem_cons_self, fun hp => ?_⟩
      rw [e, pick_eq, ite_eq_left hp]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · obtain ⟨h1, h2⟩ := all_mem h
      exact ⟨tail h1, fun hp => tail (h2 hp)⟩

lemma set_out (hS : S ⊆ (x :: l).toFinset) (h : x ∉ S) :
    S ⊆ l.toFinset ∧ code (x :: l) S = code l S ∧ dmask b (x :: l) S = wide (b*2^l.length) (dmask b l S) := by
  refine ⟨fun p hp => ?_, by rw [code, ite_eq_right h, add_zero], ?_⟩
  · rw [List.toFinset_cons] at hS
    exact (mem_insert.mp (hS hp)).resolve_left fun e => h (e ▸ hp)
  · rw [dmask, mask_cons, wide_eq]
    congr 2
    exact mask_congr fun S' _ => by rw [disjoint_insert_right]; exact and_iff_right h

lemma set_in (hx : x ∉ l) (hS : S ⊆ (x :: l).toFinset) (h : x ∈ S) : S.erase x ⊆ l.toFinset ∧
    code (x :: l) S = code l (S.erase x) + 2^l.length ∧ dmask b (x :: l) S = dmask b l (S.erase x) := by
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · rw [List.toFinset_cons] at hS
    exact (mem_insert.mp (hS (mem_of_mem_erase hp))).resolve_left (ne_of_mem_erase hp)
  · rw [code, ite_eq_left h]
    congr 1
    refine code_congr fun p hp => ?_
    rw [mem_erase]
    exact ⟨fun h => ⟨fun e => hx (e ▸ hp), h⟩, fun h => h.2⟩
  · have h0 : mask b l (fun S' => Disjoint S (insert x S')) = 0 := mask_none fun S' _ h' =>
      disjoint_left.mp h' h (mem_insert_self _ _)
    rw [dmask, mask_cons, h0, mul_zero, add_zero, dmask]
    refine mask_congr fun S' hS' => ?_
    have hx' : x ∉ S' := fun h => hx (by simpa using hS' h)
    exact ⟨fun h => disjoint_of_subset_left (erase_subset _ _) h, fun h' => disjoint_left.mpr fun p hp hp' =>
      disjoint_left.mp h' (mem_erase.mpr ⟨fun e => hx' (e ▸ hp'), hp⟩) hp'⟩

lemma closed_tail {r : α → α → Prop} (hx : x ∉ l) (h : Closed r (x :: l) S) :
    (x ∉ S → Closed r l S) ∧ (x ∈ S → Closed r l (S.erase x)) :=
  ⟨fun _ q hq p hp hr => h q hq p (List.mem_cons_of_mem _ hp) hr, fun _ q hq p hp hr =>
    mem_erase.mpr ⟨fun e => hx (e ▸ hp), h q (mem_of_mem_erase hq) p (List.mem_cons_of_mem _ hp) hr⟩⟩

lemma family_some {r : α → α → Prop} {L : List (ℕ × ℕ)} (hx : x ∉ l) (h : Family b r l L)
    (hQ : Q ⊆ l.toFinset) (hr : ∀ y ∈ Q, r y x) : Family b r (x :: l)
      (growSome (2^l.length) (b*2^l.length) (fun R => Nat.beq (Nat.land R (code l Q)) (code l Q)) L) := by
  intro S hS hc
  by_cases hxS : x ∈ S
  · obtain ⟨h1, h2, h3⟩ := set_in (b := b) hx hS hxS
    rw [h2, h3]
    refine (some_mem (h _ h1 ((closed_tail hx hc).2 hxS))).2 ?_
    rw [Nat.beq_eq, code_land]
    congr 1
    refine inter_eq_right.mpr fun y hy => mem_erase.mpr ⟨fun e => hx (e ▸ by simpa using hQ hy), ?_⟩
    exact hc x hxS y (List.mem_cons_of_mem _ (by simpa using hQ hy)) (hr y hy)
  · obtain ⟨h1, h2, h3⟩ := set_out (b := b) hS hxS
    rw [h2, h3]
    exact (some_mem (h _ h1 ((closed_tail hx hc).1 hxS))).1

lemma family_all {r : α → α → Prop} {L : List (ℕ × ℕ)} (hx : x ∉ l) (h : Family b r l L)
    (hr : ∀ y ∈ Q, r x y) : Family b r (x :: l)
      (growAll (2^l.length) (b*2^l.length) (fun R => Nat.beq (Nat.land R (code l Q)) 0) L) := by
  intro S hS hc
  by_cases hxS : x ∈ S
  · obtain ⟨h1, h2, h3⟩ := set_in (b := b) hx hS hxS
    rw [h2, h3]
    exact (all_mem (h _ h1 ((closed_tail hx hc).2 hxS))).1
  · obtain ⟨h1, h2, h3⟩ := set_out (b := b) hS hxS
    rw [h2, h3]
    refine (all_mem (h _ h1 ((closed_tail hx hc).1 hxS))).2 ?_
    rw [Nat.beq_eq, code_land, code_zero]
    intro y _ hy'
    obtain ⟨h5, h6⟩ := mem_inter.mp hy'
    exact hxS (hc y h5 x List.mem_cons_self (hr y h6))

/-! ## The numbers after a new point -/

/-- The fields `S ∪ {x}` of the new number `v`. -/
def vnew (σ : Sys α κ) (U b : ℕ) (l : List α) (x : α) : ℕ :=
  pk b l (fun S => if σ.AC S ∧ Disjoint (σ.rel l x) S then 2^(U - σ.d (insert x S)) else 0)

/-- The fields `S ∪ {x}` of the new number `u`. -/
def unew (σ : Sys α κ) (b : ℕ) (l : List α) (x : α) : ℕ :=
  pk b l (fun S => if σ.AC S ∧ Disjoint (σ.rel l x) S then 1 else 0)

/-- The number of new antichains and their sum. -/
def newCount (σ : Sys α κ) (l : List α) (x : α) : ℕ :=
  #(l.toFinset.powerset.filter fun S => σ.AC S ∧ Disjoint (σ.rel l x) S)

def newSum (σ : Sys α κ) (U : ℕ) (l : List α) (x : α) : ℕ :=
  ∑ S ∈ l.toFinset.powerset, if σ.AC S ∧ Disjoint (σ.rel l x) S then 2^(U - σ.d (insert x S)) else 0

lemma vnum_cons : vnum σ U b (x :: l) = Nat.add (vnum σ U b l) (Nat.shiftLeft (vnew σ U b l x) (b*2^l.length)) := by
  change _ = vnum σ U b l + vnew σ U b l x <<< (b*2^l.length)
  rw [Nat.shiftLeft_eq, mul_comm (vnew σ U b l x), vnum, pk_cons]
  congr 2
  exact pk_congr fun S hS => by simp only [Sys.AC_insert hS]

lemma unum_cons : unum σ b (x :: l) = Nat.add (unum σ b l) (Nat.shiftLeft (unew σ b l x) (b*2^l.length)) := by
  change _ = unum σ b l + unew σ b l x <<< (b*2^l.length)
  rw [Nat.shiftLeft_eq, mul_comm (unew σ b l x), unum, pk_cons]
  congr 2
  exact pk_congr fun S hS => by simp only [Sys.AC_insert hS]

lemma count_cons (hx : x ∉ l) : #((x :: l).toFinset.powerset.filter σ.AC) =
    #(l.toFinset.powerset.filter σ.AC) + newCount σ l x := by
  rw [newCount, card_filter, card_filter, card_filter, List.toFinset_cons, sum_powerset_insert (by simpa using hx)]
  congr 1
  exact sum_congr rfl fun S hS => by simp only [Sys.AC_insert (mem_powerset.mp hS)]

/-- The first number with fields `S ∪ {x}`, before the core points of `x` are counted. -/
lemma land_v (hb : U+8 ≤ b) : Nat.land (vnum σ U b l) (dmask b l Q) = xnum σ U b l Q ∅ := by
  rw [vnum, dmask, mask, pk_land, xnum]
  · refine pk_congr fun S _ => ?_
    by_cases h1 : σ.AC S <;> by_cases h2 : Disjoint Q S <;> simp only [h1, h2, and_true, and_false, ite_true, ite_false]
    · rw [empty_sdiff, card_empty, add_zero]; exact land_mask (two_le hb _)
    · exact Nat.and_zero _
    · exact Nat.zero_and _
    · exact Nat.zero_and _
  · intro S _
    split_ifs
    · exact two_le hb _
    · exact Nat.two_pow_pos b
  · intro S _
    have := Nat.two_pow_pos b
    split_ifs <;> omega

lemma land_u (hb : U+8 ≤ b) : Nat.land (unum σ b l) (dmask b l (σ.rel l x)) = unew σ b l x := by
  have h1 : 1 < 2^b := Nat.one_lt_two_pow (by omega)
  rw [unum, dmask, mask, pk_land, unew]
  · refine pk_congr fun S _ => ?_
    by_cases h1 : σ.AC S <;> by_cases h2 : Disjoint (σ.rel l x) S <;> simp only [h1, h2, and_true, and_false, ite_true, ite_false]
    · exact land_mask (by omega)
    · exact Nat.and_zero _
    · exact Nat.zero_and _
    · exact Nat.zero_and _
  · intro S _
    split_ifs <;> omega
  · intro S _
    split_ifs <;> omega

lemma unew_mod (hb : U+8 ≤ b) (h : l.Nodup) (hl : l.length ≤ 7) :
    Nat.mod (unew σ b l x) (2^b-1) = newCount σ l x := by
  rw [unew, pk_mod h, newCount, card_filter]
  refine small_sum hb hl h fun S _ => ?_
  split_ifs
  · exact Nat.one_le_two_pow
  · exact Nat.zero_le _

/-- The number of core points of an antichain with the new point. -/
lemma d_new (hS : S ⊆ l.toFinset) : σ.d (insert x S) =
    σ.d S + #((σ.near x ∩ σ.reach l.toFinset) \ σ.reach S) + #(σ.near x \ σ.reach l.toFinset) := by
  rw [Sys.d_insert, add_assoc, ← card_union_of_disjoint]
  · congr 2
    ext c
    have : c ∈ σ.reach S → c ∈ σ.reach l.toFinset := fun h => Sys.reach_mono hS h
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  · exact disjoint_left.mpr fun c h h' => (mem_sdiff.mp h').2 (mem_inter.mp (mem_sdiff.mp h).1).2

lemma d_new_le (hS : S ⊆ l.toFinset) :
    σ.d (insert x S) ≤ #(σ.reach l.toFinset) + #(σ.near x \ σ.reach l.toFinset) := by
  rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union, Sys.d, Sys.reach_insert, union_comm]
  exact card_le_card (union_subset_union (Sys.reach_mono hS) subset_rfl)

/-- With the fresh core points the fields are the final ones. -/
lemma shift_new (hU : #(σ.reach l.toFinset) + #(σ.near x \ σ.reach l.toFinset) ≤ U) :
    Nat.shiftRight (xnum σ U b l (σ.rel l x) (σ.near x ∩ σ.reach l.toFinset)) #(σ.near x \ σ.reach l.toFinset) =
      vnew σ U b l x := by
  have key : ∀ S ⊆ l.toFinset, U - (σ.d S + #((σ.near x ∩ σ.reach l.toFinset) \ σ.reach S)) =
      U - σ.d (insert x S) + #(σ.near x \ σ.reach l.toFinset) := by
    intro S hS
    have h1 := d_new_le (σ := σ) (x := x) hS
    have h2 := d_new (σ := σ) (x := x) hS
    omega
  rw [xnum, pk_shift, vnew]
  · refine pk_congr fun S hS => ?_
    split_ifs
    · rw [key S hS, pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    · exact Nat.zero_div _
  · intro S hS
    split_ifs
    · rw [key S hS, pow_add]; exact Dvd.intro_left _ rfl
    · exact dvd_zero _

lemma sum_new (hb : U+8 ≤ b) (h : l.Nodup) (hl : l.length ≤ 7)
    (hU : #(σ.reach l.toFinset) + #(σ.near x \ σ.reach l.toFinset) ≤ U) :
    Nat.shiftRight (Nat.mod (xnum σ U b l (σ.rel l x) (σ.near x ∩ σ.reach l.toFinset)) (2^b-1))
      #(σ.near x \ σ.reach l.toFinset) = newSum σ U l x := by
  rw [xnum, pk_mod h]
  · change (_ : ℕ) >>> (_ : ℕ) = _
    rw [Nat.shiftRight_eq_div_pow, newSum]
    refine Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos _) ?_
    rw [sum_mul]
    refine sum_congr rfl fun S hS => ?_
    have h1 := d_new_le (σ := σ) (x := x) (mem_powerset.mp hS)
    have h2 := d_new (σ := σ) (x := x) (mem_powerset.mp hS)
    split_ifs
    · rw [← pow_add]; congr 1; omega
    · rw [zero_mul]
  · refine small_sum hb hl h fun S _ => ?_
    split_ifs
    · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    · exact Nat.zero_le _

/-- What is missing after the new point. -/
lemma missing_cons {E : ℕ} (hK : σ.d σ.W ≤ K) (hl : ∀ p ∈ l, p ∈ σ.W) (hx : x ∈ σ.W) (hx' : x ∉ l)
    (hU : #(σ.reach l.toFinset) + #(σ.near x \ σ.reach l.toFinset) ≤ U) (hE : E * 2^K = 2^U * σ.rest K l) :
    E * 2^K = newSum σ U l x * 2^K + 2^U * σ.rest K (x :: l) := by
  rw [hE, Sys.rest_cons hl hx hx', mul_add, newSum, mul_sum, sum_mul]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have hS := mem_powerset.mp hS
  have h1 := d_new_le (σ := σ) (x := x) hS
  have h2 : σ.d (insert x S) ≤ K := (Sys.d_mono (insert_subset hx fun p hp => hl p (by simpa using hS hp))).trans hK
  rw [Sys.term]
  simp only [Sys.AC_insert hS]
  split_ifs
  · rw [← pow_add, ← pow_add]; congr 1; omega
  · rw [mul_zero, zero_mul]

/-- The new antichains have at least as many core points as points. -/
lemma size_new (hb : U+8 ≤ b) (h : l.Nodup) (hl : ∀ p ∈ l, p ∈ σ.W) (hx : x ∈ σ.W) (hx' : x ∉ l) :
    Nat.land (Nat.sub (vnew σ U b l x) (unew σ b l x)) (fields b (fun k => 2^(U-(k+1))-1) l.length 0) =
      Nat.sub (vnew σ U b l x) (unew σ b l x) := by
  have hub : 0 < 2^b := Nat.two_pow_pos b
  rw [fields_eq b _ l h, vnew, unew, pk_sub fun S _ => by split_ifs <;> simp [Nat.one_le_two_pow], pk_land]
  · refine pk_congr fun S hS => ?_
    split_ifs with h1
    · rw [land_ones]
      have h2 := σ.size (insert x S) (insert_subset hx fun p hp => hl p (by simpa using hS hp))
        ((Sys.AC_insert hS).mpr h1)
      rw [sub_card hS hx'] at h2
      have h3 : #S + 1 ≤ σ.d (insert x S) := h2
      congr 2; omega
    · exact Nat.zero_and _
  · intro S _
    have := two_le hb (σ.d (insert x S))
    split_ifs <;> omega
  · intro S _
    have := two_le hb (0+#S+1)
    omega

end CliqueTopology.Search
