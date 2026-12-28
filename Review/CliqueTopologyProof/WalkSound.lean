module

public import Review.CliqueTopologyProof.WalkStep
public import Review.CliqueTopologyProof.SearchStep
public import Review.CliqueTopologyProof.Basic

@[expose] public section

/-! # The walk finds every graph with many cliques -/

noncomputable section
namespace CliqueTopology.Walk

open Finset CliqueTopology.Search
open CliqueMore (force_eq)
open scoped Classical

variable {V : Type*} {H : SimpleGraph V} {C S Q D : Finset V} {l : List V} {x y c : V} {n b : ℕ}

/-! ## The end of a step -/

lemma fresh_true {need σ : ℕ} {val : ℕ → ℕ → Bool} : ∀ (fuel g₀ : ℕ), fresh need val σ fuel g₀ = true →
    ∀ g, g₀ ≤ g → g < g₀ + fuel → need ≤ Nat.shiftRight σ g → val g (Nat.shiftRight σ g) = true
  | 0, g₀, _, g, h1, h2, _ => by omega
  | fuel+1, g₀, h, g, h1, h2, h3 => by
    change CliqueMore.force (Nat.shiftRight σ g₀) (fun q => pick (Nat.ble need q)
      (pick (val g₀ q) (CliqueMore.force (Nat.succ g₀) (fresh need val σ fuel)) false) true) = true at h
    have h4 : Nat.shiftRight σ g ≤ Nat.shiftRight σ g₀ := by
      change σ >>> g ≤ σ >>> g₀
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h1) (Nat.two_pow_pos _)
    rw [force_eq, pick_eq, ite_eq_left (by rw [Nat.ble_eq]; omega), pick_eq, force_eq] at h
    split_ifs at h with h5
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h5
    · exact fresh_true fuel _ h g h1 (by rw [Nat.succ_eq_add_one]; omega) h3

lemma forceTriples_eq : ∀ (L : List (ℕ × ℕ × ℕ)) (f : List (ℕ × ℕ × ℕ) → Bool), forceTriples L f = f L
  | [], _ => rfl
  | p :: L, f => by
    change CliqueMore.force p.1 (fun x => CliqueMore.force p.2.1 fun y => CliqueMore.force p.2.2 fun z =>
      forceTriples L fun l => f ((x, y, z) :: l)) = _
    rw [force_eq, force_eq, force_eq, forceTriples_eq L]

/-- All fields full. -/
lemma pk_full (b : ℕ) : ∀ l : List V, pk b l (fun _ => 2^b-1) = 2^(b*2^l.length) - 1
  | [] => by rw [pk_nil]; simp
  | x :: l => by
    rw [pk_cons, pk_full b l, List.length_cons, pow_succ, mul_two, mul_add, pow_add]
    have := Nat.two_pow_pos (b*2^l.length)
    obtain ⟨k, hk⟩ : ∃ k, 2^(b*2^l.length) = k+1 := ⟨_, (Nat.succ_pred_eq_of_pos this).symm⟩
    rw [hk, Nat.add_sub_cancel]
    have : (k+1)*(k+1) = k + (k+1)*k + 1 := by ring
    omega

lemma dmask_empty : dmask b l ∅ = 2^(b*2^l.length) - 1 := by
  rw [← pk_full, dmask, mask]
  exact pk_congr fun S _ => by rw [ite_eq_left (disjoint_empty_left _)]

lemma dmask_new (hx : x ∉ l) : dmask b (x :: l) {x} = 2^(b*2^l.length) - 1 := by
  have h := dmask_in (b := b) hx (empty_subset l.toFinset)
  rwa [insert_empty, dmask_empty] at h

/-! ## The invariants -/

/-- What a state says about the placed points. -/
structure Ok (H : SimpleGraph V) (C : Finset V) (n b : ℕ) (l : List V) (s sh c v a : ℕ) (P : List (ℕ × ℕ))
    (T : List (ℕ × ℕ × ℕ)) : Prop where
  hs : s = l.length
  hsh : sh = b*2^l.length
  hc : c = #((sys H C).reach l.toFinset)
  hv : v = pk b l (term H C n)
  ha : a = total H C n l
  hP : ∃ l' : List V, l'.Perm l ∧ P = l'.map (entry H C b l)
  hT : Kinds H b l T ((sys H C).reach l.toFinset)

variable {need s sh k v a m lo vx : ℕ} {P P' : List (ℕ × ℕ)} {T T' : List (ℕ × ℕ × ℕ)} {l' : List V}

/-- The state after a new point. -/
lemma Ok.cons (ok : Ok H C n b l s sh k v a P T) (new : New H C n b need l x) (hp : l'.Perm l)
    (hT : Kinds H b (x :: l) T' ((sys H C).reach l.toFinset)) {g : ℕ}
    (hg : g = #((sys H C).near x \ (sys H C).reach l.toFinset)) :
    Ok H C n b (x :: l) (Nat.succ s) (Nat.mul 2 sh) (Nat.add k g)
      (Nat.add v (Nat.shiftLeft (pk b l fun S => term H C n (insert x S)) sh)) (Nat.add a (added H C n l x))
      ((pdeg H C l x, 2^(b*2^l.length)-1) :: l'.map (entry H C b (x :: l)))
      (pick (Nat.beq g 0) T' ((1, g, 2^(b*2^l.length)-1) :: T')) := by
  have hr : (sys H C).reach (x :: l).toFinset =
      ((sys H C).near x \ (sys H C).reach l.toFinset) ∪ (sys H C).reach l.toFinset := by
    rw [List.toFinset_cons, Sys.reach_insert, sdiff_union_self_eq_union]
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨x :: l', hp.cons x, ?_⟩, ?_⟩
  · rw [ok.hs]; rfl
  · rw [ok.hsh, List.length_cons, pow_succ, Nat.mul_eq]; ring
  · rw [hr, card_union_of_disjoint sdiff_disjoint, ok.hc, hg, Nat.add_eq, add_comm]
  · rw [ok.hv, ok.hsh, pk_cons]
    change pk b l (term H C n) + (pk b l fun S => term H C n (insert x S)) <<< (b*2^l.length) = _
    rw [Nat.shiftLeft_eq, mul_comm (pk b l fun S => term H C n (insert x S))]
  · rw [ok.ha, total_cons new.notin]; rfl
  · rw [List.map_cons]
    congr 1
    rw [entry, dmask_new new.notin, pdeg, pdeg, nb_card new.notin, ite_eq_right H.irrefl, add_zero]
  · rw [hr, pick_eq]
    split_ifs with h0
    · have h1 : (sys H C).near x \ (sys H C).reach l.toFinset = ∅ := card_eq_zero.mp (by rw [← hg]; simpa using h0)
      rw [h1, empty_union]; exact hT
    · have h1 : ((sys H C).near x \ (sys H C).reach l.toFinset).Nonempty := card_pos.mp (by
        rw [← hg]; exact Nat.pos_of_ne_zero (by simpa using h0))
      refine hT.cons sdiff_disjoint (Y := {x}) (by simp) h1 hg.symm (fun c hc => ?_) (card_singleton x).symm
        (dmask_new new.notin).symm
      obtain ⟨h2, h3⟩ := mem_sdiff.mp hc
      obtain ⟨h4, h5⟩ := mem_near.mp h2
      have h6 : nb H l c = ∅ := by
        have h7 := (not_congr (reach_iff (H := H) h4 (subset_refl l.toFinset))).mp h3
        rw [not_not] at h7
        exact subset_empty.mp fun z hz => absurd (nb_sub hz) (disjoint_left.mp h7 hz)
      rw [nb_cons, ite_eq_left h5.symm, h6, insert_empty]

/-- The end of a step leads to the state after the new point. -/
lemma finish_true (ok : Ok H C n b l s sh k v a P T) (new : New H C n b need l x) (hp : l'.Perm l)
    (good : Good H C n b l x ((sys H C).reach l.toFinset) m lo vx T') {next : Node}
    (h : finish n (2^b-1) s sh k v a need next m lo vx (l'.map (entry H C b (x :: l))) T' = true) :
    ∃ s sh k v a P T, Ok H C n b (x :: l) s sh k v a P T ∧ next s sh k v a P T = true := by
  obtain ⟨g, hg⟩ : ∃ g, g = #((sys H C).near x \ (sys H C).reach l.toFinset) := ⟨_, rfl⟩
  have hroom := new.room
  have hd : m + g = pdeg H C l x := by
    rw [good.hm, hg, pdeg, add_assoc, card_inter_add_card_sdiff, add_comm]
  have hn : #((sys H C).reach l.toFinset) + #((sys H C).near x \ (sys H C).reach l.toFinset) ≤ n := by omega
  rw [finish, force_eq, force_eq] at h
  have hσ : Nat.shiftRight (Nat.mod vx (2^b-1)) g = added H C n l x := by
    rw [good.hv, sum_shift new.width new.nodup new.short hn, ← hg]
    change (_ * _) >>> g = _
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hvs : Nat.shiftRight vx g = pk b l (fun S => term H C n (insert x S)) := by
    rw [good.hv, hg, part_shift hn]
  have h1 := fresh_true _ _ h g (by have := good.hlo; rw [Nat.sub_eq]; omega)
    (by
      have h2 := ok.hs; have h3 := ok.hc
      rw [Nat.sub_eq, Nat.sub_eq, Nat.sub_eq, Nat.add_eq]
      have := good.hlo
      omega) (by rw [hσ]; exact new.enough)
  rw [hσ, hvs, force_eq, forceList_eq, forceTriples_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq,
    show Nat.add m g = pdeg H C l x from hd] at h1
  have h2 := ok.cons new hp good.kinds hg
  refine ⟨_, _, _, _, _, _, _, h2, ?_⟩
  rw [ok.hsh] at h1 ⊢
  exact h1

/-! ## The order of the points -/

/-- Each point has the largest degree in the graph on the core and the points up to it. -/
def Greedy (H : SimpleGraph V) (C : Finset V) : List V → Prop
  | [] => True
  | x :: l => x ∉ l ∧ 1 ≤ pdeg H C l x ∧ (∀ c ∈ C, #(nb H (x :: l) c) ≤ pdeg H C l x) ∧
      (∀ y ∈ l, pdeg H C (x :: l) y ≤ pdeg H C l x) ∧ Greedy H C l

lemma Greedy.nodup : ∀ {l : List V}, Greedy H C l → l.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => List.nodup_cons.mpr ⟨h.1, h.2.2.2.2.nodup⟩

lemma Greedy.tail : ∀ {t : List V}, Greedy H C (t ++ l) → Greedy H C l
  | [], h => h
  | _ :: _, h => Greedy.tail h.2.2.2.2

/-- The degree of a point inside of a set. -/
lemma degree_split {A : Finset V} (h : Disjoint C A) (hA : l.toFinset = A) :
    #((C ∪ A).filter (H.Adj y)) = pdeg H C l y := by
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h), pdeg, nb, hA]
  rfl

theorem greedy_exists (H : SimpleGraph V) : ∀ (N : ℕ) (A : Finset V), #A = N →
    ∃ (C : Finset V) (l : List V), Ind H C ∧ Disjoint C l.toFinset ∧ C ∪ l.toFinset = A ∧ Greedy H C l := by
  intro N
  induction N with
  | zero =>
    intro A hA
    obtain rfl := card_eq_zero.mp hA
    exact ⟨∅, [], fun p hp => absurd hp (notMem_empty p), disjoint_empty_left _, by simp, trivial⟩
  | succ N ih =>
    intro A hA
    by_cases hi : Ind H A
    · exact ⟨A, [], hi, disjoint_empty_right _, by simp, trivial⟩
    · have hne : A.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hx, mx⟩ := exists_max_image A (fun y => #(A.filter (H.Adj y))) hne
      obtain ⟨C, l, hC, hd, hu, hg⟩ := ih (A.erase x) (by rw [card_erase_of_mem hx, hA]; rfl)
      have hxu : x ∉ C ∪ l.toFinset := by rw [hu]; exact notMem_erase x A
      have hxC : x ∉ C := fun h => hxu (mem_union_left _ h)
      have hxl : x ∉ l := fun h => hxu (mem_union_right _ (by simpa using h))
      have hA' : C ∪ (x :: l).toFinset = A := by
        rw [List.toFinset_cons, union_insert, hu, insert_erase hx]
      have hd' : Disjoint C (x :: l).toFinset := by
        rw [List.toFinset_cons, disjoint_insert_right]; exact ⟨hxC, hd⟩
      have deg : ∀ y, #(A.filter (H.Adj y)) = pdeg H C (x :: l) y := fun y => by
        rw [← hA']; exact degree_split hd' rfl
      have degx : pdeg H C (x :: l) x = pdeg H C l x := by
        rw [pdeg, pdeg, nb_card hxl, ite_eq_right H.irrefl, add_zero]
      have mx' : ∀ y ∈ A, pdeg H C (x :: l) y ≤ pdeg H C l x := fun y hy => by
        rw [← deg, ← degx, ← deg]; exact mx y hy
      refine ⟨C, x :: l, hC, hd', hA', hxl, ?_, ?_, ?_, hg⟩
      · rw [Ind] at hi
        push Not at hi
        obtain ⟨p, hp, q, hq, hpq⟩ := hi
        refine le_trans ?_ (mx' p hp)
        rw [← deg]
        exact card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, hpq⟩⟩
      · intro c hc
        refine le_trans ?_ (mx' c (hA' ▸ mem_union_left _ hc))
        rw [pdeg]; exact Nat.le_add_left _ _
      · exact fun y hy => mx' y (hA' ▸ mem_union_right _ (by simp [hy]))

/-! ## The whole walk -/

lemma test_bit {M j : ℕ} (h : Nat.beq (Nat.land (Nat.shiftRight M j) 1) 1 = true) : M.testBit j = true := by
  have h1 : (M >>> j) &&& 1 = 1 := Nat.eq_of_beq_eq_true h
  rw [Nat.testBit, Nat.and_comm, h1]; rfl

/-- If a node is `true`, then the test is `true` for all graphs that begin with its points. -/
theorem node_sound {L : List V} {f M : ℕ} (hb : n+8 ≤ b) (hC : #C + L.length = n) (greedy : Greedy H C L)
    (many : f * 2^L.length ≤ total H C n L) : ∀ (fuel : ℕ) (t l : List V) (s sh k v a : ℕ) (P : List (ℕ × ℕ))
    (T : List (ℕ × ℕ × ℕ)), l.length + fuel ≤ 8 → t ++ l = L → Ok H C n b l s sh k v a P T →
    node n f M (2^b-1) fuel s sh k v a P T = true → M.testBit (total H C n L / 2^L.length) = true := by
  intro fuel
  induction fuel with
  | zero => intro t l s sh k v a P T _ _ _ h; exact absurd h Bool.false_ne_true
  | succ fuel ih =>
    intro t l s sh k v a P T h8 ht ok h
    change pick (Nat.beq (Nat.land (Nat.shiftRight M (Nat.shiftRight a s)) 1) 1)
      (CliqueMore.force (Nat.sub (Nat.mul f (Nat.pow 2 (Nat.succ s))) a) fun need =>
        placed (2^b-1) sh need (kinds (2^b-1) sh need (finish n (2^b-1) s sh k v a need (node n f M (2^b-1) fuel)) T)
          P 0 1 v [] []) false = true at h
    rw [pick_eq, force_eq] at h
    split_ifs at h with h1
    rcases List.eq_nil_or_concat t with rfl | ⟨t, x, rfl⟩
    · obtain rfl : l = L := ht
      have h2 := test_bit h1
      change M.testBit (a >>> s) = true at h2
      rwa [Nat.shiftRight_eq_div_pow, ok.ha, ok.hs] at h2
    · have ht : t ++ (x :: l) = L := by rw [← ht]; simp
      have g1 : Greedy H C (x :: l) := Greedy.tail (t := t) (ht ▸ greedy)
      have hlen : t.length + (l.length + 1) = L.length := by rw [← ht]; simp
      have hreach : #((sys H C).reach l.toFinset) + #((sys H C).near x \ (sys H C).reach l.toFinset) ≤ #C := by
        rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
        exact card_le_card (union_subset reach_core (filter_subset _ _))
      have enough : Nat.sub (Nat.mul f (Nat.pow 2 (Nat.succ s))) a ≤ added H C n l x := by
        have h2 : total H C n L ≤ 2^t.length * total H C n (x :: l) := by
          rw [← ht]; exact total_append n t (ht ▸ greedy.nodup)
        rw [total_cons g1.1] at h2
        have h3 : f * 2^(l.length+1) ≤ total H C n l + added H C n l x := by
          refine Nat.le_of_mul_le_mul_left (?_ : 2^t.length * _ ≤ 2^t.length * _) (Nat.two_pow_pos _)
          refine le_trans (le_of_eq ?_) (many.trans h2)
          rw [← hlen, pow_add 2 t.length]; ring
        rw [Nat.sub_eq, ok.ha, ok.hs]
        exact Nat.sub_le_iff_le_add'.mpr h3
      have new : New H C n b (Nat.sub (Nat.mul f (Nat.pow 2 (Nat.succ s))) a) l x :=
        ⟨hb, (g1.2.2.2.2).nodup, by omega, g1.1, by omega, g1.2.1, g1.2.2.1, g1.2.2.2.1, enough⟩
      obtain ⟨l', hp, hP⟩ := ok.hP
      by_contra hno
      rw [ok.hsh, ok.hv, part_start, hP] at h
      refine placed_sound new ?_ l' [] 0 1 _ (by rw [List.append_nil]; exact hp) (by simp) (by simp) new.pos h
      intro l'' lo hp' hlo h
      refine kinds_sound new ?_ T _ ∅ _ _ _ [] ok.hT ⟨empty_subset _, ?_, hlo, ?_, rfl⟩ (disjoint_empty_right _)
        (union_empty _) h
      · intro m lo vx T' good h
        have ok1 : Ok H C n b l s (b*2^l.length) k (part H C n b l ∅ ∅) a P T :=
          ⟨ok.hs, rfl, ok.hc, part_start.symm, ok.ha, ok.hP, ok.hT⟩
        obtain ⟨s1, sh1, k1, v1, a1, P1, T1, ok2, h2⟩ := finish_true ok1 new hp' good h
        exact hno (ih t (x :: l) s1 sh1 k1 v1 a1 P1 T1 (by rw [List.length_cons]; omega) ht ok2 h2)
      · rw [inter_empty, card_empty, add_zero]
      · rw [inter_empty]

lemma digits_test : ∀ {l : List ℕ} {k : ℕ}, (digits l).testBit k = true → k ∈ l
  | [], k, h => by simp [digits] at h
  | j :: l, k, h => by
    have e : digits (j :: l) = 2^j ||| digits l := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h
    rcases h with h | h
    · rw [decide_eq_true_eq] at h; rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (digits_test h)

/-- The cliques of a graph, counted by the sum. -/
lemma clique_total [Fintype V] {G : SimpleGraph V} (hC : Ind Gᶜ C) (hd : Disjoint C l.toFinset)
    (hu : C ∪ l.toFinset = univ) (hl : l.Nodup) (hn : Fintype.card V = n) :
    total Gᶜ C n l = #(CliqueCounts.cliques G) * 2^l.length := by
  have ind : ∀ S : Finset V, Ind Gᶜ S ↔ G.IsClique (S : Set V) := by
    intro S
    constructor
    · intro h p hp q hq hne
      by_contra ha
      exact h p hp q hq ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne, ha⟩)
    · intro h p hp q hq ha
      obtain ⟨h1, h2⟩ := (SimpleGraph.compl_adj _ _ _).mp ha
      exact h2 (h hp hq h1)
  have card : #C + l.length = n := by
    rw [← List.toFinset_card_of_nodup hl, ← card_union_of_disjoint hd, hu, card_univ, hn]
  have out : CliqueCounts.outside G C = l.toFinset.powerset.filter (Ind Gᶜ) := by
    ext S
    rw [CliqueCounts.mem_outside, mem_filter, mem_powerset, ind, and_comm]
    refine and_congr_left fun _ => ⟨fun h p hp => ?_, fun h => ?_⟩
    · have := mem_univ p
      rw [← hu] at this
      exact (mem_union.mp this).resolve_left (disjoint_left.mp h hp)
    · exact disjoint_of_subset_left h hd.symm
  rw [CliqueCounts.core_sum ((ind C).mp hC), out, sum_filter, total, sum_mul]
  refine sum_congr rfl fun S hS => ?_
  have hS := mem_powerset.mp hS
  rw [term]
  split_ifs
  · have e : CliqueCounts.common G C S = C \ (sys Gᶜ C).reach S := by
      ext c
      rw [CliqueCounts.mem_common, mem_sdiff]
      refine and_congr_right fun hc => ?_
      rw [mem_reach]
      push Not
      refine forall₂_congr fun p hp => ?_
      have hne : p ≠ c := fun e => disjoint_left.mp hd hc (e ▸ hS hp)
      rw [mem_near, SimpleGraph.compl_adj]
      constructor
      · exact fun h h' => h'.2.2 h.symm
      · intro h
        by_contra ha
        exact h ⟨hc, hne, fun h => ha h.symm⟩
    have h1 : (sys Gᶜ C).d S ≤ #C := card_le_card reach_core
    rw [e, card_sdiff_of_subset reach_core, ← pow_add]
    congr 1
    change _ = #C - (sys Gᶜ C).d S + _
    omega
  · rw [zero_mul]

lemma ind_empty : Ind H ∅ := fun p hp => absurd hp (notMem_empty p)

/-- If the walk gives `true`, then the clique count of a graph on `n` vertices is in the list, if it is at least `f`. -/
theorem walk_graph [Fintype V] {G : SimpleGraph V} (hn : Fintype.card V = n) {f fuel : ℕ} {L : List ℕ} (hb : n+8 ≤ b)
    (hf : fuel ≤ 8) (h : walk b n f fuel L = true) (hk : f ≤ #(CliqueCounts.cliques G)) : #(CliqueCounts.cliques G) ∈ L := by
  obtain ⟨C, l, hC, hd, hu, hg⟩ := greedy_exists Gᶜ _ (univ : Finset V) rfl
  have e := clique_total hC hd hu hg.nodup hn
  have card : #C + l.length = n := by
    rw [← List.toFinset_card_of_nodup hg.nodup, ← card_union_of_disjoint hd, hu, card_univ, hn]
  rw [walk, force_eq, force_eq, force_eq] at h
  have h0 : term Gᶜ C n ∅ = 2^n := by rw [term, ite_eq_left ind_empty, Sys.d_empty, Nat.sub_zero]
  have ok : Ok Gᶜ C n b [] 0 b 0 (Nat.pow 2 n) (Nat.pow 2 n) [] [] := by
    refine ⟨rfl, by simp, ?_, ?_, ?_, ⟨[], List.Perm.refl _, rfl⟩, ?_⟩
    · rw [List.toFinset_nil, Sys.reach_empty, card_empty]
    · rw [pk_nil, h0]; rfl
    · rw [total, List.toFinset_nil, powerset_empty, sum_singleton, h0]; rfl
    · rw [List.toFinset_nil, Sys.reach_empty]; rfl
  have h1 := node_sound hb card hg (by rw [e]; exact Nat.mul_le_mul_right _ hk) fuel l [] _ _ _ _ _ _ _
    (by simpa using hf) (List.append_nil l) ok h
  rw [e, Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at h1
  exact digits_test h1

theorem walk_sound {f fuel : ℕ} {L : List ℕ} (hb : n+8 ≤ b) (hf : fuel ≤ 8) (h : walk b n f fuel L = true) :
    ∀ k ∈ CliqueCounts.spectrum n, f ≤ k → k ∈ L := by
  intro k hk hfk
  obtain ⟨G, rfl⟩ := CliqueCounts.mem_spectrum.mp hk
  exact walk_graph (Fintype.card_fin n) hb hf h hfk

end CliqueTopology.Walk
