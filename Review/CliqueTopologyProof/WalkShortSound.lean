module

public import Review.CliqueTopologyProof.WalkShortStep

@[expose] public section

/-! # The shorter walk finds every graph without a vertex that is adjacent to all others -/

noncomputable section
namespace CliqueTopology.Walk

open Finset CliqueTopology.Search
open CliqueMore (force_eq)
open scoped Classical

variable {V : Type*} {H : SimpleGraph V} {C : Finset V} {l l' L : List V} {x : V} {n b f : ℕ} {U K : ℕ}
variable {need s sh k v a m lo vx : ℕ} {P P' : List (ℕ × ℕ)} {T T' : List (ℕ × ℕ × ℕ)}

/-! ## The end of a step -/

lemma fresh_short_true {σ : ℕ} {val : ℕ → ℕ → Bool} : ∀ (k g₀ : ℕ), freshShort U s a val σ k g₀ = true →
    ∀ g r, g₀ ≤ g → g + r + 1 = g₀ + k → 2^s * look U r ≤ a + σ / 2^g → val g (a + σ / 2^g) = true
  | 0, g₀, _, g, r, h1, h2, _ => by omega
  | k+1, g₀, h, g, r, h1, h2, h3 => by
    change CliqueMore.force (a + σ >>> g₀) (fun a' => pick (pick (Nat.ble (look U k <<< s) a') (val g₀ a') true)
      (CliqueMore.force (Nat.succ g₀) (freshShort U s a val σ k)) false) = true at h
    rw [force_eq, force_eq, pick_eq, Nat.shiftRight_eq_div_pow] at h
    split_ifs at h with h5
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · obtain rfl : r = k := by omega
      rwa [pick_eq, ite_eq_left (by rw [Nat.ble_eq, Nat.shiftLeft_eq, mul_comm]; exact h3)] at h5
    · exact fresh_short_true k _ h g r h1 (by rw [Nat.succ_eq_add_one]; omega) h3

lemma least_le : ∀ {r g : ℕ}, g ≤ r → least U s a r ≤ (2^s * look U (r-g) - a) * 2^g
  | 0, g, h => by
    obtain rfl : g = 0 := by omega
    change (look U 0) <<< s - a ≤ _
    rw [Nat.shiftLeft_eq, mul_comm, pow_zero, mul_one]
  | r+1, g, h => by
    have e : least U s a (r+1) = min (look U (r+1) <<< s - a) (2 * least U s a r) := by
      change CliqueMore.force (look U (r+1) <<< s - a) (fun x => CliqueMore.force (2 * least U s a r) fun y =>
        pick (Nat.ble x y) x y) = _
      rw [force_eq, force_eq, pick_eq, min_def]
      simp only [Nat.ble_eq]
    rw [e]
    rcases g with _ | g
    · refine (min_le_left _ _).trans ?_
      rw [Nat.shiftLeft_eq, mul_comm, pow_zero, mul_one, Nat.sub_zero]
    · refine (min_le_right _ _).trans ?_
      rw [Nat.add_sub_add_right, pow_succ, ← mul_assoc, mul_comm]
      exact Nat.mul_le_mul_right _ (least_le (by omega))

/-- The end of a step leads to the state after the new point. -/
lemma finish_short_true (ok : Ok H C n b l s sh k v a P T) (new : Next H C n b need l x) (hp : l'.Perm l)
    (large : 2^(l.length+1) * look U (unused H C n (x :: l)) ≤ total H C n (x :: l))
    (good : Good H C n b l x ((sys H C).reach l.toFinset) m lo vx T') {next : Node}
    (h : finishShort n (2^b-1) U s sh k v a next m lo vx (l'.map (entry H C b (x :: l))) T' = true) :
    ∃ s sh k v a P T, Ok H C n b (x :: l) s sh k v a P T ∧ next s sh k v a P T = true := by
  obtain ⟨g, hg⟩ : ∃ g, g = newCore H C l x := ⟨_, rfl⟩
  have hroom : #((sys H C).reach l.toFinset) + newCore H C l x + (l.length + 1) ≤ n := new.room
  have hd : m + g = pdeg H C l x := by
    rw [good.hm, hg, pdeg, add_assoc, newCore, card_inter_add_card_sdiff, add_comm]
  have hn : #((sys H C).reach l.toFinset) + #((sys H C).near x \ (sys H C).reach l.toFinset) ≤ n := by
    change _ + newCore H C l x ≤ n; omega
  have hun : unused H C n (x :: l) = n - (l.length + 1 + (#((sys H C).reach l.toFinset) + newCore H C l x)) := by
    rw [unused, reach_new, List.length_cons]
  rw [finishShort, force_eq, force_eq, force_eq] at h
  have hσ : Nat.mod vx (2^b-1) / 2^g = added H C n l x := by
    rw [good.hv, sum_shift new.width new.nodup new.short hn]
    change _ * 2^newCore H C l x / 2^g = _
    rw [← hg, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hvs : Nat.shiftRight vx g = pk b l (fun S => term H C n (insert x S)) := by
    rw [good.hv, hg]; exact part_shift hn
  have h1 := fresh_short_true _ _ h g (unused H C n (x :: l)) (by have := good.hlo; rw [Nat.sub_eq]; omega)
    (by
      have h2 := ok.hs; have h3 := ok.hc; have h4 := good.hlo
      rw [Nat.sub_eq, Nat.sub_eq, Nat.sub_eq, Nat.add_eq, hun]
      omega)
    (by rw [hσ, ok.hs, ok.ha, ← total_cons new.notin]; exact large)
  rw [hσ, hvs, force_eq, forceList_eq, forceTriples_eq, force_eq, force_eq, force_eq, force_eq,
    show Nat.add m g = pdeg H C l x from hd] at h1
  have h2 := Ok.cons (need := 0) ok ⟨new.width, new.nodup, new.short, new.notin, new.room, new.pos, new.core, new.old,
    Nat.zero_le _⟩ hp good.kinds hg
  refine ⟨_, _, _, _, _, _, _, h2, ?_⟩
  rw [ok.hsh] at h1 ⊢
  exact h1

/-! ## One step -/

/-- If a state is `true`, then the test is `true` when all points are placed, and otherwise the state after the
next point is `true`. -/
theorem step_short_true {M : ℕ} (hb : n+8 ≤ b) (h15 : n ≤ 15) (hU : Table f n (look U)) (w : Whole H C n f L)
    {t : List V} (h7 : l.length ≤ 7) (ht : t ++ l = L) (ok : Ok H C n b l s sh k v a P T) {next : Node}
    (h : stepShort n U M (2^b-1) next s sh k v a P T = true) :
    M.testBit (total H C n L / 2^L.length) = true ∨
    ∃ (t : List V) (x : V), t ++ (x :: l) = L ∧
      ∃ s sh k v a P T, Ok H C n b (x :: l) s sh k v a P T ∧ next s sh k v a P T = true := by
  have hr : Nat.sub n (Nat.add s k) = unused H C n l := by rw [ok.hs, ok.hc]; rfl
  rw [stepShort, hr] at h
  rcases List.eq_nil_or_concat t with rfl | ⟨t, x, rfl⟩
  · obtain rfl : l = L := ht
    have h0 : unused H C n l = 0 := by rw [unused, w.full, add_comm, w.card, Nat.sub_self]
    rw [h0] at h
    have h2 := test_bit h
    change M.testBit (a >>> s) = true at h2
    rw [Nat.shiftRight_eq_div_pow, ok.ha, ok.hs] at h2
    exact .inl h2
  · have ht : t ++ (x :: l) = L := by rw [← ht]; simp
    refine .inr ⟨t, x, ht, ?_⟩
    have g1 : Greedy H C (x :: l) := Greedy.tail (t := t) (ht ▸ w.greedy)
    have len : #C + (l.length+1) ≤ n := by
      have := w.card; rw [← ht, List.length_append, List.length_cons] at this; omega
    have hroom := room_core (H := H) (C := C) (l := l) (x := x)
    have large := state_bound hU h15 w t (x :: l) ht
    rw [List.length_cons] at large
    have hun := unused_cons (H := H) (x := x) len
    obtain ⟨r, hr'⟩ : ∃ r, unused H C n l = r+1 := ⟨unused H C n (x :: l) + newCore H C l x, by omega⟩
    rw [hr'] at h
    change CliqueMore.force (least U (Nat.succ s) a r) (fun need => placed (2^b-1) sh need
      (kinds (2^b-1) sh need (finishShort n (2^b-1) U s sh k v a next) T) P 0 1 v [] []) = true at h
    rw [force_eq] at h
    have new : Next H C n b (least U (Nat.succ s) a r) l x := by
      refine ⟨hb, (g1.2.2.2.2).nodup, h7, g1.1, ?_, g1.2.1, g1.2.2.1, g1.2.2.2.1, ?_⟩
      · change _ + newCore H C l x + _ ≤ n; omega
      · refine (least_le (g := newCore H C l x) (by omega)).trans (Nat.mul_le_mul_right _ ?_)
        rw [show r - newCore H C l x = unused H C n (x :: l) by omega, ok.hs, ok.ha]
        rw [total_cons g1.1] at large
        exact Nat.sub_le_iff_le_add'.mpr large
    obtain ⟨l', hp, hP⟩ := ok.hP
    by_contra hno
    rw [ok.hsh, ok.hv, part_start, hP] at h
    refine placed_short new ?_ l' [] 0 1 _ (by rw [List.append_nil]; exact hp) (by simp) (by simp) new.pos h
    intro l'' lo hp' hlo h
    refine kinds_short new ?_ T _ ∅ _ _ _ [] ok.hT ⟨empty_subset _, ?_, hlo, ?_, rfl⟩ (disjoint_empty_right _)
      (union_empty _) h
    · intro m lo vx T' good h
      have ok1 : Ok H C n b l s (b*2^l.length) k (part H C n b l ∅ ∅) a P T :=
        ⟨ok.hs, rfl, ok.hc, part_start.symm, ok.ha, ok.hP, ok.hT⟩
      exact hno (finish_short_true ok1 new hp' large good h)
    · rw [inter_empty, card_empty, add_zero]
    · rw [inter_empty]

theorem node_short_sound {M : ℕ} (hb : n+8 ≤ b) (h15 : n ≤ 15) (hU : Table f n (look U)) (w : Whole H C n f L) :
    ∀ (fuel : ℕ) (t l : List V) (s sh k v a : ℕ) (P : List (ℕ × ℕ)) (T : List (ℕ × ℕ × ℕ)), l.length + fuel ≤ 8 →
      t ++ l = L → Ok H C n b l s sh k v a P T → nodeShort n U M (2^b-1) fuel s sh k v a P T = true →
      M.testBit (total H C n L / 2^L.length) = true := by
  intro fuel
  induction fuel with
  | zero => intro t l s sh k v a P T _ _ _ h; exact absurd h Bool.false_ne_true
  | succ fuel ih =>
    intro t l s sh k v a P T h8 ht ok h
    rcases step_short_true hb h15 hU w (by omega) ht ok h with h | ⟨t, x, ht, s, sh, k, v, a, P, T, ok, h⟩
    · exact h
    · exact ih t (x :: l) s sh k v a P T (by rw [List.length_cons]; omega) ht ok h

/-! ## The windows -/

/-- The key of the state with the first `j` points. -/
def key (K b : ℕ) (H : SimpleGraph V) (C : Finset V) (n : ℕ) (L : List V) (j : ℕ) : ℕ :=
  pk b (L.drop (L.length - j)) (term H C n) % K

theorem in_short_sound {M fuel : ℕ} (hb : n+8 ≤ b) (h15 : n ≤ 15) (hU : Table f n (look U)) (w : Whole H C n f L) :
    ∀ (W : List (ℕ × ℕ)) (t l : List V) (s sh k v a : ℕ) (P : List (ℕ × ℕ)) (T : List (ℕ × ℕ × ℕ)),
      l.length + W.length + fuel ≤ 8 → t ++ l = L →
      (∀ i p, W[i]? = some p → p.1 ≤ key K b H C n L (l.length+i) ∧ key K b H C n L (l.length+i) < p.2) →
      Ok H C n b l s sh k v a P T → nodeShortIn K n U M (2^b-1) fuel W s sh k v a P T = true →
      M.testBit (total H C n L / 2^L.length) = true := by
  intro W
  induction W with
  | nil => exact fun t l s sh k v a P T h8 ht _ ok h => node_short_sound hb h15 hU w fuel t l s sh k v a P T (by simpa using h8) ht ok h
  | cons p W ih =>
    intro t l s sh k v a P T h8 ht hW ok h
    rw [List.length_cons] at h8
    change pick (CliqueMore.force (v % K) fun k => pick (Nat.ble p.1 k) (Nat.ble p.2 k) true) true
      (stepShort n U M (2^b-1) (nodeShortIn K n U M (2^b-1) fuel W) s sh k v a P T) = true at h
    have hk : key K b H C n L (l.length+0) = v % K := by
      have e : L.length - l.length = t.length := by rw [← ht, List.length_append, Nat.add_sub_cancel]
      rw [key, add_zero, e, ← ht, List.drop_left, ok.hv]
    obtain ⟨h1, h2⟩ := hW 0 p rfl
    rw [hk] at h1 h2
    have h3 : (pick (Nat.ble p.1 (v % K)) (Nat.ble p.2 (v % K)) true) = false := by
      rw [pick_eq, ite_eq_left (Nat.ble_eq.mpr h1), Bool.eq_false_iff, Ne, Nat.ble_eq]
      omega
    rw [force_eq, h3, pick_false] at h
    rcases step_short_true hb h15 hU w (by omega) ht ok h with h | ⟨t, x, ht, s, sh, k, v, a, P, T, ok, h⟩
    · exact h
    · refine ih t (x :: l) s sh k v a P T (by rw [List.length_cons]; omega) ht (fun i q hq => ?_) ok h
      have h4 := hW (i+1) q hq
      rw [List.length_cons, show l.length+1+i = l.length+(i+1) by omega]
      exact h4

/-- A graph without a vertex adjacent to all others has a core and placed points as the walk needs them. -/
theorem whole_exists [Fintype V] {G : SimpleGraph V} (hn : Fintype.card V = n) (h : ∀ v, ∃ w, w ≠ v ∧ ¬G.Adj v w)
    (hk : f ≤ #(CliqueCounts.cliques G)) : ∃ (C : Finset V) (L : List V), Whole Gᶜ C n f L ∧
      total Gᶜ C n L = #(CliqueCounts.cliques G) * 2^L.length := by
  obtain ⟨C, l, hC, hd, hu, hg⟩ := greedy_exists Gᶜ _ (univ : Finset V) rfl
  have e := clique_total hC hd hu hg.nodup hn
  have card : #C + l.length = n := by
    rw [← List.toFinset_card_of_nodup hg.nodup, ← card_union_of_disjoint hd, hu, card_univ, hn]
  refine ⟨C, l, ⟨hC, hd, card, hg, by rw [e]; exact Nat.mul_le_mul_right _ hk, Subset.antisymm reach_core fun c hc => ?_⟩, e⟩
  obtain ⟨y, hy, ha⟩ := h c
  have ha : Gᶜ.Adj c y := (SimpleGraph.compl_adj _ _ _).mpr ⟨hy.symm, ha⟩
  have hyl : y ∈ l.toFinset := by
    have := mem_univ y
    rw [← hu] at this
    exact (mem_union.mp this).resolve_left fun h => hC c hc y h ha
  exact mem_reach.mpr ⟨y, hyl, mem_near.mpr ⟨hc, ha.symm⟩⟩

/-- One part of the walk, for one graph. -/
theorem part_sound {fuel : ℕ} {M : List ℕ} {W : List (ℕ × ℕ)} (hb : n+8 ≤ b) (h15 : n ≤ 15) (hU : Table f n (look U))
    (h8 : W.length + fuel ≤ 7) (h : walkShort K b n U fuel M W = true) (w : Whole H C n f L)
    (hW : ∀ i p, W[i]? = some p → p.1 ≤ key K b H C n L (i+1) ∧ key K b H C n L (i+1) < p.2) :
    (digits M).testBit (total H C n L / 2^L.length) = true := by
  rw [walkShort, force_eq, force_eq, force_eq] at h
  have h0 : term H C n ∅ = 2^n := by rw [term, ite_eq_left ind_empty, Sys.d_empty, Nat.sub_zero]
  have ok : Ok H C n b [] 0 b 0 (Nat.pow 2 n) (Nat.pow 2 n) [] [] := by
    refine ⟨rfl, by simp, ?_, ?_, ?_, ⟨[], List.Perm.refl _, rfl⟩, ?_⟩
    · rw [List.toFinset_nil, Sys.reach_empty, card_empty]
    · rw [pk_nil, h0]; rfl
    · rw [total, List.toFinset_nil, powerset_empty, sum_singleton, h0]; rfl
    · rw [List.toFinset_nil, Sys.reach_empty]; rfl
  rcases step_short_true hb h15 hU w (by simp) (List.append_nil L) ok h with h | ⟨t, x, ht, s, sh, k, v, a, P, T, ok, h⟩
  · exact h
  · exact in_short_sound hb h15 hU w W t [x] s sh k v a P T (by rw [List.length_singleton]; omega) ht
      (fun i p hp => by rw [List.length_singleton, add_comm]; exact hW i p hp) ok h

/-- All graphs with `n` vertices in the windows `W` have a clique count in the list, if it is at least `f` and no vertex
is adjacent to all others. -/
def Fine (K b n f : ℕ) (M : List ℕ) (W : List (ℕ × ℕ)) : Prop :=
  ∀ (H : SimpleGraph (Fin n)) (C : Finset (Fin n)) (L : List (Fin n)), Whole H C n f L →
    (∀ i p, W[i]? = some p → p.1 ≤ key K b H C n L (i+1) ∧ key K b H C n L (i+1) < p.2) →
    (digits M).testBit (total H C n L / 2^L.length) = true

theorem Fine.part {fuel : ℕ} {M : List ℕ} {W : List (ℕ × ℕ)} (hb : n+8 ≤ b) (h15 : n ≤ 15) (hU : Table f n (look U))
    (h8 : W.length + fuel ≤ 7) (h : walkShort K b n U fuel M W = true) : Fine K b n f M W :=
  fun _ _ _ w hW => part_sound hb h15 hU h8 h w hW

/-- The last window is cut in two. -/
theorem Fine.cut {M : List ℕ} {W : List (ℕ × ℕ)} {lo hi : ℕ} (mid : ℕ) (h1 : Fine K b n f M (W ++ [(lo, mid)]))
    (h2 : Fine K b n f M (W ++ [(mid, hi)])) : Fine K b n f M (W ++ [(lo, hi)]) := by
  intro H C L w hW
  obtain ⟨h3, h4⟩ := hW W.length (lo, hi) (by simp)
  have old : ∀ (q : ℕ × ℕ), (q.1 ≤ key K b H C n L (W.length+1) ∧ key K b H C n L (W.length+1) < q.2) →
      ∀ i p, (W ++ [q])[i]? = some p → p.1 ≤ key K b H C n L (i+1) ∧ key K b H C n L (i+1) < p.2 := by
    intro q hq i p hp
    rcases Nat.lt_trichotomy i W.length with hi' | rfl | hi'
    · refine hW i p ?_
      rw [List.getElem?_append_left hi'] at hp ⊢
      exact hp
    · obtain rfl : q = p := by simpa using hp
      exact hq
    · rw [List.getElem?_eq_none (by simp; omega)] at hp
      exact absurd hp (by simp)
  rcases Nat.lt_or_ge (key K b H C n L (W.length+1)) mid with h | h
  · exact h1 H C L w (old (lo, mid) ⟨h3, h⟩)
  · exact h2 H C L w (old (mid, hi) ⟨h, h4⟩)

/-- All keys are in the window. -/
theorem Fine.all {M : List ℕ} {W : List (ℕ × ℕ)} (hK : 0 < K) (h : Fine K b n f M (W ++ [(0, K)])) : Fine K b n f M W := by
  intro H C L w hW
  refine h H C L w fun i p hp => ?_
  rcases Nat.lt_trichotomy i W.length with hi' | rfl | hi'
  · rw [List.getElem?_append_left hi'] at hp
    exact hW i p hp
  · obtain rfl : (0, K) = p := by simpa using hp
    exact ⟨Nat.zero_le _, Nat.mod_lt _ hK⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at hp
    exact absurd hp (by simp)

end CliqueTopology.Walk
