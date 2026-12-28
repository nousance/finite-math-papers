module

public import Review.CliqueTopologyProof.SearchSound

@[expose] public section

/-! # One step of the search, and the whole search -/

noncomputable section
namespace CliqueTopology.Search

open Finset
open CliqueMore (force_eq)
open scoped Classical

variable {α κ : Type*} {σ : Sys α κ} {K U b : ℕ} {l : List α} {x : α} {Q S : Finset α}
  {c v u a E dl sl ups : ℕ} {dn up : List (ℕ × ℕ)} {T : List (ℕ × ℕ × ℕ)}

lemma every_mem {β : Type} {p : β → Bool} : ∀ {L : List β}, every p L = true → ∀ q ∈ L, p q = true
  | y :: L, h, q, hq => by
    have h : pick (p y) (every p L) false = true := h
    rw [pick_eq] at h
    split_ifs at h with h1
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h1
    · exact every_mem h q hq

lemma ty_land {k : κ} (h : Nat.land (ty σ l k) (code l S) ≠ 0) : ∃ y ∈ l, k ∈ σ.near y ∧ y ∈ S := by
  rw [ty, code_land, Ne, code_zero] at h
  push Not at h
  obtain ⟨y, hy, hy'⟩ := h
  obtain ⟨h1, h2⟩ := mem_inter.mp hy'
  exact ⟨y, hy, (mem_filter.mp h1).2, h2⟩

/-- The code of the lower placed points. -/
lemma lows_eq (h : ups = code l (l.toFinset.filter σ.up)) :
    Nat.sub (Nat.sub (2^l.length) 1) ups = code l (l.toFinset.filter fun y => ¬σ.up y) := by
  have h1 : Nat.sub (2^l.length) 1 = code l l.toFinset := (code_all fun p hp => by simpa using hp).symm
  have h2 := code_diff l l.toFinset (l.toFinset.filter σ.up)
  rw [code_land, inter_eq_left.mpr (filter_subset _ _)] at h2
  rw [h1, h, h2]
  congr 1
  ext y
  simp only [mem_sdiff, mem_filter]
  tauto

lemma gate {A B z : Bool} (h : (if A = true then if z = true then true else B else false) = true) :
    A = true ∧ (z = true ∨ B = true) := by
  cases A <;> cases B <;> cases z <;> simp_all

/-- One set of comparable placed points: the walk through all choices reaches the test for `x`. -/
lemma branch (ok : Ok σ K U b l c v u a E dl sl ups dn up T) (hb : U+8 ≤ b) (hK : σ.d σ.W ≤ K)
    (hl7 : l.length ≤ 7) (hx : x ∈ σ.W) (hx' : x ∉ l) (least : ∀ y ∈ σ.W, y ∉ l → σ.key x ≤ σ.key y)
    {next : Next} (hnext : l.length + 1 < #σ.W → Sound σ K U b (l.length+1) next) {lo hi full none : ℕ}
    (hlo : lo ≤ #(σ.near x)) (hhi : #(σ.near x) < hi) (hc : c + hi ≤ U)
    (hfull : ∀ k ∈ σ.reach l.toFinset, Nat.land (ty σ l k) full ≠ 0 → k ∈ σ.near x)
    (hnone : ∀ k ∈ σ.reach l.toFinset, Nat.land (ty σ l k) none ≠ 0 → k ∉ σ.near x)
    {vx ux cnt : ℕ} (hvx : vx = Nat.land v (dmask b l (σ.rel l x))) (hux : ux = Nat.land u (dmask b l (σ.rel l x)))
    (hcnt : cnt = Nat.mod ux (2^b-1))
    (h : sort (2^l.length) (b*2^l.length) hi full none (free (2^l.length) (b*2^l.length) hi (leaf (2^b-1) lo hi
      (value (2^b-1) (2^U) (level U b #σ.W l.length) next c v u a E dl sl ups dn up (decide (σ.up x))
        (code l (σ.rel l x)) ux cnt))) T [] 0 vx [] = true) : False := by
  have hU : #(σ.reach l.toFinset) ≤ U := ok.core.trans ok.room
  have hf : #(σ.near x \ σ.reach l.toFinset) ≤ #(σ.near x) := card_le_card sdiff_subset
  rw [ok.hu, land_u hb] at hux
  rw [hux, unew_mod hb ok.nodup hl7] at hcnt
  rw [ok.hv, land_v hb] at hvx
  subst hux hcnt
  refine sort_sound (x := x) (Q := σ.rel l x) hb ok.nodup hU hhi hfull hnone ?_ T [] (σ.reach l.toFinset) ∅ ∅ 0 vx []
    ok.kinds rfl ⟨empty_subset _, ?_, ?_, rfl⟩ (disjoint_empty_right _) (disjoint_empty_right _) (by simp) h
  · intro fl Z Dec m vx T' hk good dis all h'
    refine free_sound (x := x) (Q := σ.rel l x) hb ok.nodup hU hhi ?_ fl Z Dec m vx T' hk good dis all h'
    intro m vx T' good h''
    have hd : m + #(σ.near x \ σ.reach l.toFinset) = #(σ.near x) := by
      rw [good.hm, card_inter_add_card_sdiff]
    exact value_sound ok hb hK hl7 hx hx' least hnext (by omega) good (leaf_true h'' (by omega) (by omega))
  · rw [inter_empty, card_empty]
  · rw [inter_empty]; exact hvx

lemma log_le {n m : ℕ} (hm : m ≠ 0) (h : 2^n ≤ m) : n ≤ Nat.log2 m := (Nat.le_log2 hm).mpr h

/-- One step is right. If no point is placed yet, then the least key must belong to a lower point. -/
theorem step_sound (hb : U+8 ≤ b) (hU1 : 1 ≤ U) (hK : σ.d σ.W ≤ K) (hW : #σ.W ≤ 7) {s : ℕ} (hs : s < #σ.W)
    (low : s = 0 → ∀ x ∈ σ.W, (∀ y ∈ σ.W, σ.key x ≤ σ.key y) → ¬σ.up x)
    {next : Next} (hnext : s + 1 < #σ.W → Sound σ K U b (s+1) next) :
    Sound σ K U b s (step (2^b-1) U (2^U) (level U b #σ.W s) next) := by
  rintro l c v u a E dl sl ups dn up T rfl ok h
  have hl7 : l.length ≤ 7 := by omega
  obtain ⟨x, hx, hx', least⟩ : ∃ x ∈ σ.W, x ∉ l ∧ ∀ y ∈ σ.W, y ∉ l → σ.key x ≤ σ.key y := by
    refine Sys.next_point ?_
    by_contra! hall
    have h1 := card_le_card (fun p hp => List.mem_toFinset.mpr (hall p hp) : σ.W ⊆ l.toFinset)
    rw [List.toFinset_card_of_nodup ok.nodup] at h1
    omega
  have near_le : ∀ y ∈ σ.W, y ∉ l → #(σ.near x) ≤ #(σ.near y) := fun y hy hy' => (Sys.key_le (least y hy hy')).1
  -- the missing sum contains the term of `{x}`
  have dW : #(σ.near x) ≤ K := by
    rw [← Sys.d_single]; exact (Sys.d_mono (singleton_subset_iff.mpr hx)).trans hK
  have big : 2^(U - #(σ.near x)) ≤ E := by
    by_cases hn : #(σ.near x) ≤ U
    · refine Nat.le_of_mul_le_mul_right (?_ : _ * 2^K ≤ _ * 2^K) (Nat.two_pow_pos K)
      rw [ok.hE]
      have h1 : σ.term K {x} ≤ σ.rest K l := by
        refine single_le_sum (f := σ.term K) (fun _ _ => Nat.zero_le _) ?_
        rw [mem_sdiff, mem_powerset, mem_powerset, singleton_subset_iff, singleton_subset_iff, List.mem_toFinset]
        exact ⟨hx, hx'⟩
      rw [Sys.term, ite_eq_left Sys.AC_single, Sys.d_single] at h1
      refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _ h1)
      rw [← pow_add, ← pow_add]; congr 1; omega
    · have h1 : 0 < E := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        have h2 : 0 < σ.rest K l := by
          refine lt_of_lt_of_le ?_ (single_le_sum (f := σ.term K) (fun _ _ => Nat.zero_le _) (a := {x}) ?_)
          · rw [Sys.term, ite_eq_left Sys.AC_single]; exact Nat.two_pow_pos _
          · rw [mem_sdiff, mem_powerset, mem_powerset, singleton_subset_iff, singleton_subset_iff, List.mem_toFinset]
            exact ⟨hx, hx'⟩
        have h3 := ok.hE
        rw [h0, zero_mul] at h3
        exact (Nat.mul_pos (Nat.two_pow_pos U) h2).ne h3
      rw [show U - #(σ.near x) = 0 by omega, pow_zero]; exact h1
  have E0 : E ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos _) big).ne'
  rw [step, force_eq, force_eq, force_eq] at h
  set lo := larger dl (larger (Nat.sub U (Nat.log2 E)) (pick (level U b #σ.W l.length).last
    (Nat.sub (Nat.sub U c) (Nat.log2 (Nat.gcd E (2^U)))) 0)) with hlodef
  have hlo : lo ≤ #(σ.near x) := by
    rw [hlodef, larger_eq, larger_eq]
    refine max_le (ok.last x hx hx').1 (max_le ?_ ?_)
    · have := log_le E0 big
      rw [Nat.sub_eq]; omega
    · rw [pick_eq]
      split_ifs with h1
      · have h2 : #σ.W - l.length = 1 := Nat.eq_of_beq_eq_true h1
        obtain ⟨h3, -⟩ := last_sum hK ok.nodup ok.mem (by omega) ok.core ok.ha ok.hE hx hx'
        have h4 := Nat.dvd_gcd h3 (pow_dvd_pow 2 (Nat.sub_le U (#(σ.near x) + c)))
        have h5 : 0 < Nat.gcd E (2^U) := Nat.gcd_pos_of_pos_right _ (Nat.two_pow_pos U)
        have := log_le h5.ne' (Nat.le_of_dvd h5 h4)
        rw [Nat.sub_eq, Nat.sub_eq]; omega
      · exact Nat.zero_le _
  have dl_lo : 1 ≤ lo := by
    refine ok.pos.trans ?_
    rw [hlodef, larger_eq]; exact le_max_left _ _
  set hi := top (2^b-1) U (level U b #σ.W l.length) u (Nat.sub v u) E U lo with hhidef
  obtain ⟨t1, t2⟩ := top_spec (2^b-1) (U := U) (level U b #σ.W l.length) u (Nat.sub v u) E U lo
  rw [← hhidef] at t1 t2
  rw [pick_eq, pick_eq] at h
  have hhi : #(σ.near x) < hi := by
    by_contra hge
    rw [not_lt] at hge
    rcases t2 with t2 | t2
    · rw [ite_eq_right (by rw [Nat.ble_eq]; omega)] at h
      split_ifs at h with h1
      rw [Nat.ble_eq, Nat.add_eq] at h1
      omega
    · refine t2 ?_
      have h1 := rest_le hK ok.nodup ok.mem (r := #σ.W - l.length) (d := hi) (by omega) ok.hE
        fun y hy hy' => hge.trans (near_le y hy hy')
      rw [← bound_eq (b := b) hb hl7 ok.nodup, ← ok.hv, ← ok.hu] at h1
      exact h1
  rw [ite_eq_right (by rw [Nat.ble_eq]; omega)] at h
  split_ifs at h with hc
  rw [Nat.ble_eq, Nat.add_eq] at hc
  rw [force_eq] at h
  change pick (every _ up) (pick (Nat.beq l.length 0) true (every _ dn)) false = true at h
  have elow : Nat.sub (Nat.sub (level U b #σ.W l.length).X 1) ups = code l (l.toFinset.filter fun y => ¬σ.up y) :=
    lows_eq ok.hups
  rw [elow, pick_eq, pick_eq] at h
  have relsub : σ.rel l x ⊆ l.toFinset := filter_subset _ _
  obtain ⟨h1, h2⟩ := gate h
  by_cases hu : σ.up x
  · rcases h2 with h2 | h
    · have h0 : l.length = 0 := Nat.eq_of_beq_eq_true h2
      have hl : l = [] := List.length_eq_zero_iff.mp h0
      exact low h0 x hx (fun y hy => least y hy (by simp [hl])) hu
    · have rl : ∀ y ∈ σ.rel l x, σ.lt y x := fun y hy => by
        obtain ⟨h1, h2⟩ := mem_filter.mp hy
        exact h2.resolve_right ((ok.order x hx hx' y (by simpa using h1)).1 hu)
      have hmem := ok.hdn (σ.rel l x) relsub fun q hq p hp hr =>
        mem_filter.mpr ⟨by simpa using hp, .inl (σ.trans _ _ _ hr (rl q hq))⟩
      have h := every_mem h _ hmem
      dsimp only at h
      rw [force_eq, force_eq, force_eq, force_eq, force_eq, ← decide_eq_true hu] at h
      refine branch ok hb hK hl7 hx hx' least hnext hlo hhi hc ?_ ?_ rfl rfl rfl (h.trans (decide_eq_true hu))
      · intro k _ h1
        rw [ok.hups, code_land] at h1
        obtain ⟨y, hy, h2, h3⟩ := ty_land h1
        obtain ⟨h3, h4⟩ := mem_inter.mp h3
        exact (σ.above y (ok.mem y hy) x hx (rl y h3) (mem_filter.mp h4).2).2 h2
      · intro k _ h1 h5
        rw [code_diff] at h1
        obtain ⟨y, hy, h2, h3⟩ := ty_land h1
        obtain ⟨h3, h4⟩ := mem_sdiff.mp h3
        refine h4 (mem_filter.mpr ⟨by simpa using hy, .inl ?_⟩)
        exact σ.across y (ok.mem y hy) x hx (mem_filter.mp h3).2 hu ⟨k, mem_inter.mpr ⟨h2, h5⟩⟩
  · have h := h1
    have rl : ∀ y ∈ σ.rel l x, σ.lt x y := fun y hy => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hy
      exact h2.resolve_left ((ok.order x hx hx' y (by simpa using h1)).2 hu)
    have hmem := ok.hup (σ.rel l x) relsub fun q hq p hp hr =>
      mem_filter.mpr ⟨by simpa using hp, .inr (σ.trans _ _ _ (rl q hq) hr)⟩
    have h := every_mem h _ hmem
    dsimp only at h
    rw [force_eq, force_eq, force_eq, force_eq, force_eq, ← decide_eq_false hu] at h
    refine branch ok hb hK hl7 hx hx' least hnext hlo hhi hc ?_ ?_ rfl rfl rfl h
    · intro k _ h1
      rw [code_land] at h1
      obtain ⟨y, hy, h2, h3⟩ := ty_land h1
      obtain ⟨h3, h4⟩ := mem_inter.mp h3
      exact (σ.below x hx y (ok.mem y hy) (rl y h3) (mem_filter.mp h4).2).2 h2
    · intro k _ h1 h5
      rw [ok.hups, code_diff] at h1
      obtain ⟨y, hy, h2, h3⟩ := ty_land h1
      obtain ⟨h3, h4⟩ := mem_sdiff.mp h3
      refine h4 (mem_filter.mpr ⟨by simpa using hy, .inr ?_⟩)
      exact σ.across x hx y (ok.mem y hy) hu (mem_filter.mp h3).2 ⟨k, mem_inter.mpr ⟨h5, h2⟩⟩

/-! ## The whole search -/

lemma forceList_eq {β : Type} : ∀ (L : List (ℕ × ℕ)) (f : List (ℕ × ℕ) → β), forceList L f = f L
  | [], _ => rfl
  | p :: L, f => by
    change CliqueMore.force p.1 (fun x => CliqueMore.force p.2 fun y => forceList L fun l => f ((x, y) :: l)) = _
    rw [force_eq, force_eq, forceList_eq L]

lemma forceLevel_eq {β : Type} (w s : ℕ) (f : Level → β) : forceLevel (level U b w s) f = f (level U b w s) := by
  rw [forceLevel, force_eq, force_eq, force_eq, forceList_eq, force_eq, pick_eq, pick_eq, pick_eq, pick_eq, pick_eq]
  have e : level U b w s = ⟨(level U b w s).X, (level U b w s).shift, (level U b w s).ones, (level U b w s).caps,
    (level U b w s).cap, (level U b w s).first, (level U b w s).last, (level U b w s).quick⟩ := rfl
  conv_rhs => rw [e]
  have h2 : (level U b w s).last = true → (level U b w s).quick = false := fun h => by
    have h1 : w - s = 1 := Nat.eq_of_beq_eq_true h
    change Nat.beq (w-s) 2 = false
    rw [h1]; rfl
  cases h3 : (level U b w s).first <;> cases h4 : (level U b w s).last <;> cases h5 : (level U b w s).quick <;>
    first | rfl | exact absurd (h2 h4) (by rw [h5]; exact Bool.noConfusion)

theorem build_sound (hb : U+8 ≤ b) (hU1 : 1 ≤ U) (hK : σ.d σ.W ≤ K) (hW : #σ.W ≤ 7) (h0 : 0 < #σ.W)
    (low : ∀ x ∈ σ.W, (∀ y ∈ σ.W, σ.key x ≤ σ.key y) → ¬σ.up x) :
    ∀ (s : ℕ) (f : Next), s ≤ #σ.W → (s < #σ.W → Sound σ K U b s f) →
      Sound σ K U b 0 (build (2^b-1) U (2^U) b #σ.W s f)
  | 0, _, _, h => h h0
  | s+1, f, hs, h => by
    change Sound σ K U b 0 (forceLevel (level U b #σ.W s) fun L => build (2^b-1) U (2^U) b #σ.W s (step (2^b-1) U (2^U) L f))
    rw [forceLevel_eq]
    exact build_sound hb hU1 hK hW h0 low s _ (by omega) fun _ => step_sound hb hU1 hK hW hs (fun _ => low) h

/-- The search is right if the least key belongs to a lower point. -/
lemma search_low (hb : U+8 ≤ b) (hU1 : 1 ≤ U) (hK : σ.d σ.W ≤ K) (hW : #σ.W ≤ 7) (h0 : 0 < #σ.W)
    (low : ∀ x ∈ σ.W, (∀ y ∈ σ.W, σ.key x ≤ σ.key y) → ¬σ.up x) {t : ℕ}
    (ht : t * 2^K = 2^U * ∑ S ∈ σ.W.powerset, σ.term K S) (h : search U b #σ.W t = true) : False := by
  rw [search, force_eq, force_eq, force_eq] at h
  have empty : ∀ S ⊆ ([] : List α).toFinset, S = ∅ := fun S hS => subset_empty.mp hS
  have mem : ∀ {r : α → α → Prop}, Family b r ([] : List α) [(0, 2^b-1)] := by
    intro r S hS _
    rw [empty S hS]
    have h1 : dmask b ([] : List α) ∅ = 2^b-1 := by
      rw [dmask, mask, pk_nil, ite_eq_left (disjoint_empty_left _)]
    rw [h1]; exact List.mem_singleton.mpr rfl
  refine build_sound hb hU1 hK hW h0 low #σ.W _ le_rfl (fun h => absurd h (lt_irrefl _)) ([] : List α) 0 (2^U) 1 1
    (t - 2^U) 1 0 0 _ _ _ rfl ?_ h
  refine ⟨List.nodup_nil, by simp, ?_, Nat.zero_le _, ?_, ?_, ?_, ?_, le_rfl, ?_, by simp, rfl, mem, mem, ?_⟩
  · rw [List.toFinset_nil, Sys.reach_empty, card_empty]
  · rw [vnum, pk_nil, ite_eq_left Sys.AC_empty, Sys.d_empty, Nat.sub_zero]
  · rw [unum, pk_nil, ite_eq_left Sys.AC_empty]
  · rw [List.toFinset_nil, powerset_empty]
    exact (card_filter_le _ _).trans (card_singleton _).le
  · have h1 : σ.term K ∅ = 2^K := by rw [Sys.term, ite_eq_left Sys.AC_empty, Sys.d_empty, Nat.sub_zero]
    have h2 := sum_sdiff (f := σ.term K) (s₁ := ([] : List α).toFinset.powerset) (s₂ := σ.W.powerset)
      (powerset_mono.mpr (empty_subset _))
    rw [Nat.sub_mul, ht, ← h2, Sys.rest, List.toFinset_nil, powerset_empty, sum_singleton, h1, mul_add,
      Nat.add_sub_cancel]
  · intro y hy _
    exact ⟨Sys.near_pos hy, fun _ => Nat.zero_le _⟩
  · rw [List.toFinset_nil, Sys.reach_empty]; rfl

lemma term_dual (S : Finset α) : σ.dual.term K S = σ.term K S := by
  have h : σ.dual.AC S ↔ σ.AC S := ⟨fun h p hp q hq => h q hq p hp, fun h p hp q hq => h q hq p hp⟩
  rw [Sys.term, Sys.term]
  simp only [h]
  rfl

/-- If the search gives `true`, there is no system with `w` points and the sum `t·2^(-U)`. -/
theorem search_sound {w t : ℕ} (hb : U+8 ≤ b) (hU1 : 1 ≤ U) (hK : σ.d σ.W ≤ K) (hW : #σ.W = w) (h0 : 0 < w)
    (h7 : w ≤ 7) (ht : t * 2^K = 2^U * ∑ S ∈ σ.W.powerset, σ.term K S) (h : search U b w t = true) : False := by
  subst hW
  by_cases low : ∀ x ∈ σ.W, (∀ y ∈ σ.W, σ.key x ≤ σ.key y) → ¬σ.up x
  · exact search_low hb hU1 hK h7 h0 low ht h
  · push Not at low
    obtain ⟨x, hx, least, hu⟩ := low
    refine search_low (σ := σ.dual) hb hU1 hK h7 h0 ?_ ?_ h
    · intro y hy least' hy'
      have h1 := Sys.key_le (least y hy)
      have h2 : #(σ.near y) ≤ #(σ.near x) := (Sys.key_le (least' x hx)).1
      have h3 := (h1.2 (le_antisymm h2 h1.1)).1
      have hy' : ¬σ.up y := hy'
      simp [Sys.side, hu, hy'] at h3
    · simp only [term_dual]; exact ht

end CliqueTopology.Search
