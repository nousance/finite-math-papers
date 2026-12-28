module

public import Review.CliqueTopologyProof.SearchOk

@[expose] public section

/-! # The search is right

If `search U b w t` is `true`, then no system with `w` points has the sum `t·2^(-U)`. -/

noncomputable section
namespace CliqueTopology.Search

open Finset
open CliqueMore (force_eq)
open scoped Classical

variable {α κ : Type*} {σ : Sys α κ} {K U b : ℕ} {l : List α} {x : α}
  {c v u a E dl sl ups : ℕ} {dn up : List (ℕ × ℕ)} {T : List (ℕ × ℕ × ℕ)}

/-- For two missing points: when one of them is placed, the sum of the last one is a sum of few powers
of two that do not differ much. -/
lemma last_sum {K U c a E : ℕ} (hK : σ.d σ.W ≤ K) (h : l.Nodup) (hl : ∀ p ∈ l, p ∈ σ.W) (hW : #σ.W = l.length + 1)
    (core : #(σ.reach l.toFinset) ≤ c) (ha : #(l.toFinset.powerset.filter σ.AC) ≤ a)
    (hE : E * 2^K = 2^U * σ.rest K l) (hx : x ∈ σ.W) (hx' : x ∉ l) :
    2^(U - (#(σ.near x) + c)) ∣ E ∧ E ≤ a * 2^c * 2^(U - (#(σ.near x) + c)) := by
  have hall : ∀ S ⊆ l.toFinset, #(σ.near x) ≤ σ.d (insert x S) ∧ σ.d (insert x S) ≤ #(σ.near x) + c ∧
      σ.d (insert x S) ≤ K := by
    intro S hS
    refine ⟨?_, ?_, (Sys.d_mono (insert_subset hx fun p hp => hl p (by simpa using hS hp))).trans hK⟩
    · rw [← Sys.d_single]; exact Sys.d_mono (singleton_subset_iff.mpr (mem_insert_self _ _))
    · rw [Sys.d, Sys.reach_insert]
      exact (card_union_le _ _).trans (Nat.add_le_add_left ((card_le_card (Sys.reach_mono hS)).trans core) _)
  have full : (x :: l).toFinset = σ.W := by
    refine eq_of_subset_of_card_le (fun p hp => ?_) ?_
    · rcases List.mem_cons.mp (List.mem_toFinset.mp hp) with rfl | hp
      · exact hx
      · exact hl p hp
    · rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hx', h⟩), hW, List.length_cons]
  have e : σ.rest K l = ∑ S ∈ l.toFinset.powerset, σ.term K (insert x S) := by
    rw [Sys.rest_cons hl hx hx', Sys.rest, full, sdiff_self, bot_eq_empty, sum_empty, add_zero]
  rw [e] at hE
  constructor
  · by_cases hc : #(σ.near x) + c ≤ U
    · have h1 : 2^(U - (#(σ.near x) + c)) * 2^K ∣ E * 2^K := by
        rw [hE, mul_sum]
        refine dvd_sum fun S hS => ?_
        obtain ⟨h1, h2, h3⟩ := hall S (mem_powerset.mp hS)
        rw [Sys.term]
        split_ifs
        · rw [← pow_add, ← pow_add]; exact pow_dvd_pow 2 (by omega)
        · exact dvd_zero _
      exact Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos K) h1
    · rw [show U - (#(σ.near x) + c) = 0 by omega, pow_zero]; exact one_dvd _
  · refine Nat.le_of_mul_le_mul_right (?_ : _ * 2^K ≤ _ * 2^K) (Nat.two_pow_pos K)
    rw [hE, mul_sum]
    have h1 : ∑ S ∈ l.toFinset.powerset, 2^U * σ.term K (insert x S) ≤
        ∑ S ∈ l.toFinset.powerset.filter σ.AC, 2^(c + (U - (#(σ.near x) + c)) + K) := by
      rw [sum_filter]
      refine sum_le_sum fun S hS => ?_
      obtain ⟨h1, h2, h3⟩ := hall S (mem_powerset.mp hS)
      rw [Sys.term]
      split_ifs with h4 h5 h5
      · rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      · exact absurd (Sys.AC_mono (subset_insert _ _) h4) h5
      · rw [mul_zero]; exact Nat.zero_le _
      · rw [mul_zero]
    refine h1.trans ?_
    rw [sum_const, smul_eq_mul, pow_add, pow_add, mul_assoc a, mul_assoc a]
    exact Nat.mul_le_mul_right _ ha

/-- The state after a new point. -/
lemma Ok.cons (ok : Ok σ K U b l c v u a E dl sl ups dn up T) (hK : σ.d σ.W ≤ K)
    (hx : x ∈ σ.W) (hx' : x ∉ l) (least : ∀ y ∈ σ.W, y ∉ l → σ.key x ≤ σ.key y) {f d ups' a' E' : ℕ}
    (hf : f = #(σ.near x \ σ.reach l.toFinset)) (hU : c + f ≤ U) {T' : List (ℕ × ℕ × ℕ)}
    (hT : Kinds σ b (x :: l) T' (σ.reach l.toFinset)) (hd : d = #(σ.near x))
    (hups' : ups' = pick (decide (σ.up x)) (Nat.add ups (2^l.length)) ups) (ha' : a' = a + newCount σ l x)
    (hE' : E' = E - newSum σ U l x) :
    Ok σ K U b (x :: l) (c + f) (Nat.add v (Nat.shiftLeft (vnew σ U b l x) (b*2^l.length)))
      (Nat.add u (Nat.shiftLeft (unew σ b l x) (b*2^l.length))) a' E' d (pick (decide (σ.up x)) 1 0) ups'
      (pick (decide (σ.up x))
        (growSome (2^l.length) (b*2^l.length) (fun R => Nat.beq (Nat.land R (code l (σ.rel l x))) (code l (σ.rel l x))) dn)
        (growAll (2^l.length) (b*2^l.length) (fun R => Nat.beq (Nat.land R (code l (σ.rel l x))) 0) dn))
      (pick (decide (σ.up x))
        (growAll (2^l.length) (b*2^l.length) (fun R => Nat.beq (Nat.land R (code l (σ.rel l x))) 0) up)
        (growSome (2^l.length) (b*2^l.length) (fun R => Nat.beq (Nat.land R (code l (σ.rel l x))) (code l (σ.rel l x))) up))
      (pick (Nat.beq f 0) T' ((2^l.length, f, Nat.mul (2^b-1) (fields b (fun _ => 1) l.length 0)) :: T')) := by
  have hUc : #(σ.reach l.toFinset) + #(σ.near x \ σ.reach l.toFinset) ≤ U := by have := ok.core; omega
  have hr : σ.reach (x :: l).toFinset = (σ.near x \ σ.reach l.toFinset) ∪ σ.reach l.toFinset := by
    rw [List.toFinset_cons, Sys.reach_insert, sdiff_union_self_eq_union]
  have sideval : pick (decide (σ.up x)) 1 0 = σ.side x := by
    rw [pick_eq, Sys.side]; simp
  have upr : σ.up x → ∀ y ∈ σ.rel l x, σ.lt y x := fun hu y hy => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hy
    exact h2.resolve_right ((ok.order x hx hx' y (by simpa using h1)).1 hu)
  have lor : ¬σ.up x → ∀ y ∈ σ.rel l x, σ.lt x y := fun hu y hy => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hy
    exact h2.resolve_left ((ok.order x hx hx' y (by simpa using h1)).2 hu)
  have relsub : σ.rel l x ⊆ l.toFinset := filter_subset _ _
  refine ⟨List.nodup_cons.mpr ⟨hx', ok.nodup⟩, ?_, ?_, hU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hx
    · exact ok.mem p hp
  · rw [hr, card_union_of_disjoint sdiff_disjoint, hf]
    have := ok.core; omega
  · rw [vnum_cons, ok.hv]
  · rw [unum_cons, ok.hu]
  · rw [count_cons hx', ha']; exact Nat.add_le_add_right ok.ha _
  · have h := missing_cons hK ok.mem hx hx' hUc ok.hE
    rw [hE', Nat.sub_mul, h, Nat.add_sub_cancel_left]
  · rw [hd]; exact Sys.near_pos hx
  · intro y hy hy'
    have hy1 : y ∉ l := fun h => hy' (List.mem_cons_of_mem _ h)
    obtain ⟨h1, h2⟩ := Sys.key_le (least y hy hy1)
    rw [hd, sideval]
    exact ⟨h1, fun e => (h2 e).1⟩
  · intro y hy hy' z hz
    have hy1 : y ∉ l := fun h => hy' (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Sys.no_rel hy hx (least y hy hy1)
    · exact ok.order y hy hy1 z hz
  · rw [hups', ok.hups, pick_eq, code, code_congr (S := (x :: l).toFinset.filter σ.up) (S' := l.toFinset.filter σ.up)]
    · by_cases hu : σ.up x <;> simp [hu]
    · intro p hp; simp [hp]
  · by_cases hu : σ.up x
    · rw [decide_eq_true hu]; exact family_some hx' ok.hdn relsub (upr hu)
    · rw [decide_eq_false hu]; exact family_all hx' ok.hdn (lor hu)
  · by_cases hu : σ.up x
    · rw [decide_eq_true hu]; exact family_all hx' ok.hup (upr hu)
    · rw [decide_eq_false hu]; exact family_some hx' ok.hup relsub (lor hu)
  · rw [hr, pick_eq]
    split_ifs with h0
    · have h1 : σ.near x \ σ.reach l.toFinset = ∅ := card_eq_zero.mp (by rw [← hf]; simpa using h0)
      rw [h1, empty_union]; exact hT
    · have h1 : (σ.near x \ σ.reach l.toFinset).Nonempty := card_pos.mp (by
        rw [← hf]; exact Nat.pos_of_ne_zero (by simpa using h0))
      refine hT.cons sdiff_disjoint h1 hf.symm fun c hc => ?_
      obtain ⟨h2, h3⟩ := mem_sdiff.mp hc
      constructor
      · have : ty σ l c = 0 := code_zero.mpr fun p hp hp' => h3 (mem_reach.mpr ⟨p, by simpa using hp, (mem_filter.mp hp').2⟩)
        rw [ty_cons, this, ite_eq_left h2, zero_add]
      · rw [hole_in h2, hole, mask, fields_eq b _ l ok.nodup]
        refine (pk_mul _).trans (pk_congr fun S hS => ?_)
        rw [mul_one, ite_eq_left fun h => h3 (Sys.reach_mono hS h)]

/-- The search from a list with `s` points on is right. -/
def Sound (σ : Sys α κ) (K U b s : ℕ) (f : Next) : Prop :=
  ∀ (l : List α) (c v u a E dl sl ups : ℕ) (dn up : List (ℕ × ℕ)) (T : List (ℕ × ℕ × ℕ)), l.length = s →
    Ok σ K U b l c v u a E dl sl ups dn up T → f c v u a E dl sl ups dn up T = true → False

/-- The test for the true number of fresh core points. -/
theorem value_sound (ok : Ok σ K U b l c v u a E dl sl ups dn up T) (hb : U+8 ≤ b) (hK : σ.d σ.W ≤ K)
    (hl7 : l.length ≤ 7) (hx : x ∈ σ.W) (hx' : x ∉ l) (least : ∀ y ∈ σ.W, y ∉ l → σ.key x ≤ σ.key y)
    {next : Next} (hnext : l.length + 1 < #σ.W → Sound σ K U b (l.length+1) next) {m vx : ℕ} {T' : List (ℕ × ℕ × ℕ)}
    (hU : c + #(σ.near x \ σ.reach l.toFinset) ≤ U)
    (good : Good σ U b l x (σ.rel l x) (σ.reach l.toFinset) m vx T')
    (h : value (2^b-1) (2^U) (level U b #σ.W l.length) next c v u a E dl sl ups dn up (decide (σ.up x))
      (code l (σ.rel l x)) (unew σ b l x) (newCount σ l x) m vx T' (Nat.mod vx (2^b-1))
      #(σ.near x \ σ.reach l.toFinset) = true) : False := by
  have hUc : #(σ.reach l.toFinset) + #(σ.near x \ σ.reach l.toFinset) ≤ U := by have := ok.core; omega
  have hl : l.length < #σ.W := by
    rw [← List.toFinset_card_of_nodup ok.nodup]
    exact card_lt_card ⟨fun p hp => ok.mem p (by simpa using hp), fun h => hx' (by simpa using h hx)⟩
  have hd : m + #(σ.near x \ σ.reach l.toFinset) = #(σ.near x) := by
    rw [good.hm, card_inter_add_card_sdiff]
  have sideval : pick (decide (σ.up x)) 1 0 = σ.side x := by
    rw [pick_eq, Sys.side]; simp
  have tie : (pick (Nat.ble (Nat.add m #(σ.near x \ σ.reach l.toFinset)) dl)
      (Nat.ble sl (pick (decide (σ.up x)) 1 0)) true) = true := by
    obtain ⟨h1, h2⟩ := ok.last x hx hx'
    rw [Nat.add_eq, hd, sideval, pick_eq]
    split_ifs with h3
    · rw [Nat.ble_eq] at h3 ⊢
      exact h2 (le_antisymm h3 h1)
    · rfl
  have miss := missing_cons hK ok.mem hx hx' hUc ok.hE
  have e1 : Nat.shiftRight (Nat.mod vx (2^b-1)) #(σ.near x \ σ.reach l.toFinset) = newSum σ U l x := by
    rw [good.hv]; exact sum_new hb ok.nodup hl7 hUc
  have e2 : Nat.shiftRight vx #(σ.near x \ σ.reach l.toFinset) = vnew σ U b l x := by
    rw [good.hv]; exact shift_new hUc
  have e3 := size_new hb ok.nodup ok.mem hx hx'
  rw [value, force_eq, e1, e2] at h
  by_cases r1 : #σ.W = l.length + 1
  · have full : (x :: l).toFinset = σ.W := by
      refine eq_of_subset_of_card_le (fun p hp => ?_) ?_
      · rcases List.mem_cons.mp (List.mem_toFinset.mp hp) with rfl | hp
        · exact hx
        · exact ok.mem p hp
      · rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hx', ok.nodup⟩), r1, List.length_cons]
    have hlast : (level U b #σ.W l.length).last = true := by
      change Nat.beq (#σ.W - l.length) 1 = true
      rw [r1, Nat.add_sub_cancel_left]; rfl
    rw [Sys.rest, full, sdiff_self, bot_eq_empty, sum_empty, mul_zero, add_zero] at miss
    have e := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos K) miss
    rw [hlast, pick_true, tie, pick_true, force_eq, ← e, Nat.beq_refl, pick_true] at h
    change pick (Nat.beq (Nat.land (Nat.sub (vnew σ U b l x) (unew σ b l x))
      (fields b (fun k => 2^(U-(k+1))-1) l.length 0)) (Nat.sub (vnew σ U b l x) (unew σ b l x))) false true = true at h
    rw [e3, Nat.beq_refl] at h
    exact Bool.false_ne_true h
  · have r2 : l.length + 1 < #σ.W := by omega
    have hlast : (level U b #σ.W l.length).last = false := by
      change Nat.beq (#σ.W - l.length) 1 = false
      rw [Bool.eq_false_iff]; intro h; rw [Nat.beq_eq] at h; omega
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ σ.W, y ∉ x :: l := by
      by_contra! hall
      have := card_le_card (fun p hp => List.mem_toFinset.mpr (hall p hp) : σ.W ⊆ (x :: l).toFinset)
      rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hx', ok.nodup⟩), List.length_cons] at this
      omega
    have pos : 0 < σ.rest K (x :: l) := by
      refine lt_of_lt_of_le ?_ (single_le_sum (f := σ.term K) (fun _ _ => Nat.zero_le _) (a := {y}) ?_)
      · rw [Sys.term, ite_eq_left Sys.AC_single]; exact Nat.two_pow_pos _
      · rw [mem_sdiff, mem_powerset, mem_powerset, singleton_subset_iff, singleton_subset_iff, List.mem_toFinset]
        exact ⟨hy, hy'⟩
    have lt : newSum σ U l x < E := by
      refine Nat.lt_of_mul_lt_mul_right (a := 2^K) ?_
      rw [miss]
      have := Nat.mul_pos (Nat.two_pow_pos U) pos
      omega
    have hle : Nat.ble E (newSum σ U l x) = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq] at h; omega
    rw [hlast, pick_false, hle, pick_false, force_eq, force_eq, force_eq] at h
    have ok' := ok.cons hK hx hx' least rfl hU good.kinds hd rfl rfl rfl
    have quick : (pick (level U b #σ.W l.length).quick (Nat.ble (Nat.sub E (newSum σ U l x))
        (Nat.mul (Nat.mul (Nat.add a (newCount σ l x)) (Nat.pow 2 (Nat.add c #(σ.near x \ σ.reach l.toFinset))))
          (Nat.gcd (Nat.sub E (newSum σ U l x)) (2^U)))) true) = true := by
      rw [pick_eq]
      split_ifs with hq
      · have hq' : #σ.W - l.length = 2 := Nat.eq_of_beq_eq_true hq
        obtain ⟨h1, h2⟩ := last_sum (x := y) hK ok'.nodup ok'.mem (by rw [List.length_cons]; omega) ok'.core ok'.ha
          ok'.hE hy hy'
        rw [Nat.ble_eq]
        refine h2.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd ?_ (Nat.dvd_gcd h1 (pow_dvd_pow 2 (Nat.sub_le _ _)))))
        exact Nat.gcd_pos_of_pos_right _ (Nat.two_pow_pos U)
      · rfl
    rw [quick, pick_true, tie, pick_true, force_eq, force_eq] at h
    change pick (Nat.beq (Nat.land (Nat.sub (vnew σ U b l x) (unew σ b l x))
      (fields b (fun k => 2^(U-(k+1))-1) l.length 0)) (Nat.sub (vnew σ U b l x) (unew σ b l x))) _ true = true at h
    rw [e3, Nat.beq_refl, pick_true, force_eq, force_eq, force_eq, force_eq] at h
    exact hnext r2 (x :: l) _ _ _ _ _ _ _ _ _ _ _ rfl ok' h

end CliqueTopology.Search
