module

public import Review.CliqueTopologyProof.WalkGraph

@[expose] public section

/-! # One step of the walk through the graphs

The walk tries all neighbourhoods of the new point. If the result is `true`, then the test at the end was
`true` for the neighbourhood of the given point `x`. -/

noncomputable section
namespace CliqueTopology.Walk

open Finset CliqueTopology.Search
open CliqueMore (force_eq)
open scoped Classical

variable {V : Type*} {H : SimpleGraph V} {C S Q D : Finset V} {l : List V} {x y c : V} {n b : ℕ}

/-- The degree of a placed point in the graph on the core and the placed points. -/
def pdeg (H : SimpleGraph V) (C : Finset V) (l : List V) (y : V) : ℕ := #((sys H C).near y) + #(nb H l y)

lemma nb_cons : nb H (x :: l) y = if H.Adj y x then insert x (nb H l y) else nb H l y := by
  rw [nb, List.toFinset_cons, filter_insert]
  rfl

lemma not_nb (hx : x ∉ l) : x ∉ nb H l y := fun h => hx (by simpa using nb_sub h)

lemma nb_card (hx : x ∉ l) : #(nb H (x :: l) y) = #(nb H l y) + if H.Adj y x then 1 else 0 := by
  rw [nb_cons]
  split_ifs
  · rw [card_insert_of_notMem (not_nb hx)]
  · rfl

lemma dmask_out (hx : x ∉ l) (hS : S ⊆ l.toFinset) : dmask b (x :: l) S = wide (b*2^l.length) (dmask b l S) :=
  (set_out (hS.trans (by rw [List.toFinset_cons]; exact subset_insert _ _)) fun h => hx (by simpa using hS h)).2.2

lemma dmask_in (hx : x ∉ l) (hS : S ⊆ l.toFinset) : dmask b (x :: l) (insert x S) = dmask b l S := by
  have hx' : x ∉ S := fun h => hx (by simpa using hS h)
  have h := (set_in (b := b) (S := insert x S) hx (by rw [List.toFinset_cons]; exact insert_subset_insert _ hS)
    (mem_insert_self _ _)).2.2
  rwa [erase_insert hx'] at h

/-! ## Kinds of core points -/

/-- The list describes a division of a set of core points into groups with the same neighbours. -/
def Kinds (H : SimpleGraph V) (b : ℕ) (l : List V) : List (ℕ × ℕ × ℕ) → Finset V → Prop
  | [], Z => Z = ∅
  | e :: T, Z => ∃ Z₀ ⊆ Z, ∃ Y ⊆ l.toFinset, Z₀.Nonempty ∧ #Z₀ = e.2.1 ∧ (∀ c ∈ Z₀, nb H l c = Y) ∧
      e.1 = #Y ∧ e.2.2 = dmask b l Y ∧ Kinds H b l T (Z \ Z₀)

variable {T : List (ℕ × ℕ × ℕ)} {Z Z₀ Y Dec : Finset V}

lemma Kinds.cons (h : Kinds H b l T Z) (dis : Disjoint Z₀ Z) (hY : Y ⊆ l.toFinset) (ne : Z₀.Nonempty) {A k m : ℕ}
    (hk : #Z₀ = k) (he : ∀ c ∈ Z₀, nb H l c = Y) (hA : A = #Y) (hm : m = dmask b l Y) :
    Kinds H b l ((A, k, m) :: T) (Z₀ ∪ Z) :=
  ⟨Z₀, subset_union_left, Y, hY, ne, hk, he, hA, hm, by rwa [union_sdiff_cancel_left dis]⟩

/-- What a group gives in the new list of kinds. -/
lemma kinds_step (hx : x ∉ l) (h : Kinds H b (x :: l) T Dec) (dis : Disjoint Z₀ Dec) (hC : Z₀ ⊆ C)
    (hY : Y ⊆ l.toFinset) (ne : Z₀.Nonempty) {k m : ℕ} (hk : #Z₀ = k) (he : ∀ c ∈ Z₀, nb H l c = Y)
    (hm : m = dmask b l Y) :
    (#((sys H C).near x ∩ Z₀) = k → Kinds H b (x :: l) ((#Y + 1, k, m) :: T) (Z₀ ∪ Dec)) ∧
    (#((sys H C).near x ∩ Z₀) = 0 → Kinds H b (x :: l) ((#Y, k, wide (b*2^l.length) m) :: T) (Z₀ ∪ Dec)) ∧
    (#((sys H C).near x ∩ Z₀) ≠ 0 → #((sys H C).near x ∩ Z₀) < k → Kinds H b (x :: l)
      ((#Y + 1, #((sys H C).near x ∩ Z₀), m) :: (#Y, k - #((sys H C).near x ∩ Z₀), wide (b*2^l.length) m) :: T)
      (Z₀ ∪ Dec)) := by
  have hxY : x ∉ Y := fun h => hx (by simpa using hY h)
  have inn : ∀ c ∈ (sys H C).near x ∩ Z₀, nb H (x :: l) c = insert x Y := by
    intro c hc
    obtain ⟨h1, h2⟩ := mem_inter.mp hc
    rw [nb_cons, ite_eq_left (mem_near.mp h1).2.symm, he c h2]
  have out : ∀ c ∈ Z₀ \ (sys H C).near x, nb H (x :: l) c = Y := by
    intro c hc
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hc
    rw [nb_cons, ite_eq_right fun h => h2 (mem_near.mpr ⟨hC h1, h.symm⟩), he c h1]
  have cards : #((sys H C).near x ∩ Z₀) + #(Z₀ \ (sys H C).near x) = k := by
    rw [inter_comm, card_inter_add_card_sdiff, hk]
  have sub1 : insert x Y ⊆ (x :: l).toFinset := by rw [List.toFinset_cons]; exact insert_subset_insert _ hY
  have sub2 : Y ⊆ (x :: l).toFinset := (subset_insert _ _).trans sub1
  have c1 : #Y + 1 = #(insert x Y) := (card_insert_of_notMem hxY).symm
  have m1 : m = dmask b (x :: l) (insert x Y) := by rw [dmask_in hx hY, hm]
  have m2 : wide (b*2^l.length) m = dmask b (x :: l) Y := by rw [dmask_out hx hY, hm]
  refine ⟨fun e => ?_, fun e => ?_, fun e lt => ?_⟩
  · have : (sys H C).near x ∩ Z₀ = Z₀ := eq_of_subset_of_card_le inter_subset_right (by omega)
    rw [this] at inn
    exact h.cons dis sub1 ne hk inn c1 m1
  · have : Z₀ \ (sys H C).near x = Z₀ := eq_of_subset_of_card_le sdiff_subset (by omega)
    rw [this] at out
    exact h.cons dis sub2 ne hk out rfl m2
  · have ne' : (Z₀ \ (sys H C).near x).Nonempty := card_pos.mp (by omega)
    have h1 := h.cons (disjoint_of_subset_left sdiff_subset dis) sub2 ne'
      (k := k - #((sys H C).near x ∩ Z₀)) (by omega) out rfl m2
    have h2 := h1.cons (Z₀ := (sys H C).near x ∩ Z₀) (by
      rw [disjoint_union_right]
      exact ⟨disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1,
        disjoint_of_subset_left inter_subset_right dis⟩) sub1 (card_pos.mp (Nat.pos_of_ne_zero e)) rfl inn c1 m1
    have e2 : (sys H C).near x ∩ Z₀ ∪ Z₀ \ (sys H C).near x = Z₀ := by rw [inter_comm, union_comm, sdiff_union_inter]
    rwa [← union_assoc, e2] at h2

/-! ## The walk -/

/-- The new point: it has the largest degree, and enough cliques are left. -/
structure New (H : SimpleGraph V) (C : Finset V) (n b need : ℕ) (l : List V) (x : V) : Prop where
  width : n+8 ≤ b
  nodup : l.Nodup
  short : l.length ≤ 7
  notin : x ∉ l
  room : #((sys H C).reach l.toFinset) + #((sys H C).near x \ (sys H C).reach l.toFinset) + (l.length + 1) ≤ n
  pos : 1 ≤ pdeg H C l x
  core : ∀ c ∈ C, #(nb H (x :: l) c) ≤ pdeg H C l x
  old : ∀ y ∈ l, pdeg H C (x :: l) y ≤ pdeg H C l x
  enough : need ≤ added H C n l x

/-- The state of the walk when the core points in `Dec` are decided. -/
structure Good (H : SimpleGraph V) (C : Finset V) (n b : ℕ) (l : List V) (x : V) (Dec : Finset V) (m lo vx : ℕ)
    (T : List (ℕ × ℕ × ℕ)) : Prop where
  sub : Dec ⊆ (sys H C).reach l.toFinset
  hm : m = #(nb H l x) + #((sys H C).near x ∩ Dec)
  hlo : lo ≤ pdeg H C l x
  hv : vx = part H C n b l (nb H l x) ((sys H C).near x ∩ Dec)
  kinds : Kinds H b (x :: l) T Dec

variable {need m lo vx : ℕ} {P : List (ℕ × ℕ)}

/-- One kind. -/
lemma kind_group (new : New H C n b need l x) {k M A : ℕ} (good : Good H C n b l x Dec m lo vx T)
    (sub : Z₀ ⊆ (sys H C).reach l.toFinset) (dis : Disjoint Z₀ Dec) (hY : Y ⊆ l.toFinset) (ne : Z₀.Nonempty)
    (hk : #Z₀ = k) (he : ∀ c ∈ Z₀, nb H l c = Y) (hA : A = #Y) (hM : M = dmask b l Y) {ih : Part}
    (next : ∀ m' lo' vx' T', Good H C n b l x (Z₀ ∪ Dec) m' lo' vx' T' → ih m' lo' vx' P T' = true → False) :
    ∀ (r j m' vx' : ℕ) (D : Finset V), j + r = k → D ⊆ (sys H C).near x ∩ Z₀ → #D = j → m' = m + j →
      vx' = part H C n b l (nb H l x) ((sys H C).near x ∩ Dec ∪ D) →
      (Nat.rec (fun _ m vx => ih m (larger lo (Nat.succ A)) vx P ((Nat.succ A, k, M) :: T))
      (fun _ rest j m vx =>
        pick (pick (Nat.beq j 0) (ih m (larger lo A) vx P ((A, k, wide (b*2^l.length) M) :: T))
            (ih m (larger lo (Nat.succ A)) vx P ((Nat.succ A, j, M) :: (A, Nat.sub k j, wide (b*2^l.length) M) :: T)))
          (CliqueMore.force (Nat.sub vx (Nat.shiftRight (Nat.land vx M) 1)) fun vx' =>
            pick (Nat.ble need (Nat.mod vx' (2^b-1))) (CliqueMore.force (Nat.succ m) fun m' => rest (Nat.succ j) m' vx') true)
          false) r : ℕ → ℕ → ℕ → Bool) j m' vx' = true → False := by
  subst hA
  have hC : Z₀ ⊆ C := sub.trans reach_core
  have hU : #((sys H C).reach l.toFinset) ≤ n := by have := new.room; omega
  have hI := card_le_card (inter_subset_right (s₁ := (sys H C).near x) (s₂ := Z₀))
  have done : ∀ {m' vx' : ℕ} {D : Finset V}, D ⊆ (sys H C).near x ∩ Z₀ → #D = #((sys H C).near x ∩ Z₀) →
      m' = m + #D → vx' = part H C n b l (nb H l x) ((sys H C).near x ∩ Dec ∪ D) →
      m' = #(nb H l x) + #((sys H C).near x ∩ (Z₀ ∪ Dec)) ∧
        vx' = part H C n b l (nb H l x) ((sys H C).near x ∩ (Z₀ ∪ Dec)) := by
    intro m' vx' D hD e hm' hv'
    obtain rfl := eq_of_subset_of_card_le hD e.ge
    have e2 : (sys H C).near x ∩ (Z₀ ∪ Dec) = (sys H C).near x ∩ Dec ∪ (sys H C).near x ∩ Z₀ := by
      rw [inter_union_distrib_left, union_comm]
    rw [e2]
    refine ⟨?_, hv'⟩
    rw [card_union_of_disjoint, hm', good.hm, add_assoc]
    exact disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right dis.symm)
  have gsub : Z₀ ∪ Dec ⊆ (sys H C).reach l.toFinset := union_subset sub good.sub
  -- the degrees of the core points
  have low₀ : larger lo #Y ≤ pdeg H C l x := by
    rw [larger_eq]
    refine max_le good.hlo ?_
    obtain ⟨c, hc⟩ := ne
    have := new.core c (hC hc)
    rw [nb_card new.notin, he c hc] at this
    omega
  have low₁ : ((sys H C).near x ∩ Z₀).Nonempty → larger lo (Nat.succ #Y) ≤ pdeg H C l x := by
    rintro ⟨c, hc⟩
    obtain ⟨h1, h2⟩ := mem_inter.mp hc
    rw [larger_eq]
    refine max_le good.hlo ?_
    have := new.core c (hC h2)
    rwa [nb_card new.notin, he c h2, ite_eq_left (mem_near.mp h1).2.symm] at this
  obtain ⟨k1, k2, k3⟩ := kinds_step (C := C) new.notin good.kinds dis hC hY ne hk he hM
  intro r
  induction r with
  | zero =>
    intro j m' vx' D hj hD hDj hm' hv' h
    have e : #((sys H C).near x ∩ Z₀) = k := by have := card_le_card hD; omega
    obtain ⟨h1, h2⟩ := done (m' := m') hD (by omega) (by omega) hv'
    refine next _ _ _ _ ⟨gsub, h1, low₁ (card_pos.mp ?_), h2, k1 e⟩ h
    rw [e, ← hk]; exact card_pos.mpr ne
  | succ r ih' =>
    intro j m' vx' D hj hD hDj hm' hv' h
    dsimp only at h
    rw [pick_eq] at h
    split_ifs at h with h1
    by_cases e : j = #((sys H C).near x ∩ Z₀)
    · obtain ⟨h3, h4⟩ := done (m' := m') hD (by omega) (by omega) hv'
      rw [pick_eq] at h1
      split_ifs at h1 with h0
      · have h0 : j = 0 := Nat.eq_of_beq_eq_true h0
        exact next _ _ _ _ ⟨gsub, h3, low₀, h4, k2 (by omega)⟩ h1
      · have h0 : j ≠ 0 := fun e => h0 (by rw [e]; rfl)
        have k4 := k3 (by omega) (by omega)
        rw [← e] at k4
        exact next _ _ _ _ ⟨gsub, h3, low₁ (card_pos.mp (by omega)), h4, k4⟩ h1
    · have lt : #D < #((sys H C).near x ∩ Z₀) := by have := card_le_card hD; omega
      obtain ⟨c, hc, hcD⟩ := exists_mem_notMem_of_card_lt_card lt
      obtain ⟨hc1, hc2⟩ := mem_inter.mp hc
      have hsub : (sys H C).near x ∩ Dec ∪ D ⊆ (sys H C).reach l.toFinset :=
        union_subset (inter_subset_right.trans good.sub) (hD.trans (inter_subset_right.trans sub))
      have e5 : Nat.sub vx' (Nat.shiftRight (Nat.land vx' M) 1) =
          part H C n b l (nb H l x) ((sys H C).near x ∩ Dec ∪ insert c D) := by
        rw [hv', hM, ← he c hc2, part_one new.width hU hsub (sub hc2), union_insert]
        intro h5
        rcases mem_union.mp h5 with h5 | h5
        · exact disjoint_left.mp dis hc2 (mem_inter.mp h5).2
        · exact hcD h5
      have e6 := new.enough.trans (part_ge (D := (sys H C).near x ∩ Dec ∪ insert c D) new.width new.nodup new.short
        subset_rfl (union_subset inter_subset_left (insert_subset hc1 (hD.trans inter_subset_left))))
      rw [force_eq, e5, pick_eq, ite_eq_left (by rw [Nat.ble_eq]; exact e6), force_eq] at h
      exact ih' (j+1) _ _ (insert c D) (by omega) (insert_subset hc hD) (by rw [card_insert_of_notMem hcD, hDj])
        (by rw [Nat.succ_eq_add_one]; omega) rfl h

lemma kinds_cons {F sh : ℕ} {fin : Part} {e : ℕ × ℕ × ℕ} {kl : List (ℕ × ℕ × ℕ)} :
    kinds F sh need fin (e :: kl) m lo vx P T =
      (Nat.rec (fun _ m vx => kinds F sh need fin kl m (larger lo (Nat.succ e.1)) vx P
        ((Nat.succ e.1, e.2.1, e.2.2) :: T))
      (fun _ rest j m vx =>
        pick (pick (Nat.beq j 0) (kinds F sh need fin kl m (larger lo e.1) vx P ((e.1, e.2.1, wide sh e.2.2) :: T))
            (kinds F sh need fin kl m (larger lo (Nat.succ e.1)) vx P
              ((Nat.succ e.1, j, e.2.2) :: (e.1, Nat.sub e.2.1 j, wide sh e.2.2) :: T)))
          (CliqueMore.force (Nat.sub vx (Nat.shiftRight (Nat.land vx e.2.2) 1)) fun vx' =>
            pick (Nat.ble need (Nat.mod vx' F)) (CliqueMore.force (Nat.succ m) fun m' => rest (Nat.succ j) m' vx') true)
          false) e.2.1 : ℕ → ℕ → ℕ → Bool) 0 m vx := by
  change CliqueMore.force (larger lo e.1) (fun lo₀ => CliqueMore.force (larger lo (Nat.succ e.1)) fun lo₁ =>
    (Nat.rec (fun _ m vx => kinds F sh need fin kl m lo₁ vx P ((Nat.succ e.1, e.2.1, e.2.2) :: T))
      (fun _ rest j m vx =>
        pick (pick (Nat.beq j 0) (kinds F sh need fin kl m lo₀ vx P ((e.1, e.2.1, wide sh e.2.2) :: T))
            (kinds F sh need fin kl m lo₁ vx P ((Nat.succ e.1, j, e.2.2) :: (e.1, Nat.sub e.2.1 j, wide sh e.2.2) :: T)))
          (CliqueMore.force (Nat.sub vx (Nat.shiftRight (Nat.land vx e.2.2) 1)) fun vx' =>
            pick (Nat.ble need (Nat.mod vx' F)) (CliqueMore.force (Nat.succ m) fun m' => rest (Nat.succ j) m' vx') true)
          false) e.2.1 : ℕ → ℕ → ℕ → Bool) 0 m vx) = _
  rw [force_eq, force_eq]

/-- All kinds. -/
theorem kinds_sound (new : New H C n b need l x) {fin : Part}
    (next : ∀ m lo vx T, Good H C n b l x ((sys H C).reach l.toFinset) m lo vx T → fin m lo vx P T = true → False) :
    ∀ (kl : List (ℕ × ℕ × ℕ)) (Z Dec : Finset V) (m lo vx : ℕ) (T : List (ℕ × ℕ × ℕ)), Kinds H b l kl Z →
      Good H C n b l x Dec m lo vx T → Disjoint Z Dec → Z ∪ Dec = (sys H C).reach l.toFinset →
      kinds (2^b-1) (b*2^l.length) need fin kl m lo vx P T = true → False := by
  intro kl
  induction kl with
  | nil =>
    intro Z Dec m lo vx T hk good _ all h
    obtain rfl : Z = ∅ := hk
    rw [empty_union] at all
    exact next _ _ _ _ (all ▸ good) h
  | cons e kl ih =>
    intro Z Dec m lo vx T hk good dis all h
    obtain ⟨Z₀, hZ, Y, hY, ne, hn, he, hA, hM, hk⟩ := hk
    rw [kinds_cons] at h
    refine kind_group new good ((hZ.trans subset_union_left).trans all.le)
      (disjoint_of_subset_left hZ dis) hY ne hn he hA hM ?_ e.2.1 0 m vx ∅ (by omega) (empty_subset _) card_empty rfl
      (by rw [union_empty]; exact good.hv) h
    intro m' lo' vx' T' good' h'
    refine ih (Z \ Z₀) (Z₀ ∪ Dec) m' lo' vx' T' hk good' ?_ ?_ h'
    · rw [disjoint_union_right]
      exact ⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset dis⟩
    · rw [← union_assoc, sdiff_union_of_subset hZ, all]

/-- The entry of a placed point. -/
def entry (H : SimpleGraph V) (C : Finset V) (b : ℕ) (l : List V) (y : V) : ℕ × ℕ := (pdeg H C l y, dmask b l {y})

/-- All placed points. -/
theorem placed_sound (new : New H C n b need l x) {fin : Part}
    (next : ∀ (l' : List V) (lo : ℕ), l'.Perm l → lo ≤ pdeg H C l x → fin #(nb H l x) lo (part H C n b l (nb H l x) ∅)
      (l'.map (entry H C b (x :: l))) [] = true → False) :
    ∀ (rem dec : List V) (m lo vx : ℕ), (rem ++ dec).Perm l → m = #(dec.toFinset.filter (H.Adj x)) →
      vx = part H C n b l (dec.toFinset.filter (H.Adj x)) ∅ → lo ≤ pdeg H C l x →
      placed (2^b-1) (b*2^l.length) need fin (rem.map (entry H C b l)) m lo vx (dec.map (entry H C b (x :: l))) [] = true →
      False := by
  intro rem
  induction rem with
  | nil =>
    intro dec m lo vx hp hm hv hlo h
    have e : dec.toFinset = l.toFinset := List.toFinset_eq_of_perm _ _ hp
    rw [e] at hm hv
    subst hm hv
    exact next dec lo hp hlo h
  | cons y rem ih =>
    intro dec m lo vx hp hm hv hlo h
    have hp' : (rem ++ y :: dec).Perm l := List.perm_middle.trans hp
    have hy : y ∈ l := hp.subset (by simp)
    have hyd : y ∉ dec := fun h' => by
      have := (hp'.nodup_iff.mpr new.nodup)
      exact (List.nodup_cons.mp (List.nodup_append.mp this).2.1).1 h'
    have hm2 : wide (b*2^l.length) (dmask b l {y}) = dmask b (x :: l) {y} :=
      (dmask_out new.notin (singleton_subset_iff.mpr (by simpa using hy))).symm
    have hdeg : pdeg H C (x :: l) y = pdeg H C l y + if H.Adj y x then 1 else 0 := by
      rw [pdeg, pdeg, nb_card new.notin, add_assoc]
    have hold := new.old y hy
    change pick (CliqueMore.force (larger lo (pdeg H C l y)) fun lo => placed _ _ need fin _ m lo vx
        ((pdeg H C l y, wide (b*2^l.length) (dmask b l {y})) :: _) [])
      (CliqueMore.force (Nat.land vx (dmask b l {y})) fun vx' => pick (Nat.ble need (Nat.mod vx' (2^b-1)))
        (CliqueMore.force (Nat.succ (pdeg H C l y)) fun d => CliqueMore.force (larger lo d) fun lo =>
          CliqueMore.force (Nat.succ m) fun m => placed _ _ need fin _ m lo vx'
            ((d, wide (b*2^l.length) (dmask b l {y})) :: _) []) true) false = true at h
    rw [pick_eq] at h
    split_ifs at h with h1
    rw [hm2] at h h1
    by_cases ha : H.Adj x y
    · have e1 : (y :: dec).toFinset.filter (H.Adj x) = insert y (dec.toFinset.filter (H.Adj x)) := by
        rw [List.toFinset_cons, filter_insert, ite_eq_left ha]
      have e2 : Nat.land vx (dmask b l {y}) = part H C n b l ((y :: dec).toFinset.filter (H.Adj x)) ∅ := by
        rw [hv, part_land new.width, e1]
      have e3 := new.enough.trans (part_ge (D := ∅) (Q := (y :: dec).toFinset.filter (H.Adj x)) new.width new.nodup
        new.short (fun z hz => by
          obtain ⟨h3, h4⟩ := mem_filter.mp hz
          refine mem_filter.mpr ⟨?_, h4⟩
          rw [List.mem_toFinset] at h3 ⊢
          exact hp'.subset (List.mem_append_right _ h3)) (empty_subset _))
      rw [ite_eq_left ha.symm] at hdeg
      rw [force_eq, e2, pick_eq, ite_eq_left (by rw [Nat.ble_eq]; exact e3), force_eq, force_eq, force_eq, Nat.succ_eq_add_one (pdeg H C l y), ← hdeg] at h
      refine ih (y :: dec) _ _ _ hp' ?_ rfl ?_ h
      · rw [e1, card_insert_of_notMem (by simp [hyd]), hm]
      · rw [larger_eq]; exact max_le hlo hold
    · have e1 : (y :: dec).toFinset.filter (H.Adj x) = dec.toFinset.filter (H.Adj x) := by
        rw [List.toFinset_cons, filter_insert, ite_eq_right ha]
      rw [ite_eq_right fun h => ha h.symm, add_zero] at hdeg
      rw [force_eq, ← hdeg] at h1
      refine ih (y :: dec) _ _ _ hp' ?_ ?_ ?_ h1
      · rw [e1, hm]
      · rw [e1, hv]
      · rw [larger_eq]; exact max_le hlo hold

end CliqueTopology.Walk
