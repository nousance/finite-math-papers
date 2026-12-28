module

public import Review.CliqueTopologyProof.WalkBound
public import Review.CliqueTopologyProof.WalkShort

@[expose] public section

/-! # One step of the shorter walk

As in `WalkStep`, but with a weaker condition for the numbers during a step: a sum must be large enough before
the new core points halve it. So `New` becomes `Next`, and the statements for all placed points and for all kinds
of core points are proved again. -/

noncomputable section
namespace CliqueTopology.Walk

open Finset CliqueTopology.Search
open CliqueMore (force_eq)
open scoped Classical

variable {V : Type*} {H : SimpleGraph V} {C S Q D : Finset V} {l : List V} {x y c : V} {n b : ℕ}
variable {T : List (ℕ × ℕ × ℕ)} {Z Z₀ Y Dec : Finset V}

/-- The new point: it has the largest degree, and enough cliques are left. -/
structure Next (H : SimpleGraph V) (C : Finset V) (n b need : ℕ) (l : List V) (x : V) : Prop where
  width : n+8 ≤ b
  nodup : l.Nodup
  short : l.length ≤ 7
  notin : x ∉ l
  room : #((sys H C).reach l.toFinset) + #((sys H C).near x \ (sys H C).reach l.toFinset) + (l.length + 1) ≤ n
  pos : 1 ≤ pdeg H C l x
  core : ∀ c ∈ C, #(nb H (x :: l) c) ≤ pdeg H C l x
  old : ∀ y ∈ l, pdeg H C (x :: l) y ≤ pdeg H C l x
  enough : need ≤ added H C n l x * 2^newCore H C l x

variable {need m lo vx : ℕ} {P : List (ℕ × ℕ)}

/-- During a step, before the new core points, the sum is at least this multiple of the final one. -/
lemma Next.part_ge (new : Next H C n b need l x) (hQ : Q ⊆ nb H l x) (hD : D ⊆ (sys H C).near x)
    (hD' : D ⊆ (sys H C).reach l.toFinset) : need ≤ Nat.mod (part H C n b l Q D) (2^b-1) := by
  refine new.enough.trans ?_
  rw [part_mod new.width new.nodup new.short, added, sum_mul]
  refine sum_le_sum fun S hS => ?_
  rw [newCore, ← part_final (by have := new.room; omega) (mem_powerset.mp hS), pval, pval]
  split_ifs with h1 h2 h2
  · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (Nat.add_le_add_left
      (card_le_card (sdiff_subset_sdiff (subset_inter hD hD') subset_rfl)) _) _)
  · exact absurd ⟨h1.1, disjoint_of_subset_left hQ h1.2⟩ h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- One kind. -/
lemma kind_group_short (new : Next H C n b need l x) {k M A : ℕ} (good : Good H C n b l x Dec m lo vx T)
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
      have e6 := new.part_ge (D := (sys H C).near x ∩ Dec ∪ insert c D) subset_rfl
        (union_subset inter_subset_left (insert_subset hc1 (hD.trans inter_subset_left)))
        (union_subset (inter_subset_right.trans good.sub) (insert_subset (sub hc2)
          (hD.trans (inter_subset_right.trans sub))))
      rw [force_eq, e5, pick_eq, ite_eq_left (by rw [Nat.ble_eq]; exact e6), force_eq] at h
      exact ih' (j+1) _ _ (insert c D) (by omega) (insert_subset hc hD) (by rw [card_insert_of_notMem hcD, hDj])
        (by rw [Nat.succ_eq_add_one]; omega) rfl h

/-- All kinds. -/
theorem kinds_short (new : Next H C n b need l x) {fin : Part}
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
    refine kind_group_short new good ((hZ.trans subset_union_left).trans all.le)
      (disjoint_of_subset_left hZ dis) hY ne hn he hA hM ?_ e.2.1 0 m vx ∅ (by omega) (empty_subset _) card_empty rfl
      (by rw [union_empty]; exact good.hv) h
    intro m' lo' vx' T' good' h'
    refine ih (Z \ Z₀) (Z₀ ∪ Dec) m' lo' vx' T' hk good' ?_ ?_ h'
    · rw [disjoint_union_right]
      exact ⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset dis⟩
    · rw [← union_assoc, sdiff_union_of_subset hZ, all]

/-- All placed points. -/
theorem placed_short (new : Next H C n b need l x) {fin : Part}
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
      have e3 := new.part_ge (D := ∅) (Q := (y :: dec).toFinset.filter (H.Adj x)) (fun z hz => by
          obtain ⟨h3, h4⟩ := mem_filter.mp hz
          refine mem_filter.mpr ⟨?_, h4⟩
          rw [List.mem_toFinset] at h3 ⊢
          exact hp'.subset (List.mem_append_right _ h3)) (empty_subset _) (empty_subset _)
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
