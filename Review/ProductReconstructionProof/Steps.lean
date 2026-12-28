module

public import Review.ProductReconstructionProof.Labels

@[expose] public section

/-! # Deleting a row and restoring it -/

namespace SignProjection.Reconstruct

open Set SignProjection.Front
open scoped Classical

variable {α β V W : Type} {T : α → β → Bool} {X X' : Finset α} {Y Y' : Finset β}
  {G H : SimpleGraph V} {S : Finset V}
  {e : α → Finset V} {f : β → Finset V} {r : α → Bool} {c : β → Bool}

/-- Every nonempty set of vertices has an isolated or a universal one. -/
def Peel (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ R ⊆ S, R.Nonempty → ∃ v ∈ R, (∀ w ∈ R, ¬ G.Adj v w) ∨ ∀ w ∈ R, w ≠ v → G.Adj v w

theorem Peel.mono {R : Finset V} (h : Peel G S) (sub : R ⊆ S) : Peel G R :=
  fun Q hQ ne => h Q (hQ.trans sub) ne

theorem Peel.compl (h : Peel G S) : Peel Gᶜ S := fun R hR ne => by
  obtain ⟨v, hv, a | a⟩ := h R hR ne
  · exact ⟨v, hv, .inr fun w hw k => ⟨k.symm, a w hw⟩⟩
  · exact ⟨v, hv, .inl fun w hw k => k.2 (a w hw k.1.symm)⟩

theorem Threshold.peel [Fintype V] (t : Threshold G) (S : Finset V) : Peel G S := by
  obtain ⟨p, U, h⟩ := t
  intro R _ ne
  obtain ⟨v, hv, top⟩ := R.exists_max_image p ne
  have lt : ∀ w ∈ R, w ≠ v → p w < p v := fun w hw k =>
    lt_of_le_of_ne (top w hw) (p.injective.ne k)
  by_cases a : p v ∈ U
  · exact ⟨v, hv, .inr fun w hw k => ((h w v (lt w hw k)).2 a).symm⟩
  · refine ⟨v, hv, .inl fun w hw k => a ((h w v (lt w hw ?_)).1 k.symm)⟩
    exact k.ne.symm

namespace Labels

theorem congr (h : Labels T X Y G S e f r c) (a : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w ↔ H.Adj v w) :
    Labels T X Y H S e f r c := by
  have q : cliqueSets G S = cliqueSets H S := by
    ext K
    rw [mem_cliqueSets, mem_cliqueSets]
    exact and_congr_right fun sub =>
      ⟨fun k v hv w hw ne => (a v (sub hv) w (sub hw)).1 (k hv hw ne),
        fun k v hv w hw ne => (a v (sub hv) w (sub hw)).2 (k hv hw ne)⟩
  have q' : cliqueSets Gᶜ S = cliqueSets Hᶜ S := by
    ext K
    rw [mem_cliqueSets, mem_cliqueSets]
    exact and_congr_right fun sub =>
      ⟨fun k v hv w hw ne => ⟨ne, fun z => (k hv hw ne).2 ((a v (sub hv) w (sub hw)).2 z)⟩,
        fun k v hv w hw ne => ⟨ne, fun z => (k hv hw ne).2 ((a v (sub hv) w (sub hw)).1 z)⟩⟩
  exact ⟨by rw [← q]; exact h.rows, by rw [← q']; exact h.cols, h.value⟩

theorem card_rows (h : Labels T X Y G S e f r c) : X.card = cl G S := by
  have := h.rows.image_eq
  have i := h.rows.injOn.ncard_image
  rw [this, ncard_coe_finset, ncard_coe_finset] at i
  exact i.symm

theorem card_cols (h : Labels T X Y G S e f r c) : Y.card = cl Gᶜ S := h.transpose.card_rows

/-- The sizes are one just for the graph without vertices. -/
theorem trivial_iff (h : Labels T X Y G S e f r c) : X.card = 1 ∧ Y.card = 1 ↔ S = ∅ := by
  rw [h.card_rows, h.card_cols]
  constructor
  · rintro ⟨a, -⟩
    by_contra ne
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 ne
    have := Finset.card_eq_one.1 (show (cliqueSets G S).card = 1 from a)
    obtain ⟨C, hC⟩ := this
    have a := Finset.mem_singleton.1 (hC ▸ empty_mem G S)
    have b := Finset.mem_singleton.1 (hC ▸ single_mem G hv)
    rw [← a] at b
    simp at b
  · rintro rfl; exact ⟨cl_empty _, cl_empty _⟩

/-- The row of an isolated vertex works. -/
theorem pair_at (h : Labels T X Y G S e f r c) {v : V} (hv : v ∈ S)
    (iso : ∀ w ∈ S, ¬ G.Adj v w) {x : α} (hx : x ∈ X) (ex : e x = {v}) : ∃ y ∈ Y, ∃ y' ∈ Y,
      (∀ X' : Finset α, (∀ a, a ∈ X' ↔ a ≠ x ∧ a ∈ X) → Same T X' y y') ∧ ¬ Same T X y y' := by
  obtain ⟨o, ho, eo⟩ := h.empty_row
  obtain ⟨y, hy, ey⟩ := h.transpose.empty_row
  obtain ⟨y', hy', ey'⟩ := h.transpose.single_row hv
  refine ⟨y, hy, y', hy', fun X' hX => ?_, fun s => ?_⟩
  · rw [h.same_iff (fun a ha => ((hX a).1 ha).2) hy hy']
    have zero : ∀ a ∈ X', (decide ((e a ∩ f y).Nonempty) ^^ decide ((e a ∩ f y').Nonempty)) =
        false := by
      intro a ha
      obtain ⟨ne, ha⟩ := (hX a).1 ha
      have out : v ∉ e a := fun k => by
        apply ne
        apply h.rows.injOn ha hx
        rw [ex]
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨k, fun u hu => ?_⟩
        by_contra z
        obtain ⟨sub, cl⟩ := mem_cliqueSets.1 (h.rows.mapsTo ha)
        exact iso u (sub hu) (cl k hu (Ne.symm z))
      rw [ey, ey', Finset.inter_empty, Finset.inter_comm]
      simp [single_meets, out]
    intro a ha b hb
    rw [zero a ha, zero b hb]
  · rw [h.same_iff subset_rfl hy hy'] at s
    have := s x hx o ho
    rw [ex, eo, ey, ey'] at this
    simp at this

/-- Some row works if there is an isolated vertex. -/
theorem exists_pair (h : Labels T X Y G S e f r c) {v : V} (hv : v ∈ S)
    (iso : ∀ w ∈ S, ¬ G.Adj v w) : ∃ x ∈ X, ∃ y ∈ Y, ∃ y' ∈ Y,
      (∀ X' : Finset α, (∀ a, a ∈ X' ↔ a ≠ x ∧ a ∈ X) → Same T X' y y') ∧ ¬ Same T X y y' := by
  obtain ⟨x, hx, ex⟩ := h.single_row hv
  exact ⟨x, hx, h.pair_at hv iso hx ex⟩

/-- The row of the empty set works if there are no edges. -/
theorem pair_empty (h : Labels T X Y G S e f r c) (ne : S.Nonempty)
    (no : ∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w) {x : α} (hx : x ∈ X) (ex : e x = ∅) :
    ∃ y ∈ Y, ∃ y' ∈ Y,
      (∀ X' : Finset α, (∀ a, a ∈ X' ↔ a ≠ x ∧ a ∈ X) → Same T X' y y') ∧ ¬ Same T X y y' := by
  obtain ⟨y, hy, ey⟩ := h.transpose.empty_row
  obtain ⟨y', hy', ey'⟩ := h.cols.surjOn (show S ∈ (cliqueSets Gᶜ S : Set (Finset V)) from
    mem_cliqueSets.2 ⟨subset_rfl, fun a ha b hb k => ⟨k, no a ha b hb⟩⟩)
  obtain ⟨v, hv⟩ := ne
  obtain ⟨z, hz, ez⟩ := h.single_row hv
  refine ⟨y, hy, y', hy', fun X' hX => ?_, fun s => ?_⟩
  · rw [h.same_iff (fun a ha => ((hX a).1 ha).2) hy hy']
    have one : ∀ a ∈ X', (decide ((e a ∩ f y).Nonempty) ^^ decide ((e a ∩ f y').Nonempty)) =
        true := by
      intro a ha
      obtain ⟨k, ha⟩ := (hX a).1 ha
      have nz : (e a).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        exact fun q => k (h.rows.injOn ha hx (q.trans ex.symm))
      rw [ey, ey', Finset.inter_empty,
        Finset.inter_eq_left.2 (mem_cliqueSets.1 (h.rows.mapsTo ha)).1, decide_eq_true nz]
      simp
    intro a ha b hb
    rw [one a ha, one b hb]
  · rw [h.same_iff subset_rfl hy hy'] at s
    have := s x hx z hz
    rw [ex, ez, ey, ey', Finset.singleton_inter_of_mem hv] at this
    simp at this

variable {x : α} {v : V}

theorem notMem_row (h : Labels T X Y G S e f r c) (hx : x ∈ X) (ex : e x = {v})
    (iso : ∀ w ∈ S, ¬ G.Adj v w) {a : α} (ha : a ∈ X) (ne : a ≠ x) : v ∉ e a := fun k => by
  apply ne
  apply h.rows.injOn ha hx
  rw [ex]
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨k, fun u hu => ?_⟩
  by_contra z
  obtain ⟨sub, cl⟩ := mem_cliqueSets.1 (h.rows.mapsTo ha)
  exact iso u (sub hu) (cl k hu (Ne.symm z))

theorem same_erase (h : Labels T X Y G S e f r c) (hx : x ∈ X) (ex : e x = {v}) (hv : v ∈ S)
    (iso : ∀ w ∈ S, ¬ G.Adj v w) (hX : ∀ a, a ∈ X' ↔ a ≠ x ∧ a ∈ X) {y y' : β} (hy : y ∈ Y)
    (hy' : y' ∈ Y) : Same T X' y y' ↔ (f y).erase v = (f y').erase v := by
  rw [h.same_iff (fun a ha => ((hX a).1 ha).2) hy hy']
  have sub := (mem_cliqueSets.1 (h.cols.mapsTo hy)).1
  have sub' := (mem_cliqueSets.1 (h.cols.mapsTo hy')).1
  constructor
  · intro s
    obtain ⟨o, ho, eo⟩ := h.empty_row
    have ho' : o ∈ X' := (hX o).2 ⟨fun k => by rw [k, ex] at eo; simp at eo, ho⟩
    have key : ∀ w ∈ S, w ≠ v → (w ∈ f y ↔ w ∈ f y') := by
      intro w hw ne
      obtain ⟨a, ha, ea⟩ := h.single_row hw
      have := s a ((hX a).2 ⟨fun k => by
        rw [k, ex] at ea; exact ne (Finset.singleton_injective ea).symm, ha⟩) o ho'
      rw [ea, eo] at this
      simp only [single_meets, Finset.empty_inter, Finset.not_nonempty_empty, decide_false,
        Bool.xor_self] at this
      by_cases a : w ∈ f y <;> by_cases b : w ∈ f y' <;> simp_all
    ext w
    simp only [Finset.mem_erase]
    exact and_congr_right fun ne => ⟨fun k => (key w (sub k) ne).1 k,
      fun k => (key w (sub' k) ne).2 k⟩
  · intro q
    have key : ∀ a ∈ X', e a ∩ f y = e a ∩ f y' := by
      intro a ha
      obtain ⟨ne, ha⟩ := (hX a).1 ha
      have out := h.notMem_row hx ex iso ha ne
      ext w
      simp only [Finset.mem_inter]
      refine and_congr_right fun hw => ?_
      have wv : w ≠ v := fun k => out (k ▸ hw)
      have := Finset.ext_iff.1 q w
      simpa [wv] using this
    intro a ha b hb
    rw [key a ha, key b hb, Bool.xor_self, Bool.xor_self]

/-- The table without the row of an isolated vertex and with one column for each class. -/
theorem delete (h : Labels T X Y G S e f r c) (hx : x ∈ X) (ex : e x = {v}) (hv : v ∈ S)
    (iso : ∀ w ∈ S, ¬ G.Adj v w) (hX : ∀ a, a ∈ X' ↔ a ≠ x ∧ a ∈ X) (sub : Y' ⊆ Y)
    (all : ∀ y ∈ Y, ∃ y' ∈ Y', Same T X' y' y)
    (one : ∀ y ∈ Y', ∀ y' ∈ Y', Same T X' y y' → y = y') :
    Labels T X' Y' G (S.erase v) e (fun y => (f y).erase v) r c := by
  refine ⟨⟨fun a ha => ?_, fun a ha b hb q => ?_, fun C hC => ?_⟩,
    ⟨fun y hy => ?_, fun y hy y' hy' q => ?_, fun D hD => ?_⟩, fun a ha y hy => ?_⟩
  · obtain ⟨ne, ha⟩ := (hX a).1 ha
    obtain ⟨s, k⟩ := mem_cliqueSets.1 (h.rows.mapsTo ha)
    refine mem_cliqueSets.2 ⟨fun w hw => Finset.mem_erase.2 ⟨fun z => ?_, s hw⟩, k⟩
    exact h.notMem_row hx ex iso ha ne (z ▸ hw)
  · exact h.rows.injOn ((hX a).1 ha).2 ((hX b).1 hb).2 q
  · obtain ⟨s, k⟩ := mem_cliqueSets.1 hC
    obtain ⟨a, ha, rfl⟩ := h.rows.surjOn
      (mem_cliqueSets.2 ⟨s.trans (Finset.erase_subset _ _), k⟩)
    refine ⟨a, (hX a).2 ⟨fun z => ?_, ha⟩, rfl⟩
    rw [z, ex] at s
    exact (Finset.mem_erase.1 (s (Finset.mem_singleton_self v))).1 rfl
  · obtain ⟨s, k⟩ := mem_cliqueSets.1 (h.cols.mapsTo (sub hy))
    exact mem_cliqueSets.2 ⟨Finset.erase_subset_erase _ s,
      k.subset (Finset.coe_subset.2 (Finset.erase_subset _ _))⟩
  · exact one y hy y' hy' ((h.same_erase hx ex hv iso hX (sub hy) (sub hy')).2 q)
  · obtain ⟨s, k⟩ := mem_cliqueSets.1 hD
    obtain ⟨y, hy, rfl⟩ := h.cols.surjOn
      (mem_cliqueSets.2 ⟨s.trans (Finset.erase_subset _ _), k⟩)
    obtain ⟨y', hy', q⟩ := all y hy
    refine ⟨y', hy', ?_⟩
    change (f y').erase v = f y
    rw [(h.same_erase hx ex hv iso hX (sub hy') hy).1 q]
    exact Finset.erase_eq_of_notMem fun z => (Finset.mem_erase.1 (s z)).1 rfl
  · obtain ⟨ne, ha⟩ := (hX a).1 ha
    have out := h.notMem_row hx ex iso ha ne
    rw [h.value a ha y (sub hy)]
    have : e a ∩ (f y).erase v = e a ∩ f y := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun k => ⟨k.1, k.2.2⟩, fun k => ⟨k.1, fun z => out (z ▸ k.1), k.2⟩⟩
    rw [this]

/-- Restoring the row and both columns of each class. -/
theorem restore {K : SimpleGraph W} {R R' : Finset W} {z : W} {C C' : α → Finset W}
    {D D' : β → Finset W} {r' : α → Bool} {c' : β → Bool}
    (small : Labels T X' Y' K R C D r c) (hx : x ∈ X) (hX : ∀ a, a ∈ X' ↔ a ≠ x ∧ a ∈ X)
    (hz : z ∉ R) (hR : ∀ w, w ∈ R' ↔ w = z ∨ w ∈ R) (iso : ∀ w ∈ R, ¬ K.Adj z w)
    (double : Y.card = 2 * Y'.card)
    (apart : ∀ y ∈ Y, ∀ y' ∈ Y, Same T X y y' → y = y')
    {first : β → β} {fl : β → Bool} (hf : ∀ y ∈ Y, first y ∈ Y')
    (hfl : ∀ y ∈ Y, ∀ a ∈ X', T a y = (T a (first y) ^^ fl y))
    (hC : C' x = {z}) (hC' : ∀ a, a ≠ x → C' a = C a)
    (hr : r' x = false) (hr' : ∀ a, a ≠ x → r' a = r a)
    (hc : ∀ y, c' y = (fl y ^^ c (first y)))
    (hD : ∀ y w, w ∈ D' y ↔ w ∈ D (first y) ∨ w = z ∧ (T x y ^^ c' y) = true) :
    Labels T X Y K R' C' D' r' c' := by
  obtain rfl : R' = insert z R := by ext w; rw [hR, Finset.mem_insert]
  have inR : ∀ a ∈ X', C a ⊆ R := fun a ha => (mem_cliqueSets.1 (small.rows.mapsTo ha)).1
  have inD : ∀ y ∈ Y, D (first y) ⊆ R := fun y hy =>
    (mem_cliqueSets.1 (small.cols.mapsTo (hf y hy))).1
  have zD : ∀ y ∈ Y, (z ∈ D' y ↔ (T x y ^^ c' y) = true) := fun y hy => by
    rw [hD]
    exact ⟨fun k => k.elim (fun q => absurd (inD y hy q) hz) fun q => q.2, fun q => .inr ⟨rfl, q⟩⟩
  have wD : ∀ y, ∀ w ≠ z, (w ∈ D' y ↔ w ∈ D (first y)) := fun y w hw => by
    rw [hD]; exact ⟨fun k => k.elim id fun q => absurd q.1 hw, .inl⟩
  have cx : X.card = X'.card + 1 := by
    have : X = insert x X' := by
      ext a; rw [Finset.mem_insert, hX]
      by_cases k : a = x
      · simp [k, hx]
      · simp [k]
    rw [this, Finset.card_insert_of_notMem fun k => ((hX x).1 k).1 rfl]
  have rowsMap : ∀ a ∈ X, C' a ∈ cliqueSets K (insert z R) := by
    intro a ha
    by_cases k : a = x
    · rw [k, hC]; exact single_mem _ (Finset.mem_insert_self _ _)
    · rw [hC' a k]
      obtain ⟨s, q⟩ := mem_cliqueSets.1 (small.rows.mapsTo ((hX a).2 ⟨k, ha⟩))
      exact mem_cliqueSets.2 ⟨s.trans (Finset.subset_insert _ _), q⟩
  have rowsInj : InjOn C' X := by
    intro a ha b hb q
    by_cases k : a = x <;> by_cases l : b = x
    · rw [k, l]
    · rw [k, hC, hC' b l] at q
      exact absurd (inR b ((hX b).2 ⟨l, hb⟩) (q ▸ Finset.mem_singleton_self z)) hz
    · rw [l, hC, hC' a k] at q
      exact absurd (inR a ((hX a).2 ⟨k, ha⟩) (q ▸ Finset.mem_singleton_self z)) hz
    · rw [hC' a k, hC' b l] at q
      exact small.rows.injOn ((hX a).2 ⟨k, ha⟩) ((hX b).2 ⟨l, hb⟩) q
  have colsMap : ∀ y ∈ Y, D' y ∈ cliqueSets Kᶜ (insert z R) := by
    intro y hy
    obtain ⟨s, q⟩ := mem_cliqueSets.1 (small.cols.mapsTo (hf y hy))
    refine mem_cliqueSets.2 ⟨fun w hw => ?_, fun u hu w hw ne => ?_⟩
    · by_cases k : w = z
      · exact Finset.mem_insert.2 (.inl k)
      · exact Finset.mem_insert_of_mem (s ((wD y w k).1 hw))
    · by_cases k : u = z <;> by_cases l : w = z
      · exact absurd (k.trans l.symm) ne
      · exact ⟨ne, by rw [k]; exact iso w (s ((wD y w l).1 hw))⟩
      · exact ⟨ne, by rw [l]; exact fun g => iso u (s ((wD y u k).1 hu)) g.symm⟩
      · exact q ((wD y u k).1 hu) ((wD y w l).1 hw) ne
  have colsInj : InjOn D' Y := by
    intro y hy y' hy' q
    have fe : first y = first y' := by
      refine small.cols.injOn (hf y hy) (hf y' hy') (Finset.ext fun w => ?_)
      by_cases k : w = z
      · exact iff_of_false (fun g => hz (inD y hy (k ▸ g))) fun g => hz (inD y' hy' (k ▸ g))
      · rw [← wD y w k, ← wD y' w k, q]
    have last : (T x y ^^ c' y) = (T x y' ^^ c' y') := by
      have := (zD y hy).symm.trans ((by rw [q] : z ∈ D' y ↔ z ∈ D' y').trans (zD y' hy'))
      exact Bool.eq_iff_iff.2 this
    apply apart y hy y' hy'
    have each : ∀ a ∈ X, (T a y ^^ T a y') = (fl y ^^ fl y') := by
      intro a ha
      by_cases k : a = x
      · rw [k]
        rw [hc, hc, ← fe] at last
        revert last
        cases T x y <;> cases T x y' <;> cases fl y <;> cases fl y' <;> cases c (first y) <;> simp
      · have ha' := (hX a).2 ⟨k, ha⟩
        rw [hfl y hy a ha', hfl y' hy' a ha', fe]
        cases T a (first y') <;> cases fl y <;> cases fl y' <;> rfl
    exact fun a ha b hb => (each a ha).trans (each b hb).symm
  have cr : (cliqueSets K (insert z R)).card = X.card := by
    change cl K (insert z R) = _
    rw [cl_apart K hz iso, ← small.card_rows, cx]
  have cc : (cliqueSets Kᶜ (insert z R)).card = Y.card := by
    change cl Kᶜ (insert z R) = _
    rw [cl_join Kᶜ hz fun w hw => ⟨fun k => hz (k ▸ hw), iso w hw⟩, ← small.card_cols, double]
  refine ⟨⟨rowsMap, rowsInj, ?_⟩, ⟨colsMap, colsInj, ?_⟩, fun a ha y hy => ?_⟩
  · exact Finset.surjOn_of_injOn_of_card_le _ rowsMap rowsInj cr.le
  · exact Finset.surjOn_of_injOn_of_card_le _ colsMap colsInj cc.le
  · by_cases k : a = x
    · rw [k, hC, hr]
      have : decide (({z} ∩ D' y).Nonempty) = (T x y ^^ c' y) := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff, single_meets, zD y hy]
      rw [this]
      cases T x y <;> cases c' y <;> rfl
    · have ha' := (hX a).2 ⟨k, ha⟩
      rw [hC' a k, hr' a k, hfl y hy a ha', small.value a ha' _ (hf y hy), hc]
      have : C a ∩ D' y = C a ∩ D (first y) := by
        ext w
        simp only [Finset.mem_inter]
        exact and_congr_right fun hw => wD y w fun g => hz (inR a ha' (g ▸ hw))
      rw [this]
      cases r a <;> cases c (first y) <;> cases fl y <;>
        cases decide ((C a ∩ D (first y)).Nonempty) <;> rfl

end Labels
end SignProjection.Reconstruct
