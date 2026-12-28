module

public import Review.BinaryProductProof.FrontCompleteType
public import Review.BinaryProductProof.FrontGraphs

@[expose] public section

/-! # Tables of graphs up to signs, and the deletion of one row

A table has Boolean entries, `true` for the sign `-1`. Two columns that differ up to sign in
just one row show an isolated vertex. Deleting the row and one of any two columns that then
agree up to sign gives the table of the graph without this vertex. -/

namespace SignProjection.Reconstruct

open Set SignProjection.Front
open scoped Classical

variable {α β V : Type}

/-- The columns `y` and `y'` agree up to sign on the rows in `X`. -/
def Same (T : α → β → Bool) (X : Finset α) (y y' : β) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, (T x y ^^ T x y') = (T x' y ^^ T x' y')

/-- The table of the cliques and stable sets inside `S`, with labels and signs. -/
structure Labels (T : α → β → Bool) (X : Finset α) (Y : Finset β) (G : SimpleGraph V)
    (S : Finset V) (e : α → Finset V) (f : β → Finset V) (r : α → Bool) (c : β → Bool) :
    Prop where
  rows : BijOn e X (cliqueSets G S)
  cols : BijOn f Y (cliqueSets Gᶜ S)
  value : ∀ x ∈ X, ∀ y ∈ Y, T x y = (r x ^^ c y ^^ decide ((e x ∩ f y).Nonempty))

variable {T : α → β → Bool} {X : Finset α} {Y : Finset β} {G : SimpleGraph V} {S : Finset V}
  {e : α → Finset V} {f : β → Finset V} {r : α → Bool} {c : β → Bool}

theorem Same.symm {y y' : β} (h : Same T X y y') : Same T X y' y := fun x hx x' hx' => by
  rw [Bool.xor_comm (T x y'), Bool.xor_comm (T x' y')]; exact h x hx x' hx'

theorem Same.trans {y y' y'' : β} (h : Same T X y y') (h' : Same T X y' y'') :
    Same T X y y'' := fun x hx x' hx' => by
  have a := h x hx x' hx'
  have b := h' x hx x' hx'
  revert a b
  cases T x y <;> cases T x y' <;> cases T x y'' <;> cases T x' y <;> cases T x' y' <;>
    cases T x' y'' <;> simp

theorem Same.refl (T : α → β → Bool) (X : Finset α) (y : β) : Same T X y y :=
  fun x _ x' _ => by simp

theorem Same.mono {X' : Finset α} (h : X' ⊆ X) {y y' : β} (s : Same T X y y') : Same T X' y y' :=
  fun x hx x' hx' => s x (h hx) x' (h hx')

theorem empty_mem (G : SimpleGraph V) (S : Finset V) : ∅ ∈ cliqueSets G S :=
  mem_cliqueSets.2 ⟨Finset.empty_subset _, by simp⟩

theorem single_mem (G : SimpleGraph V) {v : V} (h : v ∈ S) : {v} ∈ cliqueSets G S :=
  mem_cliqueSets.2 ⟨Finset.singleton_subset_iff.2 h, by simp⟩

theorem pair_mem {v w : V} (h : v ∈ S) (h' : w ∈ S) (a : G.Adj v w) :
    {v, w} ∈ cliqueSets G S := by
  refine mem_cliqueSets.2 ⟨Finset.insert_subset h (Finset.singleton_subset_iff.2 h'), ?_⟩
  rw [Finset.coe_pair, SimpleGraph.isClique_pair]
  exact fun _ => a

theorem single_meets (v : V) (D : Finset V) : ({v} ∩ D).Nonempty ↔ v ∈ D := by
  by_cases h : v ∈ D <;> simp [Finset.singleton_inter, h]

theorem cancel (a b c d p q p' q' : Bool) :
    ((a ^^ c ^^ p) ^^ (a ^^ d ^^ q)) = ((b ^^ c ^^ p') ^^ (b ^^ d ^^ q')) ↔
      (p ^^ q) = (p' ^^ q') := by
  revert a b c d p q p' q'; decide

namespace Labels

theorem transpose (h : Labels T X Y G S e f r c) :
    Labels (fun y x => T x y) Y X Gᶜ S f e c r :=
  ⟨h.cols, by rw [compl_compl]; exact h.rows, fun y hy x hx => by
    rw [h.value x hx y hy, Finset.inter_comm, Bool.xor_comm (r x) (c y)]⟩

/-- Agreement up to sign in terms of the labels. -/
theorem same_iff (h : Labels T X Y G S e f r c) {X' : Finset α} (sub : X' ⊆ X) {y y' : β}
    (hy : y ∈ Y) (hy' : y' ∈ Y) : Same T X' y y' ↔ ∀ x ∈ X', ∀ x' ∈ X',
      (decide ((e x ∩ f y).Nonempty) ^^ decide ((e x ∩ f y').Nonempty)) =
      (decide ((e x' ∩ f y).Nonempty) ^^ decide ((e x' ∩ f y').Nonempty)) := by
  refine forall_congr' fun x => forall_congr' fun hx => forall_congr' fun x' =>
    forall_congr' fun hx' => ?_
  rw [h.value x (sub hx) y hy, h.value x (sub hx) y' hy', h.value x' (sub hx') y hy,
    h.value x' (sub hx') y' hy']
  exact cancel _ _ _ _ _ _ _ _

theorem mem_iff (h : Labels T X Y G S e f r c) {y y' : β} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (eq : ∀ v ∈ S, v ∈ f y ↔ v ∈ f y') : y = y' := by
  refine h.cols.injOn hy hy' (Finset.ext fun v => ?_)
  have a := (mem_cliqueSets.1 (h.cols.mapsTo hy)).1
  have b := (mem_cliqueSets.1 (h.cols.mapsTo hy')).1
  exact ⟨fun hv => (eq v (a hv)).1 hv, fun hv => (eq v (b hv)).2 hv⟩

theorem single_row {v : V} (h : Labels T X Y G S e f r c) (hv : v ∈ S) :
    ∃ x ∈ X, e x = {v} := h.rows.surjOn (single_mem G hv)

theorem empty_row (h : Labels T X Y G S e f r c) : ∃ x ∈ X, e x = ∅ :=
  h.rows.surjOn (empty_mem G S)

/-- Distinct columns do not agree up to sign on all rows. -/
theorem distinct (h : Labels T X Y G S e f r c) {y y' : β} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (s : Same T X y y') : y = y' := by
  rw [h.same_iff subset_rfl hy hy'] at s
  refine h.mem_iff hy hy' fun v hv => ?_
  obtain ⟨x, hx, ex⟩ := h.single_row hv
  obtain ⟨o, ho, eo⟩ := h.empty_row
  have := s x hx o ho
  rw [ex, eo] at this
  simp only [single_meets, Finset.empty_inter, Finset.not_nonempty_empty, decide_false,
    Bool.xor_self] at this
  by_cases a : v ∈ f y <;> by_cases b : v ∈ f y' <;> simp_all

/-- Two columns that differ up to sign in the row `x` alone: the row belongs to an isolated
vertex, or it is the empty row of a graph without edges, with complementary columns. -/
theorem exceptional (h : Labels T X Y G S e f r c) {x : α} (hx : x ∈ X) {X' : Finset α}
    (hX : ∀ a, a ∈ X' ↔ a ≠ x ∧ a ∈ X) {y y' : β} (hy : y ∈ Y)
    (hy' : y' ∈ Y) (s : Same T X' y y') (n : ¬ Same T X y y') :
    (∃ v ∈ S, e x = {v} ∧ (∀ w ∈ S, ¬ G.Adj v w) ∧ ∀ w ∈ S, (¬ (w ∈ f y ↔ w ∈ f y') ↔ w = v)) ∨
    (e x = ∅ ∧ S.Nonempty ∧ (∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w) ∧
      ∀ w ∈ S, ¬ (w ∈ f y ↔ w ∈ f y')) := by
  rw [h.same_iff (fun a ha => ((hX a).1 ha).2) hy hy'] at s
  rw [h.same_iff subset_rfl hy hy'] at n
  set q : Finset V → Bool := fun C => decide ((C ∩ f y).Nonempty) ^^ decide ((C ∩ f y').Nonempty)
    with hq
  have q0 : q ∅ = false := by simp [q]
  have q1 (v : V) : q {v} = true ↔ ¬ (v ∈ f y ↔ v ∈ f y') := by
    simp only [q, single_meets]
    by_cases a : v ∈ f y <;> by_cases b : v ∈ f y' <;> simp [a, b]
  -- an edge between two vertices with stable sets
  have few {D : Finset V} (hD : D ∈ cliqueSets Gᶜ S) {v w : V} (a : G.Adj v w) :
      ¬ (v ∈ D ∧ w ∈ D) := fun k =>
    ((mem_cliqueSets.1 hD).2 k.1 k.2 a.ne).2 a
  have q2 {v w : V} (a : G.Adj v w) : q {v, w} = (q {v} ^^ q {w}) := by
    have k := few (h.cols.mapsTo hy) a
    have k' := few (h.cols.mapsTo hy') a
    have nd : ∀ D : Finset V, ({v, w} ∩ D).Nonempty ↔ v ∈ D ∨ w ∈ D := fun D => by
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨a, b⟩ := Finset.mem_inter.1 hu
        rcases Finset.mem_insert.1 a with rfl | a
        · exact .inl b
        · rw [Finset.mem_singleton.1 a] at b; exact .inr b
      · rintro (b | b)
        · exact ⟨v, by simp [b]⟩
        · exact ⟨w, by simp [b]⟩
    simp only [q, nd, single_meets]
    by_cases a1 : v ∈ f y <;> by_cases a2 : w ∈ f y <;> by_cases a3 : v ∈ f y' <;>
      by_cases a4 : w ∈ f y' <;> simp_all
  have s : ∀ C ∈ cliqueSets G S, C ≠ e x → ∀ C' ∈ cliqueSets G S, C' ≠ e x → q C = q C' := by
    intro C hC nC C' hC' nC'
    obtain ⟨a, ha, rfl⟩ := h.rows.surjOn hC
    obtain ⟨b, hb, rfl⟩ := h.rows.surjOn hC'
    exact s a ((hX _).2 ⟨fun k => nC (by rw [k]), ha⟩) b
      ((hX _).2 ⟨fun k => nC' (by rw [k]), hb⟩)
  have n : ∃ C ∈ cliqueSets G S, C ≠ e x ∧ q C ≠ q (e x) := by
    by_contra no
    push Not at no
    apply n
    have all : ∀ a ∈ X, q (e a) = q (e x) := fun a ha => by
      by_cases k : e a = e x
      · rw [k]
      · exact no _ (h.rows.mapsTo ha) k
    intro a ha b hb
    exact (all a ha).trans (all b hb).symm
  obtain ⟨C, hC, nC, ne⟩ := n
  by_cases zero : e x = ∅
  · right
    rw [zero, q0] at ne
    have t : q C = true := by simpa using ne
    have all : ∀ C' ∈ cliqueSets G S, C' ≠ ∅ → q C' = true := fun C' hC' k => by
      rw [← t]; exact s C' hC' (by rwa [zero]) C hC nC
    have each : ∀ v ∈ S, q {v} = true := fun v hv => all _ (single_mem G hv) (by simp)
    refine ⟨zero, ?_, ?_, fun w hw => (q1 w).1 (each w hw)⟩
    · by_contra no
      rw [Finset.not_nonempty_iff_eq_empty] at no
      have := (mem_cliqueSets.1 hC).1
      rw [no, Finset.subset_empty] at this
      exact nC (by rw [this, zero])
    · intro v hv w hw a
      have := all _ (pair_mem hv hw a) (by simp)
      rw [q2 a, each v hv, each w hw] at this
      simp at this
  · left
    have all : ∀ C' ∈ cliqueSets G S, C' ≠ e x → q C' = false := fun C' hC' k => by
      rw [← q0]; exact s C' hC' k ∅ (empty_mem G S) (Ne.symm zero)
    have t : q (e x) = true := by
      rw [all C hC nC] at ne; simpa using ne.symm
    obtain ⟨v, hv, tv⟩ : ∃ v ∈ e x, ¬ (v ∈ f y ↔ v ∈ f y') := by
      by_contra no
      push Not at no
      have : e x ∩ f y = e x ∩ f y' := by
        ext v; simp only [Finset.mem_inter]
        exact and_congr_right fun hv => no v hv
      simp only [q, this] at t
      simp at t
    have vS : v ∈ S := (mem_cliqueSets.1 (h.rows.mapsTo hx)).1 hv
    have ev : e x = {v} := by
      by_contra k
      have := all _ (single_mem G vS) (Ne.symm k)
      rw [(q1 v).2 tv] at this
      simp at this
    have off : ∀ w ∈ S, w ≠ v → q {w} = false := fun w hw k =>
      all _ (single_mem G hw) (by rw [ev]; simpa using k)
    refine ⟨v, vS, ev, fun w hw a => ?_, fun w hw => ⟨fun k => ?_, ?_⟩⟩
    · have := all _ (pair_mem vS hw a) (by
        rw [ev]; intro k
        have : w ∈ ({v} : Finset V) := by rw [← k]; simp
        exact a.ne (Finset.mem_singleton.1 this).symm)
      rw [q2 a, (q1 v).2 tv, off w hw a.ne.symm] at this
      simp at this
    · by_contra ne
      have := off w hw ne
      rw [(q1 w).2 k] at this
      simp at this
    · rintro rfl; exact tv

/-- In the second case another choice of labels gives the row an isolated vertex. -/
theorem apex (h : Labels T X Y G S e f r c) {x : α} (hx : x ∈ X) {X' : Finset α}
    (hX : ∀ a, a ∈ X' ↔ a ≠ x ∧ a ∈ X) {y y' : β} (hy : y ∈ Y)
    (hy' : y' ∈ Y) (s : Same T X' y y') (n : ¬ Same T X y y') :
    ∃ v ∈ S, (∀ w ∈ S, ¬ G.Adj v w) ∧ ∃ e' f' c', Labels T X Y G S e' f' r c' ∧ e' x = {v} := by
  rcases h.exceptional hx hX hy hy' s n with ⟨v, hv, ev, iso, -⟩ | ⟨ex, ⟨v, hv⟩, no, -⟩
  · exact ⟨v, hv, iso, e, f, c, h, ev⟩
  refine ⟨v, hv, no v hv, ?_⟩
  -- the cliques are the empty set and the singletons
  have cliques : ∀ C : Finset V, C ∈ cliqueSets G S ↔ C = ∅ ∨ ∃ w ∈ S, C = {w} := by
    intro C
    constructor
    · intro hC
      obtain ⟨sub, cl⟩ := mem_cliqueSets.1 hC
      rcases C.eq_empty_or_nonempty with k | ⟨w, hw⟩
      · exact .inl k
      · refine .inr ⟨w, sub hw, Finset.eq_singleton_iff_unique_mem.2 ⟨hw, fun u hu => ?_⟩⟩
        by_contra ne
        exact no u (sub hu) w (sub hw) (cl hu hw ne)
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact empty_mem _ _
      · exact single_mem _ hw
  have stable : ∀ D : Finset V, D ∈ cliqueSets Gᶜ S ↔ D ⊆ S := fun D =>
    mem_cliqueSets.trans ⟨fun k => k.1, fun k => ⟨k, fun a ha b hb ne =>
      ⟨ne, no a (k ha) b (k hb)⟩⟩⟩
  let g : Finset V → Finset V := fun C => if C = ∅ then {v} else if C = {v} then ∅ else C
  let k : Finset V → Finset V := fun D => if v ∈ D then insert v (S \ D) else D
  have gg : ∀ C, g (g C) = C := by
    intro C
    by_cases a : C = ∅
    · simp [g, a]
    · by_cases b : C = {v}
      · simp [g, b]
      · simp [g, a, b]
  have kk : ∀ D ⊆ S, k (k D) = D := by
    intro D hD
    by_cases a : v ∈ D
    · simp only [k, a, if_true, Finset.mem_insert_self]
      ext w
      simp only [Finset.mem_insert, Finset.mem_sdiff]
      by_cases b : w = v
      · simp [b, a]
      · constructor
        · rintro (q | ⟨q, q'⟩)
          · exact absurd q b
          · by_contra z; exact q' (.inr ⟨q, z⟩)
        · intro z; exact .inr ⟨hD z, fun q => by rcases q with q | q; exacts [b q, q.2 z]⟩
    · simp [k, a]
  have gm : ∀ C ∈ cliqueSets G S, g C ∈ cliqueSets G S := by
    intro C hC
    simp only [g]
    split_ifs
    · exact single_mem _ hv
    · exact empty_mem _ _
    · exact hC
  have km : ∀ D ⊆ S, k D ⊆ S := by
    intro D hD
    simp only [k]
    split_ifs with a
    · exact Finset.insert_subset hv Finset.sdiff_subset
    · exact hD
  refine ⟨fun a => g (e a), fun b => k (f b), fun b => c b ^^ decide (v ∈ f b), ⟨?_, ?_, ?_⟩, ?_⟩
  · refine BijOn.comp (g := g) (t := (cliqueSets G S : Set (Finset V))) ?_ h.rows
    exact ⟨fun C hC => gm C hC, fun C _ D _ q => by rw [← gg C, ← gg D, q],
      fun C hC => ⟨g C, gm C hC, gg C⟩⟩
  · refine BijOn.comp (g := k) (t := (cliqueSets Gᶜ S : Set (Finset V))) ?_ h.cols
    refine ⟨fun C hC => (stable _).2 (km C ((stable C).1 hC)), fun C hC D hD q => ?_,
      fun C hC => ⟨k C, (stable _).2 (km C ((stable C).1 hC)), kk C ((stable C).1 hC)⟩⟩
    rw [← kk C ((stable C).1 hC), ← kk D ((stable D).1 hD), q]
  · intro a ha b hb
    rw [h.value a ha b hb]
    rcases (cliques (e a)).1 (h.rows.mapsTo ha) with q | ⟨w, hw, q⟩
    · simp only [q, g, if_true, single_meets, k]
      by_cases z : v ∈ f b <;> simp [z]
    · by_cases wv : w = v
      · subst wv
        simp only [q, g, single_meets]
        by_cases z : w ∈ f b <;> simp [z]
      · have : g {w} = {w} := by simp [g, wv]
        simp only [q, this, single_meets, k]
        by_cases z : v ∈ f b <;> by_cases z' : w ∈ f b <;> simp [z, z', wv, hw]
  · simp [g, ex]

end Labels
end SignProjection.Reconstruct
