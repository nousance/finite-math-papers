module

public import Review.ProductReconstructionProof.Final

@[expose] public section

/-! # The number of labellings of a table

A labelling gives a set to each row and column, and signs. The number of labellings of a table
by the same graph is twice the order of its symmetry group. Deleting the row of an isolated
vertex gives a recursion. -/

namespace SignProjection.Boundary

open Set SignProjection.Front SignProjection.Reconstruct
open scoped Classical

variable {α β V : Type} {T : α → β → Bool} {X X' : Finset α} {Y Y' : Finset β}
  {G : SimpleGraph V} {S : Finset V}
  {e : α → Finset V} {f : β → Finset V} {r : α → Bool} {c : β → Bool}

abbrev Data (α β V : Type) := (α → Finset V) × (β → Finset V) × (α → Bool) × (β → Bool)

/-- All labellings. The values outside the rows and columns are fixed. -/
def Lab (T : α → β → Bool) (X : Finset α) (Y : Finset β) (G : SimpleGraph V) (S : Finset V) :
    Set (Data α β V) :=
  {p | Labels T X Y G S p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ (∀ a ∉ X, p.1 a = ∅ ∧ p.2.2.1 a = false) ∧
    ∀ b ∉ Y, p.2.1 b = ∅ ∧ p.2.2.2 b = false}

def Isolated (G : SimpleGraph V) (S : Finset V) (v : V) : Prop := ∀ w ∈ S, ¬ G.Adj v w

/-- The rows that can be deleted. -/
def Apex (T : α → β → Bool) (X : Finset α) (Y : Finset β) (x : α) : Prop :=
  x ∈ X ∧ ∃ y ∈ Y, ∃ y' ∈ Y,
    (∀ X' : Finset α, (∀ a, a ∈ X' ↔ a ≠ x ∧ a ∈ X) → Same T X' y y') ∧ ¬ Same T X y y'

/-- The number of sets that can label a deleted row. -/
noncomputable def ends (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (S.filter (Isolated G S)).card + if ∀ v ∈ S, Isolated G S v then 1 else 0

theorem Labels.fix [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    (h : Labels T X Y G S e f r c) :
    ((fun a => if a ∈ X then e a else ∅), (fun b => if b ∈ Y then f b else ∅),
      (fun a => if a ∈ X then r a else false), fun b => if b ∈ Y then c b else false) ∈
        Lab T X Y G S := by
  refine ⟨⟨?_, ?_, fun x hx y hy => ?_⟩, fun a ha => ?_, fun b hb => ?_⟩
  · exact h.rows.congr fun a ha => (if_pos (Finset.mem_coe.1 ha)).symm
  · exact h.cols.congr fun a ha => (if_pos (Finset.mem_coe.1 ha)).symm
  · simp only [if_pos hx, if_pos hy]; exact h.value x hx y hy
  · simp only [if_neg ha, and_self]
  · simp only [if_neg hb, and_self]

theorem _root_.SignProjection.Reconstruct.Labels.at_empty (h : Labels T X Y G S e f r c) {x : α}
    {y : β} (hx : x ∈ X) (hy : y ∈ Y) (ex : e x = ∅) : T x y = (r x ^^ c y) := by
  rw [h.value x hx y hy, decide_eq_false (by rw [ex]; simp), Bool.xor_false]

theorem _root_.SignProjection.Reconstruct.Labels.at_single (h : Labels T X Y G S e f r c) {x : α}
    {y : β} {v : V} (hx : x ∈ X) (hy : y ∈ Y) (ex : e x = {v}) :
    T x y = (r x ^^ c y ^^ decide (v ∈ f y)) := by
  rw [h.value x hx y hy]
  congr 1
  rw [decide_eq_decide, ex, single_meets]

theorem _root_.SignProjection.Reconstruct.Labels.neg (h : Labels T X Y G S e f r c) :
    Labels T X Y G S e f (fun a => !r a) fun b => !c b :=
  ⟨h.rows, h.cols, fun x hx y hy => by rw [h.value x hx y hy]; cases r x <;> cases c y <;> rfl⟩

/-- Images of cliques. -/
theorem image_bij {W : Type} {H : SimpleGraph W} {R : Finset W} (π : V → W) (b : BijOn π S R)
    (adj : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w ↔ H.Adj (π v) (π w)) :
    BijOn (fun C : Finset V => C.image π) (cliqueSets G S) (cliqueSets H R) := by
  refine ⟨fun C hC => ?_, fun C hC D hD q => ?_, fun C hC => ?_⟩
  · obtain ⟨s, k⟩ := mem_cliqueSets.1 hC
    refine mem_cliqueSets.2 ⟨fun w hw => ?_, fun u hu w hw ne => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      exact b.mapsTo (s hv)
    · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
      exact (adj u' (s hu') w' (s hw')).1 (k hu' hw' fun q => ne (by rw [q]))
  · have s := (mem_cliqueSets.1 hC).1
    have s' := (mem_cliqueSets.1 hD).1
    have q : C.image π = D.image π := q
    ext v
    constructor
    · intro hv
      obtain ⟨w, hw, eq⟩ := Finset.mem_image.1 (q ▸ Finset.mem_image_of_mem π hv)
      rwa [← b.injOn (s' hw) (s hv) eq]
    · intro hv
      obtain ⟨w, hw, eq⟩ := Finset.mem_image.1 (q.symm ▸ Finset.mem_image_of_mem π hv)
      rwa [← b.injOn (s hw) (s' hv) eq]
  · obtain ⟨s, k⟩ := mem_cliqueSets.1 hC
    refine ⟨S.filter fun v => π v ∈ C, mem_cliqueSets.2 ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
    · intro u hu w hw ne
      obtain ⟨u1, u2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
      obtain ⟨w1, w2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
      exact (adj u u1 w w1).2 (k u2 w2 fun q => ne (b.injOn u1 w1 q))
    · ext w
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨-, hv⟩, rfl⟩; exact hv
      · intro hw
        obtain ⟨v, hv, rfl⟩ := b.surjOn (s hw)
        exact ⟨v, ⟨hv, hw⟩, rfl⟩

theorem adj_compl {W : Type} {H : SimpleGraph W} {R : Finset W} {π : V → W} (b : BijOn π S R)
    (adj : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w ↔ H.Adj (π v) (π w)) :
    ∀ v ∈ S, ∀ w ∈ S, Gᶜ.Adj v w ↔ Hᶜ.Adj (π v) (π w) := fun v hv w hw => by
  rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, adj v hv w hw, ne_eq, ne_eq,
    b.injOn.eq_iff hv hw]

theorem image_meets {W : Type} {π : V → W} (inj : InjOn π S) {C D : Finset V} (s : C ⊆ S)
    (s' : D ⊆ S) : (C.image π ∩ D.image π).Nonempty ↔ (C ∩ D).Nonempty := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨a1, a2⟩ := Finset.mem_inter.1 hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 a1
    obtain ⟨u, hu, q⟩ := Finset.mem_image.1 a2
    rw [inj (s' hu) (s hv) q] at hu
    exact ⟨v, Finset.mem_inter.2 ⟨hv, hu⟩⟩
  · rintro ⟨v, hv⟩
    obtain ⟨a1, a2⟩ := Finset.mem_inter.1 hv
    exact ⟨π v, Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ a1, Finset.mem_image_of_mem _ a2⟩⟩

/-- Another name for the vertices. -/
theorem relabel {W : Type} {H : SimpleGraph W} {R : Finset W} (π : V → W)
    (h : Labels T X Y G S e f r c) (b : BijOn π S R)
    (adj : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w ↔ H.Adj (π v) (π w)) :
    Labels T X Y H R (fun a => (e a).image π) (fun b => (f b).image π) r c := by
  refine ⟨(image_bij π b adj).comp h.rows, (image_bij π b (adj_compl b adj)).comp h.cols,
    fun x hx y hy => ?_⟩
  rw [h.value x hx y hy]
  congr 1
  rw [decide_eq_decide]
  exact (image_meets b.injOn (mem_cliqueSets.1 (h.rows.mapsTo hx)).1
    (mem_cliqueSets.1 (h.cols.mapsTo hy)).1).symm

/-- Back to the old names. -/
theorem unlabel {W : Type} {H : SimpleGraph W} {R : Finset W} (π : V → W) {e : α → Finset W}
    {f : β → Finset W} (h : Labels T X Y H R e f r c) (b : BijOn π S R)
    (adj : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w ↔ H.Adj (π v) (π w)) :
    Labels T X Y G S (fun a => S.filter fun v => π v ∈ e a) (fun a => S.filter fun v => π v ∈ f a)
      r c := by
  have inv {G : SimpleGraph V} {H : SimpleGraph W}
      (adj : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w ↔ H.Adj (π v) (π w)) :
      BijOn (fun C : Finset W => S.filter fun v => π v ∈ C) (cliqueSets H R) (cliqueSets G S) := by
    have k := image_bij π b adj
    have l : ∀ C ∈ cliqueSets G S, (S.filter fun v => π v ∈ C.image π) = C := by
      intro C hC
      have s := (mem_cliqueSets.1 hC).1
      ext v
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hv, m⟩
        obtain ⟨w, hw, eq⟩ := Finset.mem_image.1 m
        rwa [← b.injOn (s hw) hv eq]
      · exact fun hv => ⟨s hv, Finset.mem_image_of_mem _ hv⟩
    refine ⟨fun C hC => ?_, fun C hC D hD q => ?_, fun C hC => ⟨C.image π, k.mapsTo hC, l C hC⟩⟩
    · obtain ⟨C₁, h₁, rfl⟩ := k.surjOn hC
      change (S.filter fun v => π v ∈ C₁.image π) ∈ _
      rw [l C₁ h₁]; exact h₁
    · obtain ⟨C₁, h₁, rfl⟩ := k.surjOn hC
      obtain ⟨D₁, h₂, rfl⟩ := k.surjOn hD
      change (S.filter fun v => π v ∈ C₁.image π) = S.filter fun v => π v ∈ D₁.image π at q
      rw [l C₁ h₁, l D₁ h₂] at q
      rw [q]
  have im : ∀ C ⊆ R, (S.filter fun v => π v ∈ C).image π = C := fun C hC => by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨-, hv⟩, rfl⟩; exact hv
    · intro hw
      obtain ⟨v, hv, rfl⟩ := b.surjOn (hC hw)
      exact ⟨v, ⟨hv, hw⟩, rfl⟩
  refine ⟨(inv adj).comp h.rows, (inv (adj_compl b adj)).comp h.cols, fun x hx y hy => ?_⟩
  rw [h.value x hx y hy]
  congr 1
  rw [decide_eq_decide, ← image_meets b.injOn (Finset.filter_subset _ _) (Finset.filter_subset _ _),
    im _ (mem_cliqueSets.1 (h.rows.mapsTo hx)).1, im _ (mem_cliqueSets.1 (h.cols.mapsTo hy)).1]

/-- Every row that can be deleted is the row of a given isolated vertex for some labelling. -/
theorem move (h : Labels T X Y G S e f r c) {v : V} (hv : v ∈ S) (iso : Isolated G S v) {x : α}
    (hx : Apex T X Y x) : ∃ e' f' c', Labels T X Y G S e' f' r c' ∧ e' x = {v} := by
  obtain ⟨xX, y, hy, y', hy', s, n⟩ := hx
  obtain ⟨u, hu, isoU, e', f', c', l, eu⟩ := h.apex xX (X' := X.erase x)
    (fun a => Finset.mem_erase) hy hy' (s _ fun a => Finset.mem_erase) n
  have bij : BijOn (Equiv.swap u v) (S : Set V) S := by
    refine ⟨fun w hw => ?_, (Equiv.injective _).injOn, fun w hw => ⟨Equiv.swap u v w, ?_, by simp⟩⟩
    · by_cases a : w = u
      · rw [a, Equiv.swap_apply_left]; exact hv
      · by_cases b : w = v
        · rw [b, Equiv.swap_apply_right]; exact hu
        · rw [Equiv.swap_apply_of_ne_of_ne a b]; exact hw
    · by_cases a : w = u
      · rw [a, Equiv.swap_apply_left]; exact hv
      · by_cases b : w = v
        · rw [b, Equiv.swap_apply_right]; exact hu
        · rw [Equiv.swap_apply_of_ne_of_ne a b]; exact hw
  have adj : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b ↔ G.Adj (Equiv.swap u v a) (Equiv.swap u v b) := by
    intro a ha b hb
    have none (z : V) (hz : z ∈ S) (iz : Isolated G S z) (w : V) (hw : w ∈ S) :
        ¬ G.Adj z w ∧ ¬ G.Adj w z := ⟨iz w hw, fun k => iz w hw k.symm⟩
    have move (z : V) (hz : z ∈ S) : z = u ∨ z = v →
        Isolated G S z ∧ Isolated G S (Equiv.swap u v z) ∧ Equiv.swap u v z ∈ S := by
      rintro (rfl | rfl)
      · rw [Equiv.swap_apply_left]; exact ⟨isoU, iso, hv⟩
      · rw [Equiv.swap_apply_right]; exact ⟨iso, isoU, hu⟩
    by_cases a1 : a = u ∨ a = v
    · obtain ⟨p, q, m⟩ := move a ha a1
      exact iff_of_false (p b hb) (q _ (bij.mapsTo hb))
    · by_cases b1 : b = u ∨ b = v
      · obtain ⟨p, q, m⟩ := move b hb b1
        exact iff_of_false (fun k => p a ha k.symm) fun k => q _ (bij.mapsTo ha) k.symm
      · push Not at a1 b1
        rw [Equiv.swap_apply_of_ne_of_ne a1.1 a1.2, Equiv.swap_apply_of_ne_of_ne b1.1 b1.2]
  refine ⟨_, _, c', relabel _ l bij adj, ?_⟩
  change (e' x).image _ = _
  rw [eu, Finset.image_singleton, Equiv.swap_apply_left]

/-- The number of rows that can be deleted. -/
theorem apex_card (h : Labels T X Y G S e f r c) (ne : S.Nonempty) :
    (X.filter (Apex T X Y)).card = ends G S := by
  let P : Finset (Finset V) := (S.filter (Isolated G S)).image (fun v => {v}) ∪
    if ∀ v ∈ S, Isolated G S v then {∅} else ∅
  have cP : P.card = ends G S := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Finset.singleton_injective,
      ends]
    · congr 1; split_ifs <;> rfl
    · rw [Finset.disjoint_left]
      intro C h1 h2
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h1
      split_ifs at h2
      · simp at h2
      · simp at h2
  have iff : ∀ x ∈ X, Apex T X Y x ↔ e x ∈ P := by
    intro x hx
    constructor
    · rintro ⟨-, y, hy, y', hy', s, n⟩
      rcases h.exceptional hx (X' := X.erase x) (fun a => Finset.mem_erase) hy hy'
        (s _ fun a => Finset.mem_erase) n with ⟨v, hv, ev, iso, -⟩ | ⟨e0, -, no, -⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hv, iso⟩, ev.symm⟩)
      · refine Finset.mem_union_right _ ?_
        rw [if_pos (show ∀ v ∈ S, Isolated G S v from no), e0]; exact Finset.mem_singleton_self _
    · intro hP
      rcases Finset.mem_union.1 hP with hP | hP
      · obtain ⟨v, hv, ev⟩ := Finset.mem_image.1 hP
        obtain ⟨vS, iso⟩ := Finset.mem_filter.1 hv
        exact ⟨hx, h.pair_at vS iso hx ev.symm⟩
      · split_ifs at hP with no
        · exact ⟨hx, h.pair_empty ne no hx (Finset.mem_singleton.1 hP)⟩
        · simp at hP
  rw [← cP, ← Finset.card_image_of_injOn (s := X.filter (Apex T X Y)) (f := e)
    (h.rows.injOn.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
  congr 1
  ext C
  constructor
  · intro hC
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hx
    exact (iff x a).1 b
  · intro hC
    have mem : C ∈ cliqueSets G S := by
      rcases Finset.mem_union.1 hC with hP | hP
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hP
        exact single_mem G (Finset.mem_filter.1 hv).1
      · split_ifs at hP
        · rw [Finset.mem_singleton.1 hP]; exact empty_mem G S
        · simp at hP
    obtain ⟨x, hx, rfl⟩ := h.rows.surjOn mem
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, (iff x hx).2 hC⟩)

end SignProjection.Boundary
