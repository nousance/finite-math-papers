module

public import Review.ProductReconstructionProof.Steps
public import Review.ProductQuotaProof.Classes
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! # The program that recovers a graph from its table -/

namespace SignProjection.Reconstruct

open Set SignProjection.Front SignProjection.Quota

section Definitions
variable {α β : Type}

instance (T : α → β → Bool) (X : Finset α) (y y' : β) : Decidable (Same T X y y') :=
  inferInstanceAs (Decidable (∀ x ∈ X, ∀ x' ∈ X, (T x y ^^ T x y') = (T x' y ^^ T x' y')))

variable [LinearOrder α] [LinearOrder β]

/-- The rows such that two columns differ up to sign in this row alone. -/
def apexes (T : α → β → Bool) (X : Finset α) (Y : Finset β) : Finset α :=
  X.filter fun x => ∃ y ∈ Y, ∃ y' ∈ Y, Same T (X.erase x) y y' ∧ ¬ Same T X y y'

/-- The first one of the columns that agree with `y` up to sign. -/
def first (T : α → β → Bool) (X : Finset α) (Y : Finset β) (y : β) : β :=
  if h : (Y.filter fun y' => Same T X y' y).Nonempty then
    (Y.filter fun y' => Same T X y' y).min' h else y

/-- Whether the column has the other sign. -/
def turned (T : α → β → Bool) (X : Finset α) (Y : Finset β) (y : β) : Bool :=
  decide (∃ x ∈ X, T x y ≠ T x (first T X Y y))

/-- A word, a set for each row, a set for each column, and the signs of rows and columns. -/
abbrev Model (α β : Type) := List Bool × (α → Finset ℕ) × (β → Finset ℕ) × (α → Bool) × (β → Bool)

/-- The model for the transposed table. -/
def Model.swap (M : Model α β) : Model β α :=
  (M.1.map not, M.2.2.1, M.2.1, M.2.2.2.2, M.2.2.2.1)

/-- Put back the row `x` and all columns, with a new isolated vertex. -/
def extend (T : α → β → Bool) (X : Finset α) (Y : Finset β) (x : α) (M : Model α β) :
    Model α β :=
  let c : β → Bool := fun y => turned T X Y y ^^ M.2.2.2.2 (first T X Y y)
  (M.1 ++ [false], Function.update M.2.1 x {M.1.length},
    fun y => if (T x y ^^ c y) = true then insert M.1.length (M.2.2.1 (first T X Y y))
      else M.2.2.1 (first T X Y y),
    Function.update M.2.2.2.1 x false, c)

end Definitions

/-- Find a row, delete it, keep the first column of each class, and go on. If there is no such
row, exchange rows and columns. -/
def recover : ℕ → {α β : Type} → [LinearOrder α] → [LinearOrder β] → (α → β → Bool) →
    Finset α → Finset β → Option (Model α β)
  | 0, _, _, _, _, _, _, _ => none
  | n + 1, _, _, _, _, T, X, Y =>
    if X.card = 1 ∧ Y.card = 1 then
      some ([], fun _ => ∅, fun _ => ∅, fun x => decide (∃ y ∈ Y, T x y = true), fun _ => false)
    else if h : (apexes T X Y).Nonempty then
      let x := (apexes T X Y).min' h
      let X' := X.erase x
      (recover n T X' (Y.image (first T X' Y))).map (extend T X' Y x)
    else if h : (apexes (fun y x => T x y) Y X).Nonempty then
      let y := (apexes (fun y x => T x y) Y X).min' h
      let Y' := Y.erase y
      ((recover n (fun y x => T x y) Y' (X.image (first (fun y x => T x y) Y' X))).map
        (extend (fun y x => T x y) Y' X y)).map Model.swap
    else none

variable {α β V : Type} [LinearOrder α] [LinearOrder β] {T : α → β → Bool} {X : Finset α}
  {Y : Finset β}

theorem first_spec {y : β} (hy : y ∈ Y) :
    first T X Y y ∈ Y ∧ Same T X (first T X Y y) y := by
  have ne : (Y.filter fun y' => Same T X y' y).Nonempty :=
    ⟨y, Finset.mem_filter.2 ⟨hy, Same.refl _ _ _⟩⟩
  have := Finset.min'_mem _ ne
  rw [first, dif_pos ne]
  exact Finset.mem_filter.1 this

theorem first_eq {y y' : β} (s : Same T X y y') : first T X Y y = first T X Y y' ∨
    ¬ (Y.filter fun z => Same T X z y).Nonempty := by
  by_cases ne : (Y.filter fun z => Same T X z y).Nonempty
  · left
    have : (Y.filter fun z => Same T X z y) = Y.filter fun z => Same T X z y' := by
      refine Finset.filter_congr fun z _ => ⟨fun k => k.trans s, fun k => k.trans s.symm⟩
    simp only [first, this]
    rw [this] at ne
    rw [dif_pos ne, dif_pos ne]
  · exact .inr ne

theorem first_same {y y' : β} (hy : y ∈ Y) (s : Same T X y y') :
    first T X Y y = first T X Y y' :=
  (first_eq s).resolve_right fun k => k ⟨y, Finset.mem_filter.2 ⟨hy, Same.refl _ _ _⟩⟩

theorem turned_spec {y : β} (hy : y ∈ Y) {x : α} (hx : x ∈ X) :
    T x y = (T x (first T X Y y) ^^ turned T X Y y) := by
  have s := (first_spec (T := T) (X := X) hy).2
  by_cases k : ∃ x ∈ X, T x y ≠ T x (first T X Y y)
  · have t : turned T X Y y = true := decide_eq_true k
    obtain ⟨a, ha, ne⟩ := k
    have := s x hx a ha
    rw [t]
    revert this ne
    cases T x y <;> cases T x (first T X Y y) <;> cases T a y <;>
      cases T a (first T X Y y) <;> simp
  · have t : turned T X Y y = false := decide_eq_false k
    push Not at k
    rw [t, k x hx, Bool.xor_false]

/-- The graph of a word on all natural numbers. -/
abbrev wordGraph (w : List Bool) : SimpleGraph ℕ := numbers (places w)

theorem places_snoc (w : List Bool) (b : Bool) {i : ℕ} (hi : i < w.length) :
    i ∈ places (w ++ [b]) ↔ i ∈ places w := by
  simp [places, List.getElem?_append_left hi]

theorem places_last (w : List Bool) (b : Bool) : w.length ∈ places (w ++ [b]) ↔ b = true := by
  simp [places]

theorem places_not (w : List Bool) {i : ℕ} (hi : i < w.length) :
    i ∈ places (w.map not) ↔ i ∉ places w := by
  simp only [places, mem_setOf_eq, List.getElem?_map, List.getElem?_eq_getElem hi]
  cases w[i] <;> simp

theorem graph_snoc (w : List Bool) (b : Bool) : ∀ v ∈ Finset.range w.length,
    ∀ u ∈ Finset.range w.length, (wordGraph w).Adj v u ↔ (wordGraph (w ++ [b])).Adj v u :=
  fun v hv u hu => and_congr_right fun _ =>
    (places_snoc w b (max_lt (Finset.mem_range.1 hv) (Finset.mem_range.1 hu))).symm

theorem graph_not (w : List Bool) : ∀ v ∈ Finset.range w.length,
    ∀ u ∈ Finset.range w.length, (wordGraph w)ᶜ.Adj v u ↔ (wordGraph (w.map not)).Adj v u := by
  intro v hv u hu
  rw [SimpleGraph.compl_adj]
  refine and_congr_right fun ne => ?_
  have m := max_lt (Finset.mem_range.1 hv) (Finset.mem_range.1 hu)
  rw [show max v u ∈ places (w.map not) ↔ _ from places_not w m]
  exact ⟨fun k z => k ⟨ne, z⟩, fun k z => k z.2⟩

/-- What a correct answer is. -/
def Good (T : α → β → Bool) (X : Finset α) (Y : Finset β) (M : Model α β) : Prop :=
  Labels T X Y (wordGraph M.1) (Finset.range M.1.length) M.2.1 M.2.2.1 M.2.2.2.1 M.2.2.2.2

theorem Good.swap {M : Model α β} (g : Good T X Y M) :
    Good (fun y x => T x y) Y X M.swap := by
  have := (Labels.transpose g).congr (graph_not M.1)
  unfold Good Model.swap
  simpa using this

theorem image_first {X' : Finset α} : (Y.image (first T X' Y)) ⊆ Y ∧
    (∀ y ∈ Y, ∃ y' ∈ Y.image (first T X' Y), Same T X' y' y) ∧
    ∀ y ∈ Y.image (first T X' Y), ∀ y' ∈ Y.image (first T X' Y), Same T X' y y' → y = y' := by
  refine ⟨fun y hy => ?_, fun y hy => ⟨_, Finset.mem_image_of_mem _ hy, (first_spec hy).2⟩, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact (first_spec hz).1
  · intro y hy y' hy' s
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hy'
    exact first_same hz (((first_spec hz).2.symm.trans s).trans (first_spec hz').2)

variable {G : SimpleGraph V} {S : Finset V} {e : α → Finset V} {f : β → Finset V}
  {r : α → Bool} {c : β → Bool}

theorem mem_apexes {x : α} : x ∈ apexes T X Y ↔ x ∈ X ∧ ∃ y ∈ Y, ∃ y' ∈ Y,
    Same T (X.erase x) y y' ∧ ¬ Same T X y y' := Finset.mem_filter

/-- Any row that the test finds leads to the table of a graph without an isolated vertex. -/
theorem any_choice (h : Labels T X Y G S e f r c) {x : α} (hx : x ∈ apexes T X Y) :
    ∃ v ∈ S, (∀ w ∈ S, ¬ G.Adj v w) ∧ ∃ S' : Finset V, (∀ w, w ∈ S' ↔ w ≠ v ∧ w ∈ S) ∧
      ∃ e' f' r' c',
        Labels T (X.erase x) (Y.image (first T (X.erase x) Y)) G S' e' f' r' c' ∧
          Y.card = 2 * (Y.image (first T (X.erase x) Y)).card := by
  classical
  obtain ⟨hx, y, hy, y', hy', s, n⟩ := mem_apexes.1 hx
  have hX : ∀ a, a ∈ X.erase x ↔ a ≠ x ∧ a ∈ X := fun a => Finset.mem_erase
  obtain ⟨v, hv, iso, e', f', c', l, ev⟩ := h.apex hx hX hy hy' s n
  obtain ⟨sub, all, one⟩ := image_first (T := T) (X' := X.erase x) (Y := Y)
  have d := l.delete hx ev hv iso hX sub all one
  refine ⟨v, hv, iso, _, fun w => Finset.mem_erase, _, _, _, _, d, ?_⟩
  rw [d.card_cols, h.card_cols]
  conv_lhs => rw [← Finset.insert_erase hv]
  exact cl_join Gᶜ (Finset.notMem_erase _ _) fun w hw =>
    ⟨fun k => Finset.ne_of_mem_erase hw k.symm, iso w (Finset.mem_of_mem_erase hw)⟩

theorem some_choice (h : Labels T X Y G S e f r c) {v : V} (hv : v ∈ S)
    (iso : ∀ w ∈ S, ¬ G.Adj v w) : (apexes T X Y).Nonempty := by
  obtain ⟨x, hx, y, hy, y', hy', s, n⟩ := h.exists_pair hv iso
  exact ⟨x, mem_apexes.2 ⟨hx, y, hy, y', hy', s _ fun a => Finset.mem_erase, n⟩⟩

/-- Restoring what was deleted. -/
theorem good_extend (h : Labels T X Y G S e f r c) {x : α} (hx : x ∈ X)
    (double : Y.card = 2 * (Y.image (first T (X.erase x) Y)).card) {M : Model α β}
    (g : Good T (X.erase x) (Y.image (first T (X.erase x) Y)) M) :
    Good T X Y (extend T (X.erase x) Y x M) := by
  have k : (M.1 ++ [false]).length = M.1.length + 1 := by simp
  refine (Labels.congr g (graph_snoc M.1 false)).restore (z := M.1.length)
    (first := first T (X.erase x) Y) (fl := turned T (X.erase x) Y) hx
    (fun a => Finset.mem_erase) Finset.notMem_range_self (fun w => ?_) (fun w hw a => ?_) double
    (fun y hy y' hy' s => h.distinct hy hy' s) (fun y hy => Finset.mem_image_of_mem _ hy)
    (fun y hy a ha => turned_spec hy ha) (Function.update_self _ _ _)
    (fun a ha => Function.update_of_ne ha _ _) (Function.update_self _ _ _)
    (fun a ha => Function.update_of_ne ha _ _) (fun y => rfl) (fun y w => ?_)
  · change w ∈ Finset.range (M.1 ++ [false]).length ↔ _
    rw [k, Finset.range_add_one, Finset.mem_insert]
  · have lt := Finset.mem_range.1 hw
    have := a.2
    rw [max_eq_left lt.le] at this
    simpa using (places_last M.1 false).1 this
  · change w ∈ (if _ then _ else _) ↔ _
    split_ifs with q
    · rw [Finset.mem_insert]
      exact ⟨fun k => k.elim (fun k => .inr ⟨k, q⟩) .inl, fun k => k.elim .inr fun k => .inl k.1⟩
    · exact ⟨.inl, fun k => k.elim id fun k => absurd k.2 q⟩

/-- The program is correct on the tables of threshold graphs. -/
theorem recover_good (n : ℕ) : ∀ {α β : Type} [LinearOrder α] [LinearOrder β]
    {T : α → β → Bool} {X : Finset α} {Y : Finset β} {G : SimpleGraph V} {S : Finset V}
    {e : α → Finset V} {f : β → Finset V} {r : α → Bool} {c : β → Bool},
    Labels T X Y G S e f r c → Peel G S → S.card < n →
    ∃ M, recover n T X Y = some M ∧ M.1.length = S.card ∧ Good T X Y M := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; omega
  | succ n ih =>
    intro α β _ _ T X Y G S e f r c h p lt
    -- the step for a table with a suitable row
    have step {α β : Type} [LinearOrder α] [LinearOrder β] {T : α → β → Bool} {X : Finset α}
        {Y : Finset β} {G : SimpleGraph V} {e : α → Finset V} {f : β → Finset V} {r : α → Bool}
        {c : β → Bool} (h : Labels T X Y G S e f r c) (p : Peel G S) {x : α}
        (hx : x ∈ apexes T X Y) : ∃ M, recover n T (X.erase x)
          (Y.image (first T (X.erase x) Y)) = some M ∧
          (extend T (X.erase x) Y x M).1.length = S.card ∧
            Good T X Y (extend T (X.erase x) Y x M) := by
      obtain ⟨v, hv, -, S', hS, e', f', r', c', l, double⟩ := any_choice h hx
      have card : S'.card + 1 = S.card := by
        classical
        have : S' = S.erase v := by ext w; rw [hS, Finset.mem_erase]
        rw [this, Finset.card_erase_add_one hv]
      obtain ⟨M, eq, len, g⟩ := ih l (p.mono fun w hw => ((hS w).1 hw).2) (by omega)
      refine ⟨M, eq, ?_, good_extend h (mem_apexes.1 hx).1 double g⟩
      change (M.1 ++ [false]).length = _
      rw [List.length_append, len]; simpa using card
    by_cases one : X.card = 1 ∧ Y.card = 1
    · have zero := h.trivial_iff.1 one
      subst zero
      rw [recover, if_pos one]
      refine ⟨_, rfl, rfl, ?_⟩
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 one.1
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 one.2
      have q (K : SimpleGraph ℕ) : cliqueSets K (Finset.range ([] : List Bool).length) = {∅} := by
        ext C; rw [mem_cliqueSets]
        simp only [List.length_nil, Finset.range_zero, Finset.subset_empty, Finset.mem_singleton]
        exact and_iff_left_of_imp fun k => by simp [k]
      have b1 {γ : Type} (z : γ) : BijOn (fun _ : γ => (∅ : Finset ℕ)) ({z} : Finset γ)
          (({∅} : Finset (Finset ℕ)) : Set (Finset ℕ)) := by simp
      refine ⟨by rw [q]; exact b1 a, by rw [q]; exact b1 b, fun x hx y hy => ?_⟩
      rw [Finset.mem_singleton] at hx hy
      subst hx hy
      have z : ¬ ((∅ : Finset ℕ) ∩ ∅).Nonempty := by simp
      simp only [Finset.mem_singleton, exists_eq_left, Bool.decide_eq_true, Bool.xor_false]
      rw [decide_eq_false fun k => z (by convert k), Bool.xor_false]
    · have ne : S.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; exact fun k => one (h.trivial_iff.2 k)
      rw [recover, if_neg one]
      by_cases a : (apexes T X Y).Nonempty
      · rw [dif_pos a]
        obtain ⟨M, eq, len, g⟩ := step h p (Finset.min'_mem _ a)
        exact ⟨_, by simp only [eq, Option.map_some], len, g⟩
      · have b : (apexes (fun y x => T x y) Y X).Nonempty := by
          obtain ⟨v, hv, k | k⟩ := p S subset_rfl ne
          · exact absurd (some_choice h hv k) a
          · exact some_choice h.transpose hv fun w hw z => z.2 (k w hw z.1.symm)
        rw [dif_neg a, dif_pos b]
        obtain ⟨M, eq, len, g⟩ := step h.transpose p.compl (Finset.min'_mem _ b)
        refine ⟨_, by simp only [eq, Option.map_some], ?_, g.swap⟩
        rw [← len]
        simp [Model.swap]

end SignProjection.Reconstruct
