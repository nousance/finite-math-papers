module

public import Review.ProductBoundaryProof.Recursion

@[expose] public section

/-! # The number of labellings by the graph of a word -/

namespace SignProjection.Boundary

open Set SignProjection.Front SignProjection.Reconstruct SignProjection.Quota
open scoped Classical Nat

/-! ## Runs -/

/-- The lengths of the maximal constant runs. -/
def runs : List Bool → List ℕ
  | [] => []
  | [_] => [1]
  | x :: y :: w => match runs (y :: w) with
    | [] => [1]
    | r :: l => if x = y then (r+1) :: l else 1 :: r :: l

def runProduct : List ℕ → ℕ
  | [] => 1
  | r :: l => (r+1)! * (l.map Nat.factorial).prod

/-- The number `A(w)`. -/
def weight (w : List Bool) : ℕ := 2^w.length * runProduct (runs w)

theorem runs_ne (x : Bool) (w : List Bool) : runs (x :: w) ≠ [] := by
  cases w with
  | nil => simp [runs]
  | cons y w =>
    rw [runs]
    split
    · simp
    · split_ifs <;> simp

theorem runs_replicate (x : Bool) (t : ℕ) : runs (List.replicate (t+1) x) = [t+1] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, List.replicate_succ, runs, ← List.replicate_succ, ih]
    simp

/-- The last run. -/
theorem runs_append (x : Bool) (t : ℕ) : ∀ w : List Bool, w ≠ [] → w.getLast? ≠ some x →
    runs (w ++ List.replicate (t+1) x) = runs w ++ [t+1]
  | [], h, _ => absurd rfl h
  | [y], _, h => by
    have ne : y ≠ x := by simpa using h
    have r := runs_replicate x t
    rw [List.replicate_succ] at r
    rw [List.singleton_append, List.replicate_succ]
    simp [runs, r, ne]
  | y :: z :: w, _, h => by
    have ih := runs_append x t (z :: w) (by simp) (by simpa using h)
    have e : y :: z :: w ++ List.replicate (t+1) x = y :: z :: (w ++ List.replicate (t+1) x) := rfl
    have e' : z :: w ++ List.replicate (t+1) x = z :: (w ++ List.replicate (t+1) x) := rfl
    rw [e, runs, ← e', ih, runs]
    cases q : runs (z :: w) with
    | nil => exact absurd q (runs_ne z w)
    | cons r l => simp only [List.cons_append]; split_ifs <;> simp

theorem runs_not : ∀ w : List Bool, runs (w.map not) = runs w
  | [] => rfl
  | [_] => rfl
  | x :: y :: w => by
    have ih := runs_not (y :: w)
    simp only [List.map_cons, runs] at ih ⊢
    rw [ih]
    cases runs (y :: w) with
    | nil => rfl
    | cons r l => simp

theorem weight_not (w : List Bool) : weight (w.map not) = weight w := by
  rw [weight, weight, runs_not, List.length_map]

theorem product_append (l : List ℕ) (h : l ≠ []) (t : ℕ) :
    runProduct (l ++ [t]) = runProduct l * t ! := by
  cases l with
  | nil => exact absurd rfl h
  | cons r l => simp [runProduct, mul_assoc]

/-- Cut off the last run. -/
theorem last_run (x : Bool) : ∀ w : List Bool, ∃ (u : List Bool) (t : ℕ),
    w = u ++ List.replicate t x ∧ u.getLast? ≠ some x := by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], 0, rfl, by simp⟩
  | append_singleton w y ih =>
    by_cases h : y = x
    · obtain ⟨u, t, rfl, hu⟩ := ih
      exact ⟨u, t+1, by rw [h, List.replicate_succ', List.append_assoc], hu⟩
    · exact ⟨w ++ [y], 0, by simp, by simpa using h⟩

/-- The first two letters are equal. -/
def Two (w : List Bool) : Prop := ∀ x y u, w = x :: y :: u → x = y

/-- The step of the product, for a word that ends with an isolated vertex. -/
theorem weight_step {w : List Bool} (two : Two (w ++ [false])) :
    weight (w ++ [false]) = 2 * ends (wordGraph (w ++ [false])) (Finset.range (w.length+1)) *
      weight w := by
  obtain ⟨u, t, rfl, hu⟩ := last_run false w
  have e : u ++ List.replicate t false ++ [false] = u ++ List.replicate (t+1) false := by
    rw [List.append_assoc, List.replicate_succ']
  rw [e] at two ⊢
  have len : (u ++ List.replicate t false).length + 1 = u.length + (t+1) := by simp; ring
  rw [len]
  set w' := u ++ List.replicate (t+1) false with hw'
  have letter (i : ℕ) (h : u.length ≤ i) : i ∉ places w' := by
    intro k
    have k : w'[i]? = some true := k
    rw [hw', List.getElem?_append_right h, List.getElem?_replicate] at k
    split_ifs at k <;> simp at k
  have adj (i j : ℕ) : (wordGraph w').Adj i j ↔ i ≠ j ∧ max i j ∈ places w' := Iff.rfl
  by_cases empty : u = []
  · -- no edges
    subst empty
    have all : ∀ v ∈ Finset.range (([] : List Bool).length + (t+1)),
        Isolated (wordGraph w') (Finset.range (([] : List Bool).length + (t+1))) v :=
      fun v _ w _ k => letter _ (Nat.zero_le _) k.2
    rw [ends, if_pos all, Finset.filter_true_of_mem all, Finset.card_range, hw']
    simp only [List.nil_append, List.length_nil, Nat.zero_add]
    rw [weight, weight, runs_replicate, List.length_replicate, List.length_replicate]
    cases t with
    | zero => simp [runProduct, runs]
    | succ t =>
      rw [runs_replicate]
      simp only [runProduct, List.map_nil, List.prod_nil, mul_one]
      rw [Nat.factorial_succ (t+1+1), pow_succ 2 (t+1)]
      ring
  · -- the last letter of `u` joins all earlier vertices
    have pos : 0 < u.length := List.length_pos_iff.2 empty
    have last : u.length - 1 ∈ places w' := by
      change w'[u.length-1]? = some true
      rw [hw', List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?]
      rw [List.getLast?_eq_some_getLast empty] at hu ⊢
      cases k : u.getLast empty
      · rw [k] at hu; exact absurd rfl hu
      · rfl
    have long : 2 ≤ u.length := by
      by_contra no
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (by omega : u.length = 1)
      have := two x false (List.replicate t false) (by rw [hw', List.replicate_succ]; rfl)
      subst this
      simp at hu
    have iso : (Finset.range (u.length + (t+1))).filter
        (Isolated (wordGraph w') (Finset.range (u.length + (t+1)))) =
          Finset.Ico u.length (u.length + (t+1)) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        by_contra no
        by_cases k : i = u.length - 1
        · refine h2 0 (Finset.mem_range.2 (by omega)) ⟨by omega, ?_⟩
          rw [max_eq_left (Nat.zero_le _), k]; exact last
        · refine h2 (u.length-1) (Finset.mem_range.2 (by omega)) ⟨k, ?_⟩
          rw [max_eq_right (by omega)]; exact last
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun j _ k => letter _ (h1.trans (le_max_left _ _)) k.2⟩
    have no : ¬ ∀ v ∈ Finset.range (u.length + (t+1)),
        Isolated (wordGraph w') (Finset.range (u.length + (t+1))) v := fun all => by
      have m : (0 : ℕ) ∈ Finset.Ico u.length (u.length + (t+1)) := by
        rw [← iso]
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), all 0 (Finset.mem_range.2 (by omega))⟩
      have := (Finset.mem_Ico.1 m).1
      omega
    rw [ends, iso, if_neg no, Nat.card_Ico, weight, weight, hw', runs_append _ _ u empty hu,
      product_append _ (by obtain ⟨x, v, rfl⟩ := List.exists_cons_of_ne_nil empty; exact runs_ne x v)]
    cases t with
    | zero => simp [pow_succ]; ring
    | succ t =>
      rw [runs_append _ _ u empty hu, product_append _ (by
        obtain ⟨x, v, rfl⟩ := List.exists_cons_of_ne_nil empty; exact runs_ne x v)]
      simp only [List.length_append, List.length_replicate]
      rw [Nat.factorial_succ (t+1), show u.length + (t+1+1) = (u.length + (t+1)) + 1 by ring,
        pow_succ]
      simp only [Nat.add_sub_cancel_left, Nat.add_zero]
      have : u.length + (t+1) + 1 - u.length = t+1+1 := by omega
      rw [this]
      ring

/-! ## Counting -/

variable {α β V : Type} {T : α → β → Bool} {X : Finset α} {Y : Finset β}
  {G H : SimpleGraph V} {S : Finset V}

theorem lab_congr (a : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w ↔ H.Adj v w) :
    Lab T X Y G S = Lab T X Y H S := by
  ext p
  exact and_congr_left fun _ => ⟨fun h => h.congr a, fun h => h.congr fun v hv w hw =>
    (a v hv w hw).symm⟩

theorem lab_transpose (T : α → β → Bool) (X : Finset α) (Y : Finset β) (G : SimpleGraph V)
    (S : Finset V) : (Lab T X Y G S).ncard = (Lab (fun y x => T x y) Y X Gᶜ S).ncard := by
  let σ : Data α β V → Data β α V := fun p => (p.2.1, p.1, p.2.2.2, p.2.2.1)
  have inj : Function.Injective σ := by
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [σ, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [h1, h2, h3, h4]
  rw [← ncard_image_of_injective _ inj]
  congr 1
  ext ⟨a, b, c, d⟩
  constructor
  · rintro ⟨p, ⟨h, o, o'⟩, q⟩
    rw [← q]
    exact ⟨h.transpose, o', o⟩
  · rintro ⟨h, o, o'⟩
    refine ⟨(b, a, d, c), ⟨?_, o', o⟩, rfl⟩
    have := h.transpose
    rw [compl_compl] at this
    exact this

theorem lab_empty {e : α → Finset V} {f : β → Finset V} {r : α → Bool} {c : β → Bool}
    (h : Labels T X Y G ∅ e f r c) : (Lab T X Y G ∅).ncard = 2 := by
  obtain ⟨cx, cy⟩ := h.trivial_iff.2 rfl
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 cx
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 cy
  have zero : ∀ p ∈ Lab T {x} {y} G ∅, p.1 = (fun _ => ∅) ∧ p.2.1 = fun _ => ∅ := by
    rintro ⟨e, f, r, c⟩ ⟨h, o, o'⟩
    constructor
    · funext a
      by_cases k : a ∈ ({x} : Finset α)
      · exact Finset.subset_empty.1 (mem_cliqueSets.1 (h.rows.mapsTo k)).1
      · exact (o a k).1
    · funext a
      by_cases k : a ∈ ({y} : Finset β)
      · exact Finset.subset_empty.1 (mem_cliqueSets.1 (h.cols.mapsTo k)).1
      · exact (o' a k).1
  have key : BijOn (fun p : Data α β V => p.2.2.1 x) (Lab T {x} {y} G ∅) (univ : Set Bool) := by
    refine ⟨fun _ _ => mem_univ _, ?_, fun z _ => ?_⟩
    · rintro ⟨e, f, r, c⟩ hp ⟨e', f', r', c'⟩ hq eq
      obtain ⟨a1, a2⟩ := zero _ hp
      obtain ⟨b1, b2⟩ := zero _ hq
      simp only at a1 a2 b1 b2
      subst a1 a2 b1 b2
      obtain ⟨h, o, o'⟩ := hp
      obtain ⟨h', u, u'⟩ := hq
      simp only at h h' o o' u u'
      have eq : r x = r' x := eq
      have R : r = r' := funext fun a => by
        by_cases k : a = x
        · rw [k, eq]
        · rw [(o a (by simpa using k)).2, (u a (by simpa using k)).2]
      have C : c = c' := funext fun a => by
        by_cases k : a = y
        · have v := h.value x (by simp) y (by simp)
          have v' := h'.value x (by simp) y (by simp)
          rw [v, eq] at v'
          rw [k]
          simpa using v'
        · rw [(o' a (by simpa using k)).2, (u' a (by simpa using k)).2]
      rw [R, C]
    · refine ⟨_, Labels.fix (shift h (z ^^ r x)), ?_⟩
      change (if x ∈ ({x} : Finset α) then r x ^^ (z ^^ r x) else false) = z
      rw [if_pos (Finset.mem_singleton_self x)]
      cases z <;> cases r x <;> rfl
  rw [← key.injOn.ncard_image, key.image_eq, ncard_univ]
  simp

/-- The number of labellings is twice the weight. -/
theorem lab_count (n : ℕ) : ∀ w : List Bool, w.length = n → Two w → ∀ {α β : Type} [Finite α]
    [Finite β] (T : α → β → Bool) (X : Finset α) (Y : Finset β),
    (∃ e f r c, Labels T X Y (wordGraph w) (Finset.range n) e f r c) →
      (Lab T X Y (wordGraph w) (Finset.range n)).ncard = 2 * weight w := by
  induction n with
  | zero =>
    intro w hw _ α β _ _ T X Y ⟨e, f, r, c, h⟩
    obtain rfl := List.length_eq_zero_iff.1 hw
    rw [Finset.range_zero] at h ⊢
    rw [lab_empty h]; rfl
  | succ n ih =>
    have step (w : List Bool) (hw : w.length = n) (two : Two (w ++ [false])) {α β : Type} [Finite α]
        [Finite β] (T : α → β → Bool) (X : Finset α) (Y : Finset β)
        (h : ∃ e f r c, Labels T X Y (wordGraph (w ++ [false])) (Finset.range (n+1)) e f r c) :
        (Lab T X Y (wordGraph (w ++ [false])) (Finset.range (n+1))).ncard =
          2 * weight (w ++ [false]) := by
      obtain ⟨e, f, r, c, h⟩ := h
      have iso : Isolated (wordGraph (w ++ [false])) (Finset.range (n+1)) n := by
        intro j hj k
        have := k.2
        rw [max_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), ← hw] at this
        simpa using (places_last w false).1 this
      have er : (Finset.range (n+1)).erase n = Finset.range n := by
        ext i; simp; omega
      have adj : ∀ v ∈ Finset.range n, ∀ u ∈ Finset.range n,
          (wordGraph (w ++ [false])).Adj v u ↔ (wordGraph w).Adj v u := by
        rw [← hw]; exact fun v hv u hu => (graph_snoc w false v hv u hu).symm
      have two' : Two w := fun x y u q => two x y (u ++ [false]) (by rw [q]; rfl)
      rw [lab_step (N := 2 * weight w) h (Finset.self_mem_range_succ n) iso, weight_step two, hw]
      · ring
      · rintro X' Y' ⟨e, f, r, c, h⟩
        have h : Labels T X' Y' (wordGraph (w ++ [false])) (Finset.range n) e f r c := by
          rw [← er]; convert h
        have := ih w hw two' T X' Y' ⟨e, f, r, c, h.congr adj⟩
        rw [← this, ← lab_congr adj]
        congr 2
        rw [← er]; congr!
    intro w hw two α β _ _ T X Y h
    obtain ⟨u, x, rfl⟩ : ∃ u x, w = u ++ [x] := by
      refine ⟨w.dropLast, w.getLast ?_, (List.dropLast_append_getLast _).symm⟩
      intro q; rw [q] at hw; simp at hw
    have hu : u.length = n := by simpa using hw
    cases x
    · exact step u hu two T X Y h
    · have m : (u ++ [true]).map not = u.map not ++ [false] := by simp
      have two' : Two (u.map not ++ [false]) := fun x y z q => by
        rw [← m] at q
        obtain ⟨a, l, e1, e2, q⟩ := List.map_eq_cons_iff.1 q
        obtain ⟨b, l', e3, e4, q⟩ := List.map_eq_cons_iff.1 q
        rw [← e2, ← e4, two a b l' (by rw [e1, e3])]
      have adj := graph_not (u ++ [true])
      rw [hw, m] at adj
      obtain ⟨e, f, r, c, h⟩ := h
      have := step (u.map not) (by simpa using hu) two' (fun y x => T x y) Y X
        ⟨f, e, c, r, h.transpose.congr adj⟩
      rw [lab_transpose, lab_congr adj, this, ← m, weight_not]

end SignProjection.Boundary
