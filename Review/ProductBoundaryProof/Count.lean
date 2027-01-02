module

public import Review.ProductBoundaryProof.Fibre
public import Review.BinaryProductProof.SpanningLabels

@[expose] public section

/-! # The count at a maximal pair -/

noncomputable section
namespace SignProjection.Boundary

open Set SignProjection.Front SignProjection.Reconstruct SignProjection.Spanning SignProjection.Quota
open scoped Classical Nat

/-! ## Words -/

/-- The first two letters are equal, and the word with one letter is `[false]`. -/
def Norm (w : List Bool) : Prop := Two w ∧ w ≠ [true]

theorem norm_eq {d : ℕ} {w w' : List Bool} (l : w.length = d) (l' : w'.length = d) (h : Norm w)
    (h' : Norm w') (e : ∀ i, 0 < i → i < d → (i ∈ places w ↔ i ∈ places w')) : w = w' := by
  rw [← wordOf_places w, ← wordOf_places w', l, l']
  refine wordOf_congr fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · rcases Nat.lt_or_ge 1 d with two | one
    · have key : ∀ {w : List Bool}, w.length = d → Two w → (0 ∈ places w ↔ 1 ∈ places w) := by
        intro w lw t
        match w, lw, t with
        | x :: y :: u, _, t =>
          obtain rfl := t x y u rfl
          simp [places]
        | [x], lw, _ => simp at lw; omega
        | [], lw, _ => simp at lw; omega
      rw [key l h.1, key l' h'.1]
      exact e 1 one_pos two
    · have key : ∀ {w : List Bool}, w.length = d → Norm w → 0 ∉ places w := by
        intro w lw n
        match w, lw, n with
        | [], _, _ => simp [places]
        | [true], _, n => exact absurd rfl n.2
        | [false], _, _ => simp [places]
        | x :: y :: u, lw, _ => simp at lw; omega
      exact iff_of_false (key l h) (key l' h')
  · exact e i pos hi

/-- Every threshold graph is that of a normalized word. -/
theorem exists_norm {d : ℕ} {G : SimpleGraph (Fin d)} (t : Threshold G) :
    ∃ w : List Bool, w.length = d ∧ Norm w ∧ Nonempty (G ≃g placed (places w) d) := by
  obtain ⟨w, hw, ⟨e⟩⟩ := normal_of_threshold t
  let U : Set ℕ := {i | i ∈ places w ∧ 0 < i ∨ i = 0 ∧ 1 ∈ places w ∧ 1 < d}
  refine ⟨wordOf U d, by simp, ⟨fun x y u q => ?_, fun q => ?_⟩, ?_⟩
  · have len := congrArg List.length q
    simp only [wordOf_length, List.length_cons] at len
    have a := congrArg (fun l : List Bool => l[0]?) q
    have b := congrArg (fun l : List Bool => l[1]?) q
    simp only [wordOf, List.getElem?_map, List.getElem?_range (show 0 < d by omega),
      List.getElem?_range (show 1 < d by omega)] at a b
    simp only [Option.map_some, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some_inj] at a b
    rw [← a, ← b, decide_eq_decide]
    simp only [U, mem_setOf_eq, lt_irrefl, and_false, false_or, true_and, one_pos, and_true,
      one_ne_zero, false_and, or_false]
    exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
  · have len := congrArg List.length q
    simp only [wordOf_length, List.length_singleton] at len
    subst len
    simp [wordOf, U] at q
  · refine ⟨e.trans ?_⟩
    rw [placed_congr (U := places w) (U' := places (wordOf U d)) fun i pos hi => ?_]
    rw [mem_places_wordOf hi]
    simp only [U, mem_setOf_eq]
    exact ⟨fun h => .inl ⟨h, pos⟩, fun h => h.elim (fun h => h.1) fun h => by omega⟩

/-! ## Labellings on another vertex set -/

theorem lab_relabel {α β V W : Type} {T : α → β → Bool} {X : Finset α} {Y : Finset β}
    {G : SimpleGraph V} {S : Finset V} {H : SimpleGraph W} {R : Finset W} (π : V → W)
    (b : BijOn π S R) (adj : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w ↔ H.Adj (π v) (π w)) :
    (Lab T X Y G S).ncard = (Lab T X Y H R).ncard := by
  let ψ₀ : Data α β V → Data α β W := fun p =>
    ((fun a => (p.1 a).image π), (fun a => (p.2.1 a).image π), p.2.2.1, p.2.2.2)
  have sub {p : Data α β V} (hp : p ∈ Lab T X Y G S) : (∀ a, p.1 a ⊆ S) ∧ ∀ a, p.2.1 a ⊆ S := by
    obtain ⟨h, o, o'⟩ := hp
    constructor
    · intro a
      by_cases ha : a ∈ X
      · exact (mem_cliqueSets.1 (h.rows.mapsTo ha)).1
      · rw [(o a ha).1]; exact Finset.empty_subset _
    · intro a
      by_cases ha : a ∈ Y
      · exact (mem_cliqueSets.1 (h.cols.mapsTo ha)).1
      · rw [(o' a ha).1]; exact Finset.empty_subset _
  have inj {C D : Finset V} (hC : C ⊆ S) (hD : D ⊆ S) (q : C.image π = D.image π) : C = D := by
    ext v
    constructor
    · intro hv
      obtain ⟨w, hw, eq⟩ := Finset.mem_image.1 (q ▸ Finset.mem_image_of_mem π hv)
      rwa [← b.injOn (hD hw) (hC hv) eq]
    · intro hv
      obtain ⟨w, hw, eq⟩ := Finset.mem_image.1 (q.symm ▸ Finset.mem_image_of_mem π hv)
      rwa [← b.injOn (hC hw) (hD hv) eq]
  have im : ∀ C ⊆ R, (S.filter fun v => π v ∈ C).image π = C := fun C hC => by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨-, hv⟩, rfl⟩; exact hv
    · intro hw
      obtain ⟨v, hv, rfl⟩ := b.surjOn (hC hw)
      exact ⟨v, ⟨hv, hw⟩, rfl⟩
  have key : BijOn ψ₀ (Lab T X Y G S) (Lab T X Y H R) := by
    refine ⟨fun p hp => ⟨relabel π hp.1 b adj, fun a ha => ⟨?_, (hp.2.1 a ha).2⟩,
      fun a ha => ⟨?_, (hp.2.2 a ha).2⟩⟩, fun p hp p' hp' q => ?_, fun p hp => ?_⟩
    · change (p.1 a).image π = ∅
      rw [(hp.2.1 a ha).1, Finset.image_empty]
    · change (p.2.1 a).image π = ∅
      rw [(hp.2.2 a ha).1, Finset.image_empty]
    · simp only [ψ₀, Prod.mk.injEq] at q
      obtain ⟨q1, q2, q3, q4⟩ := q
      exact Prod.ext (funext fun a => inj ((sub hp).1 a) ((sub hp').1 a) (congrFun q1 a))
        (Prod.ext (funext fun a => inj ((sub hp).2 a) ((sub hp').2 a) (congrFun q2 a))
          (Prod.ext q3 q4))
    · obtain ⟨h, o, o'⟩ := hp
      refine ⟨((fun a => S.filter fun v => π v ∈ p.1 a), (fun a => S.filter fun v => π v ∈ p.2.1 a),
        p.2.2.1, p.2.2.2), ⟨unlabel π h b adj, fun a ha => ⟨?_, (o a ha).2⟩,
          fun a ha => ⟨?_, (o' a ha).2⟩⟩, ?_⟩
      · change (S.filter fun v => π v ∈ p.1 a) = ∅
        rw [(o a ha).1]; simp
      · change (S.filter fun v => π v ∈ p.2.1 a) = ∅
        rw [(o' a ha).1]; simp
      · refine Prod.ext (funext fun a => im _ ?_) (Prod.ext (funext fun a => im _ ?_) rfl)
        · by_cases ha : a ∈ X
          · exact (mem_cliqueSets.1 (h.rows.mapsTo ha)).1
          · rw [(o a ha).1]; exact Finset.empty_subset _
        · by_cases ha : a ∈ Y
          · exact (mem_cliqueSets.1 (h.cols.mapsTo ha)).1
          · rw [(o' a ha).1]; exact Finset.empty_subset _
  rw [← key.injOn.ncard_image, key.image_eq]

/-- The graph of a word on `Fin d`. -/
abbrev fin (w : List Bool) (d : ℕ) : SimpleGraph (Fin d) := placed (places w) d

theorem fin_count {d : ℕ} {w : List Bool} (hw : w.length = d) (two : Two w) {α β : Type} [Finite α]
    [Finite β] {T : α → β → Bool} {X : Finset α} {Y : Finset β} {e : α → Finset (Fin d)}
    {f : β → Finset (Fin d)} {r : α → Bool} {c : β → Bool}
    (h : Labels T X Y (fin w d) Finset.univ e f r c) :
    (Lab T X Y (fin w d) Finset.univ).ncard = 2 * weight w := by
  have b : BijOn (Fin.val : Fin d → ℕ) (Finset.univ : Finset (Fin d)) (Finset.range d) := by
    refine ⟨fun i _ => Finset.mem_coe.2 (Finset.mem_range.2 i.isLt), Fin.val_injective.injOn,
      fun i hi => ⟨⟨i, Finset.mem_range.1 (Finset.mem_coe.1 hi)⟩, by simp, rfl⟩⟩
  have adj : ∀ v ∈ (Finset.univ : Finset (Fin d)), ∀ u ∈ (Finset.univ : Finset (Fin d)),
      (fin w d).Adj v u ↔ (wordGraph w).Adj v.val u.val :=
    fun v _ u _ => placed_numbers (places w) d v u
  rw [lab_relabel (H := wordGraph w) Fin.val b adj]
  exact lab_count d w hw two T X Y ⟨_, _, _, _, relabel Fin.val h b adj⟩

/-! ## Counting labels of rows and columns -/

/-- Enumerations of a finite set. -/
theorem enumerations {ι : Type} {b : ℕ} (D : Finset ι) (h : D.card = b) :
    {f : Fin b → ι | Function.Injective f ∧ range f = D}.ncard = b ! := by
  let ψ₀ : (Fin b ≃ {x // x ∈ D}) → (Fin b → ι) := fun σ i => (σ i).val
  have inj : Function.Injective ψ₀ := fun σ τ e => Equiv.ext fun i => Subtype.ext (congrFun e i)
  have eq : {f : Fin b → ι | Function.Injective f ∧ range f = D} = range ψ₀ := by
    ext f
    constructor
    · rintro ⟨i, e⟩
      have mem (x) : f x ∈ D := by rw [← Finset.mem_coe, ← e]; exact mem_range_self x
      refine ⟨Equiv.ofBijective (fun x => ⟨f x, mem x⟩) ⟨fun x y q => i (congrArg Subtype.val q),
        fun y => ?_⟩, rfl⟩
      obtain ⟨x, hx⟩ := (show y.val ∈ range f by rw [e]; exact y.property)
      exact ⟨x, Subtype.ext hx⟩
    · rintro ⟨σ, rfl⟩
      refine ⟨Subtype.val_injective.comp σ.injective, ?_⟩
      ext y
      exact ⟨fun ⟨x, hx⟩ => hx ▸ (σ x).property, fun hy => ⟨σ.symm ⟨y, hy⟩, by simp [ψ₀]⟩⟩
  rw [eq, ← image_univ, ncard_image_of_injective _ inj, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, h])),
    Fintype.card_fin]

variable {d a b q : ℕ}

/-- The spanning sets of `b` stable sets. -/
def spanning (G : SimpleGraph (Fin d)) (b : ℕ) : Set (Finset (Finset (Fin d))) :=
  {D | D ⊆ Stables G ∧ D.card = b ∧ Submodule.span ℝ (indicator '' (D : Set (Finset (Fin d)))) = ⊤}

theorem columns_count (G : SimpleGraph (Fin d)) (b : ℕ) :
    {f : Fin b → Finset (Fin d) | (∀ y, f y ∈ Stables G) ∧ Function.Injective f ∧
      Submodule.span ℝ (range fun y => indicator (f y)) = ⊤}.ncard =
      b ! * (spanning G b).ncard := by
  have fin : (spanning G b).Finite := toFinite _
  have eq : {f : Fin b → Finset (Fin d) | (∀ y, f y ∈ Stables G) ∧ Function.Injective f ∧
      Submodule.span ℝ (range fun y => indicator (f y)) = ⊤} =
      ⋃ D ∈ fin.toFinset, {f : Fin b → Finset (Fin d) | Function.Injective f ∧
        range f = D} := by
    ext f
    simp only [mem_iUnion, Finite.mem_toFinset, exists_prop, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have co : ((Finset.univ.image f : Finset (Finset (Fin d))) : Set (Finset (Fin d))) = range f := by
        rw [Finset.coe_image, Finset.coe_univ, image_univ]
      refine ⟨Finset.univ.image f, ⟨fun D hD => ?_, ?_, ?_⟩, h2, co.symm⟩
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hD; exact h1 y
      · rw [Finset.card_image_of_injective _ h2, Finset.card_univ, Fintype.card_fin]
      · rw [co, ← range_comp]; exact h3
    · rintro ⟨D, ⟨h1, h2, h3⟩, h4, h5⟩
      refine ⟨fun y => h1 ?_, h4, ?_⟩
      · rw [← Finset.mem_coe, ← h5]; exact mem_range_self y
      · rw [← h5, ← range_comp] at h3; exact h3
  have sum (A : Finset (Finset (Finset (Fin d)))) (hA : ∀ D ∈ A, D.card = b) :
      (⋃ D ∈ A, {f : Fin b → Finset (Fin d) | Function.Injective f ∧
        range f = D}).ncard = b ! * A.card := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert D A hD ih =>
      rw [Finset.set_biUnion_insert, ncard_union_eq _ (toFinite _) (toFinite _),
        enumerations D (hA D (Finset.mem_insert_self _ _)),
        ih fun D hD => hA D (Finset.mem_insert_of_mem hD), Finset.card_insert_of_notMem hD]
      · ring
      · rw [disjoint_left]
        rintro f ⟨-, h⟩ h'
        simp only [mem_iUnion, exists_prop] at h'
        obtain ⟨D', hD', -, h'⟩ := h'
        exact hD (by rwa [Finset.coe_injective (h.symm.trans h')])
  rw [eq, sum _ fun D hD => (fin.mem_toFinset.1 hD).2.1, ncard_eq_toFinset_card _ fin]

/-- The number of labels and signs for a graph with `a` cliques. -/
theorem full_count {G : SimpleGraph (Fin d)} (ha : (Clique G).card = a) (b : ℕ) :
    {p : Choice a b d | Full G p}.ncard = a ! * (b ! * (spanning G b).ncard) * (2^a * 2^b) := by
  have r : {e : Fin a → Finset (Fin d) | BijOn e univ (Clique G)}.ncard = a ! := by
    rw [← enumerations (Clique G) ha]
    congr 1
    ext e
    constructor
    · intro h
      exact ⟨fun x y q => h.injOn (mem_univ x) (mem_univ y) q, by rw [← image_univ, h.image_eq]⟩
    · rintro ⟨h1, h2⟩
      change BijOn e univ _
      rw [← h2, ← image_univ]
      exact h1.injOn.bijOn_image
  have eq : {p : Choice a b d | Full G p} =
      {e : Fin a → Finset (Fin d) | BijOn e univ (Clique G)} ×ˢ
        ({f : Fin b → Finset (Fin d) | (∀ y, f y ∈ Stables G) ∧ Function.Injective f ∧
          Submodule.span ℝ (range fun y => indicator (f y)) = ⊤} ×ˢ
            (univ : Set ((Fin a → Bool) × (Fin b → Bool)))) := by
    ext p
    simp only [mem_prod, mem_univ, and_true]
    rfl
  rw [eq, ncard_prod, ncard_prod, r, columns_count, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod]
  simp
  ring

/-! ## The formula -/

/-- The words of a maximal pair. -/
def words (d : ℕ) (p : ℕ × ℕ) : Set (List Bool) :=
  {w | w.length = d ∧ Norm w ∧ run w (1,1) = p}

theorem words_finite (d : ℕ) (p : ℕ × ℕ) : (words d p).Finite :=
  (List.finite_length_eq Bool d).subset fun _ h => h.1

theorem word_cards {w : List Bool} (h : w ∈ words d (a, q)) :
    (Clique (fin w d)).card = a ∧ (Stables (fin w d)).card = q := by
  have := run_wordOf (places w) d
  rw [← h.1, wordOf_places, h.2.2, h.1] at this
  exact ⟨(Prod.mk.inj this).1.symm, (Prod.mk.inj this).2.symm⟩

/-- The tables of a word. -/
def part (a b q d : ℕ) (w : List Bool) : Set (Fin a → Fin b → ℝ) :=
  {S ∈ tables (d+1) a b q | (Fib (fin w d) S).Nonempty}

theorem tables_finite (r a b q : ℕ) : (tables r a b q).Finite :=
  (signs_finite a b).subset fun _ h => h.1

theorem part_count (ha : 1 ≤ a) {w : List Bool} (h : w ∈ words d (a, q)) (b : ℕ) :
    a ! * (b ! * (spanning (fin w d) b).ncard) * (2^a * 2^b) =
      2 * weight w * (part a b q d w).ncard := by
  obtain ⟨ca, cq⟩ := word_cards h
  rw [← full_count ca b]
  have fp : (part a b q d w).Finite := (tables_finite _ _ _ _).subset fun _ h => h.1
  have eq : {p : Choice a b d | Full (fin w d) p} =
      ⋃ S ∈ fp.toFinset, Fib (fin w d) S := by
    ext p
    simp only [mem_iUnion, Finite.mem_toFinset, exists_prop]
    constructor
    · intro hp
      have m := Full.mem_tables hp
      rw [cq] at m
      exact ⟨entries p, ⟨m, p, hp, rfl⟩, hp, rfl⟩
    · rintro ⟨S, -, hp, -⟩; exact hp
  have one (S) (hS : S ∈ part a b q d w) : (Fib (fin w d) S).ncard = 2 * weight w := by
    obtain ⟨m, p, hp⟩ := hS
    have k := keep_bij (x₀ := ⟨0, ha⟩) m.1 m cq
    obtain ⟨p', hp', -⟩ := k.surjOn hp
    rw [← k.image_eq, k.injOn.ncard_image]
    exact fin_count h.1 h.2.1.1 hp'.1
  have sum (A : Finset (Fin a → Fin b → ℝ)) (hA : ∀ S ∈ A, S ∈ part a b q d w) :
      (⋃ S ∈ A, Fib (fin w d) S).ncard = 2 * weight w * A.card := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert S A hS ih =>
      rw [Finset.set_biUnion_insert, ncard_union_eq _ (toFinite _) (toFinite _),
        one S (hA S (Finset.mem_insert_self _ _)),
        ih fun D hD => hA D (Finset.mem_insert_of_mem hD), Finset.card_insert_of_notMem hS]
      · ring
      · rw [disjoint_left]
        rintro f ⟨-, h⟩ h'
        simp only [mem_iUnion, exists_prop] at h'
        obtain ⟨D', hD', -, h'⟩ := h'
        exact hS (by rwa [← h, h'])
  rw [eq, sum _ fun S hS => fp.mem_toFinset.1 hS, ncard_eq_toFinset_card _ fp]

/-- Every table belongs to exactly one word. -/
theorem parts (ha : 1 ≤ a) (pair : (a, q) ∈ front d) (b : ℕ) :
    (tables (d+1) a b q).ncard = ∑ w ∈ (words_finite d (a, q)).toFinset, (part a b q d w).ncard := by
  have eq : tables (d+1) a b q =
      ⋃ w ∈ (words_finite d (a, q)).toFinset, part a b q d w := by
    ext S
    simp only [mem_iUnion, Finite.mem_toFinset, exists_prop]
    constructor
    · intro hS
      obtain ⟨G, t, e, f, r, c, l⟩ := exists_graph (x₀ := ⟨0, ha⟩) hS.1 hS pair
      obtain ⟨w, hw, n, ⟨i⟩⟩ := exists_norm t
      have l' : Labels (fullTable S ⟨0, ha⟩) Finset.univ Finset.univ (fin w d) Finset.univ _ _ r c :=
        relabel i l (by rw [Finset.coe_univ]; exact bijOn_univ.2 i.bijective)
          fun v _ u _ => (i.map_adj_iff).symm
      have mem : w ∈ words d (a, q) := by
        refine ⟨hw, n, ?_⟩
        have := run_wordOf (places w) d
        rw [← hw, wordOf_places, hw] at this
        rw [this]
        have cr := l'.card_rows
        have cc := l'.card_cols
        rw [Finset.card_univ, Fintype.card_fin] at cr
        rw [Finset.card_univ, card_vector hS.2.2.2.2] at cc
        exact Prod.ext cr.symm cc.symm
      exact ⟨w, mem, hS, _, keep_mem hS.1 hS (Labels.fix l')⟩
    · rintro ⟨w, -, hS, -⟩; exact hS
  have disj : ∀ w ∈ words d (a, q), ∀ w' ∈ words d (a, q), w ≠ w' →
      Disjoint (part a b q d w) (part a b q d w') := by
    intro w hw w' hw' ne
    rw [disjoint_left]
    rintro S ⟨hS, p, hp⟩ ⟨-, p', hp'⟩
    obtain ⟨g, hg, -⟩ := (keep_bij (x₀ := ⟨0, ha⟩) hS.1 hS (word_cards hw).2).surjOn hp
    obtain ⟨g', hg', -⟩ := (keep_bij (x₀ := ⟨0, ha⟩) hS.1 hS (word_cards hw').2).surjOn hp'
    obtain ⟨i⟩ := hg.1.recognize (placed_threshold _ _) (placed_threshold _ _) hg'.1
    exact ne (norm_eq hw.1 hw'.1 hw.2.1 hw'.2.1 (letters_of_iso i))
  have fp (w) : (part a b q d w).Finite := (tables_finite _ _ _ _).subset fun _ h => h.1
  have sum (A : Finset (List Bool)) (hA : ∀ w ∈ A, w ∈ words d (a, q)) :
      (⋃ w ∈ A, part a b q d w).ncard = ∑ w ∈ A, (part a b q d w).ncard := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert w A hw ih =>
      have fu : (⋃ w ∈ A, part a b q d w).Finite := A.finite_toSet.biUnion fun w _ => fp w
      rw [Finset.set_biUnion_insert, ncard_union_eq _ (fp w) fu,
        ih fun D hD => hA D (Finset.mem_insert_of_mem hD), Finset.sum_insert hw]
      rw [disjoint_left]
      intro S h h'
      simp only [mem_iUnion, exists_prop] at h'
      obtain ⟨w', hw', h'⟩ := h'
      exact disjoint_left.1 (disj w (hA w (Finset.mem_insert_self _ _)) w'
        (hA w' (Finset.mem_insert_of_mem hw')) fun e => hw (e ▸ hw')) h h'
  conv_lhs => rw [eq]
  exact sum _ fun w hw => (words_finite d (a, q)).mem_toFinset.1 hw

theorem weight_pos (w : List Bool) : 0 < weight w := by
  unfold weight
  refine Nat.mul_pos (by positivity) ?_
  cases runs w with
  | nil => exact one_pos
  | cons r l =>
    refine Nat.mul_pos (Nat.factorial_pos _) (List.prod_pos fun x hx => ?_)
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact Nat.factorial_pos y

/-- The number of matrices at a maximal pair. -/
theorem J_formula (pair : (a, q) ∈ front d) (hb : 1 ≤ b) :
    (J d a b q : ℚ) = a ! * b ! * ∑ w ∈ (words_finite d (a, q)).toFinset,
      ((spanning (fin w d) b).ncard : ℚ) / weight w := by
  have ha : 1 ≤ a := by
    have := (front_reach pair).swap.lower; omega
  have t := tables_ncard (r := d+1) (q := q) (Nat.succ_pos d) ha hb
  rw [parts ha pair b, Nat.add_sub_cancel] at t
  have two : (2 : ℚ)^(a+b-1) * 2 = 2^a * 2^b := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have t : (∑ w ∈ (words_finite d (a, q)).toFinset, ((part a b q d w).ncard : ℚ)) =
      2^(a+b-1) * J d a b q := by exact_mod_cast t
  have pos : (0 : ℚ) < 2^(a+b-1) := by positivity
  apply mul_left_cancel₀ pos.ne'
  rw [← t, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have k := part_count (d := d) ha ((words_finite d (a, q)).mem_toFinset.1 hw) b
  have k : (a ! : ℚ) * (b ! * (spanning (fin w d) b).ncard) * (2^a * 2^b) =
      2 * weight w * (part a b q d w).ncard := by exact_mod_cast k
  have wp : (0 : ℚ) < weight w := by exact_mod_cast weight_pos w
  rw [← two] at k
  field_simp
  linarith

end SignProjection.Boundary
