module

public import Review.ProductBoundaryProof.Labellings

@[expose] public section

/-! # The recursion for the number of labellings -/

namespace SignProjection.Boundary

open Set SignProjection.Front SignProjection.Reconstruct
open scoped Classical

variable {α β V : Type} {T : α → β → Bool} {X X' : Finset α} {Y Y' : Finset β}
  {G : SimpleGraph V} {S : Finset V}
  {e : α → Finset V} {f : β → Finset V} {r : α → Bool} {c : β → Bool}

theorem shift (h : Labels T X Y G S e f r c) (z : Bool) :
    Labels T X Y G S e f (fun a => r a ^^ z) fun b => c b ^^ z :=
  ⟨h.rows, h.cols, fun x hx y hy => by
    rw [h.value x hx y hy]; cases r x <;> cases c y <;> cases z <;> rfl⟩

theorem lab_finite [Finite α] [Finite β] (T : α → β → Bool) (X : Finset α) (Y : Finset β)
    (G : SimpleGraph V) (S : Finset V) : (Lab T X Y G S).Finite := by
  have one {γ : Type} [Finite γ] : {g : γ → Finset V | ∀ a, g a ∈ S.powerset}.Finite := by
    have := Set.Finite.pi (t := fun _ : γ => (S.powerset : Set (Finset V)))
      fun _ => S.powerset.finite_toSet
    refine this.subset fun g hg a _ => hg a
  refine ((one (γ := α)).prod ((one (γ := β)).prod (finite_univ.prod finite_univ))).subset ?_
  rintro ⟨e, f, r, c⟩ ⟨h, o, o'⟩
  refine ⟨fun a => ?_, fun b => ?_, mem_univ _, mem_univ _⟩
  · by_cases ha : a ∈ X
    · exact Finset.mem_powerset.2 (mem_cliqueSets.1 (h.rows.mapsTo ha)).1
    · have := (o a ha).1
      change e a = ∅ at this
      change e a ∈ _
      rw [this]; simp
  · by_cases hb : b ∈ Y
    · exact Finset.mem_powerset.2 (mem_cliqueSets.1 (h.cols.mapsTo hb)).1
    · have := (o' b hb).1
      change f b = ∅ at this
      change f b ∈ _
      rw [this]; simp

/-- Labellings with a given deleted row. -/
theorem slice_card {v : V} (h : Labels T X Y G S e f r c) (hv : v ∈ S) (iso : Isolated G S v)
    {x : α} (hx : Apex T X Y x) {N : ℕ} (small : ∀ (X' : Finset α) (Y' : Finset β),
      (∃ e f r c, Labels T X' Y' G (S.erase v) e f r c) →
        (Lab T X' Y' G (S.erase v)).ncard = N) :
    {p ∈ Lab T X Y G S | p.1 x = {v}}.ncard = 2 * N := by
  letI : LinearOrder α := linearOrderOfSTO (WellOrderingRel (α := α))
  letI : LinearOrder β := linearOrderOfSTO (WellOrderingRel (α := β))
  set X' := X.filter (· ≠ x) with defX
  have hX : ∀ a, a ∈ X' ↔ a ≠ x ∧ a ∈ X := fun a => by rw [defX, Finset.mem_filter, and_comm]
  have xX := hx.1
  have xX' : x ∉ X' := fun k => ((hX x).1 k).1 rfl
  set φ := first T X' Y with defφ
  set Y' := Y.image φ with defY
  obtain ⟨sub, all, one⟩ := image_first (T := T) (X' := X') (Y := Y)
  obtain ⟨e₁, f₁, c₁, l₁, ex₁⟩ := move h hv iso hx
  have d₁ := l₁.delete xX ex₁ hv iso hX (Y' := Y') (by convert sub) (by convert all)
    (by convert one)
  have cardN := small X' Y' ⟨_, _, _, _, d₁⟩
  have double : Y.card = 2 * Y'.card := by
    rw [d₁.card_cols, l₁.card_cols]
    conv_lhs => rw [← Finset.insert_erase hv]
    exact cl_join Gᶜ (Finset.notMem_erase _ _) fun w hw =>
      ⟨fun k => Finset.ne_of_mem_erase hw k.symm, iso w (Finset.mem_of_mem_erase hw)⟩
  have hφ : ∀ y ∈ Y, φ y ∈ Y' := fun y hy => Finset.mem_image_of_mem _ hy
  have fixφ : ∀ y ∈ Y', φ y = y := fun y hy =>
    one _ (by convert hφ y (sub (by convert hy))) _ (by convert hy)
      (first_spec (sub (by convert hy))).2
  have turn : ∀ y ∈ Y', turned T X' Y y = false := fun y hy => by
    have := fixφ y hy
    rw [turned]
    refine decide_eq_false ?_
    rintro ⟨a, -, ne⟩
    exact ne (by rw [show first T X' Y y = y from this])
  let Φ : Data α β V → Data α β V × Bool := fun p =>
    (((fun a => if a ∈ X' then p.1 a else ∅), (fun y => if y ∈ Y' then (p.2.1 y).erase v else ∅),
      (fun a => if a ∈ X' then p.2.2.1 a else false),
      fun y => if y ∈ Y' then p.2.2.2 y else false), p.2.2.1 x)
  have key : BijOn Φ {p ∈ Lab T X Y G S | p.1 x = {v}}
      (Lab T X' Y' G (S.erase v) ×ˢ (univ : Set Bool)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨e, f, r, c⟩ ⟨⟨h, -, -⟩, ex⟩
      refine ⟨?_, mem_univ _⟩
      exact Labels.fix (h.delete xX ex hv iso hX (Y' := Y') (by convert sub) (by convert all)
        (by convert one))
    · rintro ⟨e, f, r, c⟩ ⟨⟨h, o, o'⟩, ex⟩ ⟨e', f', r', c'⟩ ⟨⟨h', u, u'⟩, ex'⟩ q
      simp only at h h' ex ex' o o' u u'
      obtain ⟨q1, q2⟩ := Prod.mk.inj q
      obtain ⟨qe, q1⟩ := Prod.mk.inj q1
      obtain ⟨qf, q1⟩ := Prod.mk.inj q1
      obtain ⟨qr, qc⟩ := Prod.mk.inj q1
      have ee : ∀ a ∈ X', e a = e' a := fun a ha => by simpa [ha] using congrFun qe a
      have rr : ∀ a ∈ X', r a = r' a := fun a ha => by simpa [ha] using congrFun qr a
      have ff : ∀ y ∈ Y', (f y).erase v = (f' y).erase v := fun a ha => by
        simpa [ha] using congrFun qf a
      have E : e = e' := by
        funext a
        by_cases ha : a ∈ X'
        · exact ee a ha
        · by_cases k : a = x
          · rw [k, ex, ex']
          · have : a ∉ X := fun z => ha ((hX a).2 ⟨k, z⟩)
            rw [(o a this).1, (u a this).1]
      have Rr : r = r' := by
        funext a
        by_cases ha : a ∈ X'
        · exact rr a ha
        · by_cases k : a = x
          · rw [k]; exact q2
          · have : a ∉ X := fun z => ha ((hX a).2 ⟨k, z⟩)
            rw [(o a this).2, (u a this).2]
      subst E Rr
      have er : ∀ y ∈ Y, (f y).erase v = (f' y).erase v := fun y hy => by
        have s := (first_spec (T := T) (X := X') hy).2
        have m := sub (Finset.mem_image_of_mem (first T X' Y) hy)
        rw [← (h.same_erase xX ex hv iso hX m hy).1 s, ← (h'.same_erase xX ex hv iso hX m hy).1 s]
        exact ff _ (hφ y hy)
      obtain ⟨z, hz, ez⟩ := h.empty_row
      have C : ∀ y ∈ Y, c y = c' y := fun y hy => by
        have a := h.value z hz y hy
        have b := h'.value z hz y hy
        rw [a, ez] at b
        simpa using b
      have F : ∀ y ∈ Y, f y = f' y := fun y hy => by
        have a := h.value x xX y hy
        have b := h'.value x xX y hy
        rw [a, ex, C y hy] at b
        have b : decide (({v} ∩ f y).Nonempty) = decide (({v} ∩ f' y).Nonempty) := by simpa using b
        have b := decide_eq_decide.1 b
        rw [single_meets, single_meets] at b
        ext w
        by_cases k : w = v
        · rw [k]; exact b
        · have := Finset.ext_iff.1 (er y hy) w
          simpa [k] using this
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
      · funext y
        by_cases hy : y ∈ Y
        · exact F y hy
        · exact (o' y hy).1.trans (u' y hy).1.symm
      · funext y
        by_cases hy : y ∈ Y
        · exact C y hy
        · exact (o' y hy).2.trans (u' y hy).2.symm
    · rintro ⟨⟨C, D, r₀, c₀⟩, z⟩ ⟨⟨s, o, o'⟩, -⟩
      simp only at s o o'
      let c' : β → Bool := fun y => turned T X' Y y ^^ (c₀ (φ y) ^^ z)
      let C' : α → Finset V := Function.update C x {v}
      let D' : β → Finset V := fun y =>
        if (T x y ^^ c' y) = true then insert v (D (φ y)) else D (φ y)
      let r' : α → Bool := Function.update (fun a => r₀ a ^^ z) x false
      have big : Labels T X Y G S C' D' r' c' := by
        refine (shift s z).restore (z := v) (first := φ) (fl := turned T X' Y) xX hX
          (Finset.notMem_erase _ _) (fun w => ?_) (fun w hw => iso w (Finset.mem_of_mem_erase hw))
          double (fun y hy y' hy' s => h.distinct hy hy' s) hφ
          (fun y hy a ha => turned_spec hy ha) (Function.update_self _ _ _)
          (fun a ha => Function.update_of_ne ha _ _) (Function.update_self _ _ _)
          (fun a ha => Function.update_of_ne ha _ _) (fun y => rfl) (fun y w => ?_)
        · by_cases k : w = v
          · simp [k, hv]
          · simp [k]
        · change w ∈ (if _ then _ else _) ↔ _
          split_ifs with q
          · rw [Finset.mem_insert]
            exact ⟨fun k => k.elim (fun k => .inr ⟨k, q⟩) .inl, fun k => k.elim .inr fun k => .inl k.1⟩
          · exact ⟨.inl, fun k => k.elim id fun k => absurd k.2 q⟩
      refine ⟨_, ⟨Labels.fix (shift big z), ?_⟩, ?_⟩
      · change (if x ∈ X then C' x else ∅) = {v}
        rw [if_pos xX]; exact Function.update_self _ _ _
      · have inX : ∀ a ∈ X', a ∈ X := fun a ha => ((hX a).1 ha).2
        have ne : ∀ a ∈ X', a ≠ x := fun a ha => ((hX a).1 ha).1
        have inY : ∀ y ∈ Y', y ∈ Y := fun y hy => sub (by convert hy)
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_
        · funext a
          change (if a ∈ X' then (if a ∈ X then C' a else ∅) else ∅) = C a
          split_ifs with k1 k2
          · exact Function.update_of_ne (ne a k1) _ _
          · exact absurd (inX a k1) k2
          · exact (o a k1).1.symm
        · funext y
          change (if y ∈ Y' then (if y ∈ Y then D' y else ∅).erase v else ∅) = D y
          split_ifs with k1 k2
          · have out : v ∉ D y := fun k =>
              Finset.notMem_erase v S ((mem_cliqueSets.1 (s.cols.mapsTo k1)).1 k)
            change (if _ then _ else _ : Finset V).erase v = _
            rw [fixφ y k1]
            split_ifs
            · exact Finset.erase_insert out
            · exact Finset.erase_eq_of_notMem out
          · exact absurd (inY y k1) k2
          · exact (o' y k1).1.symm
        · funext a
          change (if a ∈ X' then (if a ∈ X then r' a ^^ z else false) else false) = r₀ a
          split_ifs with k1 k2
          · have : r' a = (r₀ a ^^ z) := Function.update_of_ne (ne a k1) _ _
            rw [this]; simp
          · exact absurd (inX a k1) k2
          · exact (o a k1).2.symm
        · funext y
          change (if y ∈ Y' then (if y ∈ Y then c' y ^^ z else false) else false) = c₀ y
          split_ifs with k1 k2
          · have : c' y = (c₀ y ^^ z) := by
              change (turned T X' Y y ^^ (c₀ (φ y) ^^ z)) = _
              rw [turn y k1, fixφ y k1, Bool.false_xor]
            rw [this]; simp
          · exact absurd (inY y k1) k2
          · exact (o' y k1).2.symm
        · change (if x ∈ X then r' x ^^ z else false) = z
          rw [if_pos xX, show r' x = false from Function.update_self _ _ _, Bool.false_xor]
  rw [← key.injOn.ncard_image, key.image_eq, ncard_prod, cardN, ncard_univ]
  simp [mul_comm]

/-- Deleting an isolated vertex. -/
theorem lab_step [Finite α] [Finite β] {v : V} (h : Labels T X Y G S e f r c) (hv : v ∈ S)
    (iso : Isolated G S v) {N : ℕ} (small : ∀ (X' : Finset α) (Y' : Finset β),
      (∃ e f r c, Labels T X' Y' G (S.erase v) e f r c) →
        (Lab T X' Y' G (S.erase v)).ncard = N) :
    (Lab T X Y G S).ncard = 2 * ends G S * N := by
  have eq : Lab T X Y G S = ⋃ x ∈ X.filter (Apex T X Y), {p ∈ Lab T X Y G S | p.1 x = {v}} := by
    ext p
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro hp
      obtain ⟨x, hx, ex⟩ := hp.1.single_row hv
      exact ⟨x, Finset.mem_filter.2 ⟨hx, hx, hp.1.pair_at hv iso hx ex⟩, hp, ex⟩
    · rintro ⟨x, -, hp, -⟩; exact hp
  have fin (x : α) : {p ∈ Lab T X Y G S | p.1 x = {v}}.Finite :=
    (lab_finite T X Y G S).subset fun _ h => h.1
  have sum (A : Finset α) (hA : A ⊆ X.filter (Apex T X Y)) :
      (⋃ x ∈ A, {p ∈ Lab T X Y G S | p.1 x = {v}}).ncard = A.card * (2 * N) := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert x A hx ih =>
      have apex := (Finset.mem_filter.1 (hA (Finset.mem_insert_self x A))).2
      have disj : Disjoint {p ∈ Lab T X Y G S | p.1 x = {v}}
          (⋃ x ∈ A, {p ∈ Lab T X Y G S | p.1 x = {v}}) := by
        rw [disjoint_left]
        rintro p ⟨hp, ex⟩ hq
        simp only [mem_iUnion, exists_prop] at hq
        obtain ⟨x', hx', -, ex'⟩ := hq
        have xX' := (Finset.mem_filter.1 (hA (Finset.mem_insert_of_mem hx'))).1
        exact hx (by rwa [hp.1.rows.injOn apex.1 xX' (ex.trans ex'.symm)])
      rw [Finset.set_biUnion_insert, ncard_union_eq disj (fin x)
        (A.finite_toSet.biUnion fun x _ => fin x), slice_card h hv iso apex small,
        ih ((Finset.subset_insert _ _).trans hA), Finset.card_insert_of_notMem hx]
      ring
  rw [eq, sum _ subset_rfl, apex_card h ⟨v, hv⟩]
  ring

end SignProjection.Boundary
