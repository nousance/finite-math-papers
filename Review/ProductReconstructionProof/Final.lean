module

public import Review.ProductReconstructionProof.Program
public import Review.ProductReconstructionProof.Basis
public import Review.ProductQuotaProof.SignedTable
public import Review.BinaryProductProof.FrontParityTable

@[expose] public section

/-! # The graph is determined, and tables at maximal pairs -/

namespace SignProjection.Reconstruct

open Set SignProjection.Front SignProjection.Quota
open scoped Classical

variable {α β V W : Type} {T : α → β → Bool} {X : Finset α} {Y : Finset β}
  {G : SimpleGraph V} {S : Finset V} {H : SimpleGraph W} {R : Finset W}
  {e : α → Finset V} {f : β → Finset V} {r : α → Bool} {c : β → Bool}
  {e' : α → Finset W} {f' : β → Finset W} {r' : α → Bool} {c' : β → Bool}

noncomputable def sign (b : Bool) : ℝ := if b = true then -1 else 1

theorem sign_or (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> simp [sign]

theorem sign_inj {a b : Bool} (h : sign a = sign b) : a = b := by
  cases a <;> cases b <;> simp [sign] at h ⊢ <;> norm_num at h

theorem sign_card {K : SimpleGraph V} {A B : Finset V} (hA : A ∈ cliqueSets K S)
    (hB : B ∈ cliqueSets Kᶜ S) :
    1 - 2 * ((A ∩ B).card : ℝ) = sign (decide ((A ∩ B).Nonempty)) := by
  have := inter_le hA hB
  by_cases h : (A ∩ B).Nonempty
  · have : (A ∩ B).card = 1 := by have := Finset.card_pos.2 h; omega
    rw [this, decide_eq_true h]; norm_num [sign]
  · rw [Finset.not_nonempty_iff_eq_empty.1 h]; simp [sign]

/-- Two graphs with the same table have the same clique polynomial. -/
theorem Labels.poly (h : Labels T X Y G S e f r c) (h' : Labels T X Y H R e' f' r' c') :
    cliquePoly G S = cliquePoly H R := by
  let a := h.rows.equiv
  let a' := h'.rows.equiv
  let b := h.cols.equiv
  let b' := h'.cols.equiv
  have ha (x) : e (a.symm x).val = x.val := congrArg Subtype.val (a.apply_symm_apply x)
  have hb (y) : f (b.symm y).val = y.val := congrArg Subtype.val (b.apply_symm_apply y)
  refine signed_same (G := G) (H := H) (S := S) (T := R) (a.symm.trans a') (b.symm.trans b')
    (r := fun C => sign (r (a.symm C).val ^^ r' (a.symm C).val))
    (c := fun D => sign (c (b.symm D).val ^^ c' (b.symm D).val))
    (fun _ => sign_or _) (fun _ => sign_or _) fun C D => ?_
  set x := a.symm C with hx
  set y := b.symm D with hy
  have eC : C.val = e x.val := (ha C).symm
  have eD : D.val = f y.val := (hb D).symm
  change 1 - 2 * ((C.val ∩ D.val).card : ℝ) = _ * _ * (1 - 2 * ((e' x.val ∩ f' y.val).card : ℝ))
  rw [sign_card C.property D.property, sign_card (h'.rows.mapsTo x.property)
    (h'.cols.mapsTo y.property), ← sign_xor, ← sign_xor, eC, eD]
  congr 1
  have u := h.value x.val x.property y.val y.property
  have v := h'.value x.val x.property y.val y.property
  rw [u] at v
  revert v
  generalize decide (e x.val ∩ f y.val).Nonempty = p
  generalize decide (e' x.val ∩ f' y.val).Nonempty = q
  cases r x.val <;> cases r' x.val <;> cases c y.val <;> cases c' y.val <;> cases p <;> cases q <;>
    simp

theorem Labels.recognize [Fintype V] [Fintype W] (hG : Threshold G) (hH : Threshold H)
    (h : Labels T X Y G Finset.univ e f r c) (h' : Labels T X Y H Finset.univ e' f' r' c') :
    Nonempty (G ≃g H) := by
  refine hG.determined hH fun k => ?_
  have := congrArg (fun p => p.coeff k) (h.poly h')
  simp only [cliquePoly_coeff] at this
  exact_mod_cast this

theorem card_lt (G : SimpleGraph V) (S : Finset V) : S.card < cl G S := by
  have : insert ∅ (S.image fun v => ({v} : Finset V)) ⊆ cliqueSets G S := by
    intro C hC
    rcases Finset.mem_insert.1 hC with rfl | hC
    · exact empty_mem _ _
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hC
      exact single_mem _ hv
  have := Finset.card_le_card this
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ Finset.singleton_injective] at this
  exact this

theorem reconstruct {α β : Type} [LinearOrder α] [LinearOrder β] {T : α → β → Bool} {X : Finset α}
    {Y : Finset β} {m : ℕ} {G : SimpleGraph (Fin m)} {e : α → Finset (Fin m)}
    {f : β → Finset (Fin m)} {r : α → Bool} {c : β → Bool} (t : Threshold G)
    (h : Labels T X Y G Finset.univ e f r c) :
    ∃ M, recover (X.card + Y.card) T X Y = some M ∧ M.1.length = m ∧ Good T X Y M ∧
      Nonempty (G ≃g placed (places M.1) m) := by
  have lt := card_lt G Finset.univ
  rw [← h.card_rows] at lt
  obtain ⟨M, eq, len, g⟩ := recover_good (X.card + Y.card) h (Reconstruct.Threshold.peel t _) (by omega)
  rw [Finset.card_univ, Fintype.card_fin] at len
  refine ⟨M, eq, len, g, t.determined (placed_threshold _ _) fun k => ?_⟩
  have p := h.poly g
  have q : cliquePoly (placed (places M.1) m) Finset.univ = wordPoly (places M.1) m :=
    word_cliquePoly (Equiv.refl _) (placed_numbers _ m)
  rw [len] at p
  have p := p.trans q.symm
  have := congrArg (fun p => p.coeff k) p
  simp only [cliquePoly_coeff] at this
  exact_mod_cast this

/-- Tables at maximal pairs belong to threshold graphs. -/
theorem extreme_labels {α β : Type} {T : α → β → Bool} {X : Finset α} {Y : Finset β} {m : ℕ}
    (h : Parity.Extreme (matrix T X Y) m) : ∃ G : SimpleGraph (Fin m), Threshold G ∧
      ∃ e f r c, Labels T X Y G Finset.univ e f r c := by
  obtain ⟨G, t, x, y, r, c, hr, hc, value⟩ := h.model
  have pull {γ : Type} {Z : Finset γ} {Q : Set (Finset (Fin m))} (g : {z // z ∈ Z} ≃ Q) :
      BijOn (fun z => if h : z ∈ Z then (g ⟨z, h⟩).val else ∅) Z Q := by
    refine ⟨fun z hz => ?_, fun z hz z' hz' q => ?_, fun C hC => ?_⟩
    · have hz : z ∈ Z := hz
      simp only [hz, dite_true]; exact (g ⟨z, hz⟩).property
    · have hz : z ∈ Z := hz
      have hz' : z' ∈ Z := hz'
      simp only [hz, hz', dite_true] at q
      exact congrArg Subtype.val (g.injective (Subtype.ext q))
    · refine ⟨(g.symm ⟨C, hC⟩).val, (g.symm ⟨C, hC⟩).property, ?_⟩
      simp
  have q1 : (cliqueSets G Finset.univ : Set (Finset (Fin m))) =
      {C : Finset (Fin m) | G.IsClique ↑C} := by
    ext C; simp [mem_cliqueSets]
  have q2 : (cliqueSets Gᶜ Finset.univ : Set (Finset (Fin m))) =
      {C : Finset (Fin m) | G.IsIndepSet ↑C} := by
    ext C; simp [mem_cliqueSets, SimpleGraph.isClique_compl]
  refine ⟨G, t, fun z => if h : z ∈ X then (x ⟨z, h⟩).val else ∅,
    fun z => if h : z ∈ Y then (y ⟨z, h⟩).val else ∅,
    fun z => if h : z ∈ X then decide (r ⟨z, h⟩ = -1) else false,
    fun z => if h : z ∈ Y then decide (c ⟨z, h⟩ = -1) else false, ?_, ?_, fun a ha b hb => ?_⟩
  · rw [q1]; exact pull (Q := {C : Finset (Fin m) | G.IsClique ↑C}) x
  · rw [q2]; exact pull (Q := {C : Finset (Fin m) | G.IsIndepSet ↑C}) y
  · simp only [ha, hb, dite_true]
    apply sign_inj
    have s (z : ℝ) (h : z = 1 ∨ z = -1) : sign (decide (z = -1)) = z := by
      rcases h with rfl | rfl <;> norm_num [sign]
    rw [sign_xor, sign_xor, s _ (hr _), s _ (hc _)]
    have l : (Matrix.of fun i j => 1 - 2 * matrix T X Y i j) ⟨a, ha⟩ ⟨b, hb⟩ = sign (T a b) := by
      change 1 - 2 * (if T a b = true then (1 : ℝ) else 0) = _
      cases T a b <;> norm_num [sign]
    rw [l.symm.trans (value ⟨a, ha⟩ ⟨b, hb⟩), mul_assoc, mul_assoc]
    congr 2
    rw [← sign_card (S := Finset.univ) (K := G)
      (mem_cliqueSets.2 ⟨Finset.subset_univ _, (x ⟨a, ha⟩).property⟩)
      (mem_cliqueSets.2 ⟨Finset.subset_univ _,
        (SimpleGraph.isClique_compl _).2 (y ⟨b, hb⟩).property⟩)]
    change 1 - 2 * (((x ⟨a, ha⟩).val ∩ (y ⟨b, hb⟩).val).card : ℝ) = _
    congr!

theorem extreme_lt {α β : Type} {T : α → β → Bool} {X : Finset α} {Y : Finset β} {m : ℕ}
    (h : Parity.Extreme (matrix T X Y) m) : m < X.card + Y.card := by
  obtain ⟨G, -, e, f, r, c, l⟩ := extreme_labels h
  have lt := card_lt G Finset.univ
  rw [← l.card_rows, Finset.card_univ, Fintype.card_fin] at lt
  omega

end SignProjection.Reconstruct
