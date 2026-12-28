module

public import Review.BinaryProductProof.SpectrumKernel
public import Review.BinaryProductProof.SpectrumWord

@[expose] public section

/-!
# Fitting a prescribed label to the retained rows and one exceptional row

The distinguished row fixes every column phase. The label then fixes
the ordinary values on the chosen representative of each projected
class. These values determine both the ordinary words and the signs
of all the other slots.
-/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy Labels
open scoped Classical

section

variable {I J : Type} [Fintype I] {h : ℕ} {E : Finset I}
    {A : Matrix I J ℝ} {z : I}

private lemma unique_turn {a b : Bool} {x : ℝ} (hx : IsSign x)
    (he : turn a x = turn b x) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (hx.ne_neg he).elim
  · exact (hx.ne_neg he.symm).elim
  · rfl

private lemma undo_turn {x y : ℝ} {a : Bool} (he : turn a x = turn a y) : x = y := by
  simpa only [turn_twice] using congrArg (turn a) he

private lemma group_out (c : Classes A E) : group A E c.out = c :=
  representative _ c

/-- Undo the column phase and slot sign of the representative at coordinate k. -/
private def input (L : Label A E h) (γ : J → Bool) (i : Outside E) (k : Fin h) : ℝ :=
  let c := L.1.symm k
  turn (L.2.1 c) (turn (γ c.out) (A i.val c.out))

private lemma input_rep (L : Label A E h) (γ : J → Bool) (i : Outside E)
    (c : Classes A E) :
    input L γ i (L.1 c) = turn (L.2.1 c) (turn (γ c.out) (A i.val c.out)) := by
  simp only [input, Equiv.symm_apply_apply]

/-- The relative sign of the projected column transports the label
from its chosen representative to the slot of that column. -/
private lemma orientations (L : Label A E h) (γ : J → Bool) :
    ∃ s : J → Bool, ∀ (i : Outside E) (j : J),
      turn (s j) (input L γ i (L.1 (group A E j))) = turn (γ j) (A i.val j) := by
  let u (j : J) := (chosen (remaining A E).transpose j).1
  refine ⟨fun j => γ j ^^ (u j ^^ (γ (group A E j).out ^^ L.2.1 (group A E j))), ?_⟩
  intro i j
  rw [input_rep, ← turn_product, ← turn_product, ← turn_product, turn_twice, turn_twice]
  exact congrArg (turn (γ j)) (chosen_eq (remaining A E).transpose j i).symm

/-- The data recoverable from the distinguished row in any aligned fit. -/
private lemma read_anchor {d : Code E J h} {L : Label A E h} (hz : z ∈ E)
    (fd : Fits A z d) (ad : Aligned A z d L) (j : J) :
    turn (d.cs j) (turn L.2.2 1) = A z j := by
  have eq := fd.1 j
  rw [d.inside z hz, ad.1, show rel d.slot z z j = false by simp [rel]] at eq
  exact eq

/-- Representatives realize the entire ordinary row before normalization. -/
private lemma read_input {d : Code E J h} {L : Label A E h}
    (fd : Fits A z d) (ad : Aligned A z d L) (i : Outside E) (k : Fin h) :
    turn (d.rs i.val) (turn ((d.word i).val k) 1) = input L d.cs i k := by
  obtain ⟨c, rfl⟩ := L.1.surjective k
  have eq := fd.2 i c.out
  rw [d.outside, ad.2.1, group_out, ad.2.2, turn_order (d.rs i.val)] at eq
  rw [input_rep, ← eq, turn_twice, turn_twice]

end

variable {I J : Type} [Fintype I] [Fintype J] {h : ℕ} {E : Finset I}
    {A : Matrix I J ℝ} {z : I}

private lemma ordinary_nonempty (p : High A h) (small : E.card ≤ 2) (m : Minimal A E) :
    Nonempty (Outside E) := by
  have lower := (p.projection small m.1).1.ge.trans (remaining A E).rank_le_card_height
  exact Fintype.card_pos_iff.mp ((show 0 < h from (by decide : 0 < 5).trans_le p.size).trans_le lower)

private lemma input_sign (p : High A h) (L : Label A E h) (γ : J → Bool) (i : Outside E)
    (k : Fin h) : IsSign (input L γ i k) :=
  turn_sign _ (turn_sign _ (p.signs _ _))

/-- Oriented columns agreeing on all ordinary rows and on z agree
everywhere by minimality. Reducedness then identifies their labels. -/
private lemma columns_unique (p : High A h) (m : Minimal A E) (hz : z ∈ E)
    (γ : J → Bool) {j k : J} (anchor : turn (γ j) (A z j) = turn (γ k) (A z k))
    (ordinary : ∀ i : Outside E, turn (γ j) (A i.val j) = turn (γ k) (A i.val k)) :
    j = k := by
  let v (t : J) (i : I) := turn (γ t) (A i t)
  let V := Submodule.span ℝ (Set.range A.col)
  have mem (t : J) : v t ∈ V := by
    have ht : A.col t ∈ V := Submodule.subset_span (Set.mem_range_self t)
    unfold v
    cases γ t
    · exact ht
    · exact V.neg_mem ht
  have eq : v j = v k := by
    apply sub_eq_zero.mp
    apply m.determined hz (V.sub_mem (mem j) (mem k))
    · exact fun i hi => sub_eq_zero.mpr (ordinary ⟨i, mem_compl.mpr hi⟩)
    · exact sub_eq_zero.mpr anchor
  exact congrArg Prod.snd (p.col.unique (γ j,j) (γ k,k) (congrFun eq))

/-- Every labelling admits a code realizing all ordinary entries and
the distinguished exceptional row. Other exceptional phases remain free. -/
theorem fit_exists (p : High A h) (small : E.card ≤ 2) (m : Minimal A E)
    (hz : z ∈ E) (L : Label A E h) :
    ∃ d : Code E J h, Fits A z d ∧ Aligned A z d L := by
  have anchor (j : J) : ∃ b : Bool, turn b (A z j) = turn L.2.2 1 := by
    rcases (turn_sign L.2.2 (Or.inl rfl)).eq_or_neg (p.signs z j) with e | e
    · exact ⟨false, e.symm⟩
    · exact ⟨true, e.symm⟩
  choose γ hγ using anchor
  obtain ⟨s, hs⟩ := orientations L γ
  let u (j : J) := (L.1 (group A E j), s j)
  have hu : Function.Injective u := by
    intro j k eq
    have coord : L.1 (group A E j) = L.1 (group A E k) := congrArg Prod.fst eq
    have bit : s j = s k := congrArg Prod.snd eq
    apply columns_unique p m hz γ ((hγ j).trans (hγ k).symm)
    intro i
    rw [← hs i j, ← hs i k, bit, coord]
  have rep (c : Classes A E) : s c.out = L.2.1 c := by
    obtain ⟨i⟩ := ordinary_nonempty p small m
    have eq := hs i c.out
    rw [group_out] at eq
    apply unique_turn (input_sign p L γ i (L.1 c))
    rw [eq, input_rep, turn_twice]
  have height : 1 ≤ h := (by decide : 1 ≤ 5).trans p.size
  choose w hw using fun i : Outside E =>
    (word_normalize height (input L γ i) (input_sign p L γ i)).exists
  have dec (i : Outside E) (j : J) :
      turn (γ j) (turn (w i).1 (turn (s j) (turn ((w i).2.val (u j).1) 1))) = A i.val j := by
    rw [turn_order (w i).1 (s j), hw]
    exact (congrArg (turn (γ j)) (hs i j)).trans (turn_twice _ _)
  have inj : Function.Injective (fun i => (w i).2) := by
    intro i i' eq
    change (w i).2 = (w i').2 at eq
    apply Subtype.ext
    refine congrArg Prod.snd (p.row.unique ((w i).1,i.val) ((w i').1,i'.val) ?_)
    intro j
    change turn (w i).1 (A i.val j) = turn (w i').1 (A i'.val j)
    rw [← dec i j, ← dec i' j, turn_order _ (γ j), turn_order (w i').1 (γ j),
      turn_twice, turn_twice, eq]
  let r (i : I) := if hi : i ∈ E then L.2.2 else (w ⟨i, mem_compl.mpr hi⟩).1
  let d : Code E J h := (⟨u, hu⟩, ⟨fun i => (w i).2, inj⟩, r, γ)
  have rz : d.rs z = L.2.2 := dite_eq_left hz
  refine ⟨d, ⟨?_, ?_⟩, rz, fun _ => rfl, rep⟩
  · intro j
    rw [d.inside z hz, rz, show rel d.slot z z j = false by simp [rel]]
    change turn (γ j) (turn L.2.2 1) = A z j
    rw [← hγ j, turn_twice]
  · intro i j
    have ri : d.rs i.val = (w i).1 := dite_eq_right (mem_compl.mp i.property)
    rw [d.outside, ri]
    exact dec i j

/-- The anchor and the ordinary rows fix both injections, all column
phases, and every ordinary row phase for the prescribed label. -/
theorem fit_unique (p : High A h) (small : E.card ≤ 2) (m : Minimal A E)
    (hz : z ∈ E) (L : Label A E h) {d e : Code E J h}
    (fd : Fits A z d) (ad : Aligned A z d L) (fe : Fits A z e) (ae : Aligned A z e L) :
    d.slot = e.slot ∧ d.word = e.word ∧ d.cs = e.cs ∧ ∀ i ∉ E, d.rs i = e.rs i := by
  have cs : d.cs = e.cs := by
    funext j
    exact unique_turn (turn_sign L.2.2 (Or.inl rfl))
      ((read_anchor hz fd ad j).trans (read_anchor hz fe ae j).symm)
  have words (i : Outside E) : (d.rs i.val, d.word i) = (e.rs i.val, e.word i) := by
    have height : 1 ≤ h := (by decide : 1 ≤ 5).trans p.size
    apply (word_normalize height (input L d.cs i) (input_sign p L d.cs i)).unique
    · exact read_input fd ad i
    · rw [cs]
      exact read_input fe ae i
  have word : d.word = e.word := Function.Embedding.ext fun i => congrArg Prod.snd (words i)
  have rs (i : Outside E) : d.rs i.val = e.rs i.val := congrArg Prod.fst (words i)
  refine ⟨?_, word, cs, fun i hi => rs ⟨i, mem_compl.mpr hi⟩⟩
  obtain ⟨i⟩ := ordinary_nonempty p small m
  refine Function.Embedding.ext fun j => Prod.ext ((ad.2.1 j).trans (ae.2.1 j).symm) ?_
  have eq := (fd.2 i j).trans (fe.2 i j).symm
  rw [d.outside, e.outside, cs, rs, word, ad.2.1, ae.2.1] at eq
  exact unique_turn (turn_sign _ (Or.inl rfl)) (undo_turn (undo_turn eq))

end SignProjection.Spectrum
