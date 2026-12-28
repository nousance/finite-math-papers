module

public import Review.BinaryProductProof.SpectrumSlots

@[expose] public section

/-!
# Distinguishing rows in a decoded sign table

The two columns of a paired coordinate have opposite relative signs on
the ordinary and exceptional rows. Ordinary rows are then distinguished
by their normalized words. If two exceptional rows occur, the unpaired
column distinguishes them.
-/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy Labels
open scoped Classical

variable {I J : Type} [Fintype I] {h : ℕ} {E : Finset I} {z : I}

namespace Code

/-- Entry bit before applying the independent row and column phases. -/
private def raw (d : Code E J h) (z i : I) (j : J) : Bool :=
  if hi : i ∈ E then rel d.slot z i j else
    (d.slot j).2 ^^ (d.word ⟨i,mem_compl.mpr hi⟩).val (d.slot j).1

private lemma read (d : Code E J h) (z i : I) (j : J) :
    d.decode z i j = turn (d.cs j) (turn (d.rs i) (turn (d.raw z i j) 1)) := by
  by_cases hi : i ∈ E
  · simp only [d.inside z hi, raw, dite_eq_left hi]
  · rw [d.outside z ⟨i,mem_compl.mpr hi⟩ j]
    simp only [raw, dite_eq_right hi, turn_product]

theorem signed (d : Code E J h) (z : I) : ∀ i j, IsSign (d.decode z i j) := by
  intro i j
  rw [d.read]
  exact turn_sign _ (turn_sign _ (turn_sign _ (Or.inl rfl)))

private lemma cancel_turn {x y : ℝ} {b : Bool} :
    turn b x = turn b y ↔ x = y :=
  (show Function.Involutive (turn b) from turn_twice b).injective.eq_iff

private lemma contrast (a b c v w : Bool) :
    turn a (turn c (turn v 1)) =
      turn (a ^^ (b ^^ true)) (turn b (turn c (turn w 1))) ↔ v ≠ w := by
  rw [← turn_product, ← turn_product, turn_order true b, turn_twice,
    turn_order true c, cancel_turn, cancel_turn]
  cases v <;> cases w <;> norm_num [turn]

/-- Orient one paired column to agree with its mate on precisely the
ordinary rows. -/
theorem twins [Fintype J] (d : Code E J h) (z : I) (r : RangeOK E J h) :
    ∃ j k : J, ∃ t : Bool, ∀ i, ((d.decode z i j = turn t (d.decode z i k)) ↔ i ∉ E) := by
  obtain ⟨j,pj⟩ := paired_exists d.slot r.size r.columns
  obtain ⟨k,same,flip,pk⟩ := mate d.slot pj
  refine ⟨j, k, d.cs j ^^ (d.cs k ^^ true), ?_⟩
  intro i
  rw [d.read, d.read, contrast]
  by_cases hi : i ∈ E
  · simp [raw, hi, rel, pj, pk]
  · simp [raw, hi, same, flip]

private lemma compare (d : Code E J h) {i l : I} {t : Bool}
    (eq : ∀ j, d.decode z i j = turn t (d.decode z l j)) :
    ∃ u : Bool, ∀ j, d.raw z i j = (u ^^ d.raw z l j) := by
  refine ⟨d.rs i ^^ (t ^^ d.rs l), ?_⟩
  intro j
  have he := eq j
  rw [d.read, d.read, turn_order t (d.cs j), cancel_turn] at he
  have hf := congrArg (turn (d.rs i)) he
  rw [turn_twice, turn_product t, turn_product (d.rs i), turn_product] at hf
  exact Model.bit_inj hf

variable [Fintype J]

private lemma ordinary (d : Code E J h) (r : RangeOK E J h)
    (i l : Outside E) (u : Bool) (eq : ∀ j, d.raw z i.val j = (u ^^ d.raw z l.val j)) :
    i = l := by
  have all (q : Fin h) : (d.word i).val q = (u ^^ (d.word l).val q) := by
    obtain ⟨j,hj⟩ := slots_onto d.slot r.columns q
    have he := eq j
    simp only [raw, dite_eq_right (mem_compl.mp i.property), dite_eq_right (mem_compl.mp l.property),
      Bool.xor_left_comm u, Bool.xor_right_inj] at he
    rwa [← hj]
  let q : Fin h := ⟨0, by have := r.size; omega⟩
  have hu := all q
  rw [(d.word i).property q rfl, (d.word l).property q rfl, Bool.xor_false] at hu
  apply d.word.injective
  apply Subtype.ext
  funext p
  rw [all p, ← hu, Bool.false_xor]

private lemma exceptional (d : Code E J h) (hz : z ∈ E) (r : RangeOK E J h)
    {i l : I} (hi : i ∈ E) (hl : l ∈ E)
    (u : Bool) (eq : ∀ j, d.raw z i j = (u ^^ d.raw z l j)) : i = l := by
  rcases r.columns with odd | even
  · obtain ⟨j,single⟩ := single_exists d.slot r.size odd
    obtain ⟨k,pair⟩ := paired_exists d.slot r.size r.columns
    have hu := eq k
    simp [raw, hi, hl, rel, pair] at hu
    have he := eq j
    simp [raw, hi, hl, rel, single, hu] at he
    by_cases iz : i = z
    · exact iz.trans (he.mp iz).symm
    have le : #(E.erase z) ≤ 1 := by have := card_erase_add_one hz; have := r.small; omega
    exact card_le_one_iff.mp le (mem_erase.mpr ⟨iz,hi⟩)
      (mem_erase.mpr ⟨fun h => iz (he.mpr h),hl⟩)
  · exact card_le_one_iff.mp (r.one even).le hi hl

private lemma same_row (d : Code E J h) (hz : z ∈ E) (r : RangeOK E J h)
    {i l : I} (t : Bool) (eq : ∀ j, d.decode z i j = turn t (d.decode z l j)) : i = l := by
  obtain ⟨j,k,w,test⟩ := d.twins z r
  have region : i ∉ E ↔ l ∉ E := by
    rw [← test i, ← test l, eq j, eq k, turn_order w t, cancel_turn]
  obtain ⟨u,hu⟩ := d.compare eq
  by_cases hi : i ∈ E
  · exact d.exceptional hz r hi (of_not_not (fun hl => region.mpr hl hi)) u hu
  · exact congrArg Subtype.val (d.ordinary (z := z) r ⟨i,mem_compl.mpr hi⟩
      ⟨l,mem_compl.mpr (region.mp hi)⟩ u hu)

/-- Distinct row labels cannot give the same or opposite sign words. -/
theorem rows (d : Code E J h) (hz : z ∈ E) (r : RangeOK E J h) :
    Reduced (d.decode z).row := by
  constructor
  · intro i l he
    exact d.same_row hz r (i := i) (l := l) false he
  · intro i l he
    have hil := d.same_row hz r (i := i) (l := l) true he
    subst l
    obtain ⟨j,_⟩ := paired_exists d.slot r.size r.columns
    have hj : d.decode z i j = -d.decode z i j := he j
    exact sign_ne_zero (d.signed z i j) (by linarith only [hj])

end Code
end SignProjection.Spectrum
end
