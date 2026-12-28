module

public import Review.BinaryProductProof.SpectrumRealize
public import Review.BinaryProductProof.SpectrumPairs
public import Review.BinaryProductProof.SpectrumCensus
public import Review.BinaryProductProof.SpectrumAligned
public import Review.BinaryProductProof.SpectrumSound

@[expose] public section

/-! # Recovery of a code and counting the labelled matrices -/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy Labels
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {h : ℕ} {E : Finset I}
    {A : Matrix I J ℝ} {z : I}

/-- All slots occupied implies a single exceptional row. -/
theorem full_pairs (p : High A h) (small : E.card ≤ 2) (m : Minimal A E) (hz : z ∈ E)
    (full : Fintype.card J = 2*h) : E.card = 1 := by
  let L : Label A E h := (Fintype.equivFinOfCardEq (p.projection small m.1).2, fun _ => false, false)
  obtain ⟨u, f, _⟩ := fit_exists p small m hz L
  exact (exceptional p small m hz u f).1 full

/-- Completing the exceptional phases gives exactly one code per label. -/
theorem complete_label (p : High A h) (small : E.card ≤ 2) (m : Minimal A E) (hz : z ∈ E)
    (L : Label A E h) : ∃! d : Code E J h, d.decode z = A ∧ Aligned A z d L := by
  obtain ⟨u, f, a⟩ := fit_exists p small m hz L
  have phase := (exceptional p small m hz u f).2
  choose b hb using fun i : ↥E => (phase i.val i.property).exists
  let r (i : I) := if hi : i ∈ E then b ⟨i, hi⟩ else u.rs i
  let d : Code E J h := (u.slot, u.word, r, u.cs)
  have ri (i : I) (hi : i ∈ E) : d.rs i = b ⟨i, hi⟩ := dite_eq_left hi
  have ro (i : Outside E) : d.rs i.val = u.rs i.val := dite_eq_right (mem_compl.mp i.property)
  have rz : d.rs z = u.rs z := by
    rw [ri z hz]
    apply (phase z hz).unique (hb ⟨z,hz⟩)
    intro j
    have h := f.1 j
    rw [u.inside z hz] at h
    exact h.symm
  have dec : d.decode z = A := by
    ext i j
    by_cases hi : i ∈ E
    · rw [d.inside z hi, ri i hi]
      exact (hb ⟨i,hi⟩ j).symm
    · let t : Outside E := ⟨i, mem_compl.mpr hi⟩
      have eq := f.2 t j
      rw [u.outside] at eq
      change d.decode z t.val j = _
      rw [d.outside, ro]
      exact eq
  refine ⟨d, ⟨dec, rz.trans a.1, a.2⟩, ?_⟩
  rintro e ⟨he, ae⟩
  have fe : Fits A z e := by simp [Fits, he]
  obtain ⟨slot, word, cs, rs⟩ := fit_unique p small m hz L fe ae f a
  have same : e.rs = d.rs := by
    funext i
    by_cases hi : i ∈ E
    · rw [ri i hi]
      refine (phase i hi).unique ?_ (hb ⟨i,hi⟩)
      intro j
      have eq := e.inside z hi j
      rw [he, slot, cs] at eq
      exact eq
    · exact (rs i hi).trans (ro ⟨i, mem_compl.mpr hi⟩).symm
  exact Prod.ext slot (Prod.ext word (Prod.ext same cs))

lemma nonempty_of_drop (drop : Drops A E) : E.Nonempty := by
  by_contra! emp
  subst E
  let keep : I → Outside (∅ : Finset I) := fun i => ⟨i,by simp⟩
  exact (not_le.mpr drop) ((remaining A ∅).rank_submatrix_le keep id)

lemma High.range_ok (p : High A h) (small : E.card ≤ 2) (m : Minimal A E) :
    RangeOK E J h := by
  obtain ⟨z,hz⟩ := nonempty_of_drop m.1
  exact ⟨p.size,p.sizes.1,p.above,⟨z,hz⟩,small,full_pairs p small m hz⟩

theorem High.unique (p : High A h) : ∃! E : Finset I, E.card ≤ 2 ∧ Minimal A E := by
  obtain ⟨E,small,m⟩ := p.support
  have c := p.sizes.1
  have many := (abundant p.size (by omega) p.above).1
  refine ⟨E,⟨small,m⟩,?_⟩
  rintro F ⟨small',n⟩
  exact Subset.antisymm ((decisive p n E (by omega)).mp m.1)
    ((decisive p m F (by omega)).mp n.1)

/-- The description is exact, for every designated exceptional row. -/
theorem identified (hz : z ∈ E) (r : RangeOK E J h) :
    (High A h ∧ Minimal A E) ↔ ∃ d : Code E J h, d.decode z = A := by
  constructor
  · rintro ⟨p,m⟩
    let L : Label A E h :=
      (Fintype.equivFinOfCardEq (p.projection r.small m.1).2, fun _ => false, false)
    obtain ⟨d,⟨eq,_⟩,_⟩ := complete_label p r.small m hz L
    exact ⟨d,eq⟩
  · rintro ⟨d,rfl⟩
    exact d.sound hz r

/-- The denominator counts independent choices of the labelling of the
h classes, their signs and the sign of the designated row. -/
theorem fixed_count (r : RangeOK E J h) :
    (sector I J E h).Finite ∧
    h.factorial * 2^(h+1) * (sector I J E h).ncard =
      (2*h).descFactorial (Fintype.card J) * (H h).descFactorial (Fintype.card I - E.card) *
        2^(Fintype.card I + Fintype.card J) := by
  obtain ⟨z,hz⟩ := r.nonempty
  apply count_fibre hz r (fun d => d.sound hz r)
  · intro d
    obtain ⟨p,m⟩ := d.sound hz r
    exact label_unique p r.small m d z (d.reflects z r)
  · exact fun _ p m => complete_label p r.small m hz

end SignProjection.Spectrum
