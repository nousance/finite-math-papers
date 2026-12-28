module

public import FiniteMath.FiniteLaw.JSSShannonCountingLaw

@[expose] public section

/-!
# Canonical labels cover exactly the original-law dominant events

Reanchoring a proportional block at its least row divides every multiplier
by the new anchor multiplier. Closure of the finite law symmetry group makes
this operation remain inside the canonical label set.
-/

noncomputable section
namespace JSS.Shannon.Counting
open Finset Matrix JSS.Multiplicity
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]
    {w : ι → ℝ} {a : ι → F} {n k : ℕ}

theorem zeroRows_label {G : Finset F} {X : Matrix (Fin n) (Fin n) F}
    (hX : zeroRows k X) : ∃ L : RowLabel G n k, rowEvent L X := by
  obtain ⟨S, hS, hz⟩ := hX
  refine ⟨.inl ⟨S, hS⟩, ?_⟩
  intro j i hi
  exact hz i hi j

theorem proportionalRows_label (hnz : ∃ i, a i ≠ 0)
    {X : Matrix (Fin n) (Fin n) F}
    (hX : proportionalRows {t | Multipliers.IsLawMultiplier w a t} k X) :
    ∃ P : PropLabel (lawScalars w a hnz) n k, rowEvent (.inr P) X := by
  obtain ⟨S, hS, r, hr, g, hgr, hg, hrel⟩ := hX
  let T : PropSupport n k := ⟨S, hS⟩
  let s := anchor T
  have hs : s ∈ S := anchor_mem T
  let coeff (i : S.erase s) : lawScalars w a hnz :=
    ⟨g i / g s, (mem_lawScalars hnz _).mpr
      (multiplier_div (hg i (mem_of_mem_erase i.property)).2 (hg s hs).2)⟩
  let P : PropLabel (lawScalars w a hnz) n k := ⟨T, coeff⟩
  refine ⟨P, ?_⟩
  intro j i hi
  change X i j = propMultiplier P i * X s j
  by_cases his : i = s
  · subst i
    rw [show propMultiplier P s = 1 from propMultiplier_anchor P, one_mul]
  · have him : i ∈ S.erase s := mem_erase.mpr ⟨his, hi⟩
    have hc : propMultiplier P i = g i / g s :=
      propMultiplier_erase P ⟨i, him⟩
    rw [hc, hrel i hi j, hrel s hs j]
    have hgs : g s ≠ 0 := (hg s hs).1
    field_simp

theorem rowEvent_dominant (hnz : ∃ i, a i ≠ 0)
    (L : RowLabel (lawScalars w a hnz) n k) (X : Matrix (Fin n) (Fin n) F)
    (hX : rowEvent L X) : rowDominant {t | Multipliers.IsLawMultiplier w a t} k X := by
  cases L with
  | inl Z =>
      exact Or.inl ⟨Z.val, Z.property, fun i hi j => hX j i hi⟩
  | inr P =>
      apply Or.inr
      refine ⟨P.1.val, P.1.property, anchor P.1, anchor_mem P.1,
        propMultiplier P, propMultiplier_anchor P, ?_, ?_⟩
      · intro i hi
        by_cases his : i = anchor P.1
        · subst i
          simpa only [propMultiplier_anchor, Set.mem_ofPred_eq] using
            (show (1 : F) ≠ 0 ∧ Multipliers.IsLawMultiplier w a 1 from
              ⟨one_ne_zero, Multiplicity.one_isLawMultiplier w a⟩)
        · have him : i ∈ P.1.val.erase (anchor P.1) := mem_erase.mpr ⟨his, hi⟩
          have hc := (mem_lawScalars hnz _).mp (P.2 ⟨i, him⟩).property
          simpa only [propMultiplier_erase P ⟨i, him⟩, Set.mem_ofPred_eq] using ⟨hc.1, hc⟩
      · exact fun i hi j => hX j i hi

/-- The canonical row labels cover exactly the two dominant row mechanisms. -/
theorem rowDominant_iff_labels (hnz : ∃ i, a i ≠ 0) (X : Matrix (Fin n) (Fin n) F) :
    rowDominant {t | Multipliers.IsLawMultiplier w a t} k X ↔
      ∃ L : RowLabel (lawScalars w a hnz) n k, rowEvent L X := by
  constructor
  · intro hX
    rcases hX with hz | hp
    · exact zeroRows_label hz
    · obtain ⟨P, hP⟩ := proportionalRows_label hnz hp
      exact ⟨.inr P, hP⟩
  · rintro ⟨L, hL⟩
    exact rowEvent_dominant hnz L X hL

/-- Both orientations give precisely the explicit full-matrix dominant event. -/
theorem dominant_iff_labels (hnz : ∃ i, a i ≠ 0) (X : Matrix (Fin n) (Fin n) F) :
    dominant {t | Multipliers.IsLawMultiplier w a t} k X ↔
      ∃ L : Label (lawScalars w a hnz) n k, labelEvent L X := by
  rw [dominant, rowDominant_iff_labels hnz X, rowDominant_iff_labels hnz Xᵀ]
  constructor
  · rintro (⟨L, hL⟩ | ⟨L, hL⟩)
    · exact ⟨(false, L), hL⟩
    · exact ⟨(true, L), hL⟩
  · rintro ⟨⟨b, L⟩, hL⟩
    cases b
    · exact Or.inl ⟨L, hL⟩
    · exact Or.inr ⟨L, hL⟩

end JSS.Shannon.Counting
