module

public import Review.CubeSectionProof.Packing

@[expose] public section
/-!
# Eliminating coordinates on which the large fibres are distinguishable

Take a minimal injective coordinate projection of the good assignments.
For each retained coordinate two good assignments differ in it alone
among the retained coordinates. Adding one of each pair makes all those
coordinates constant without altering functional differences.
-/
noncomputable section
namespace CubeSections.Packing
open Finset
open scoped Classical

variable {ι : Type*} [DecidableEq ι] {X U : Finset ι} {Z : Finset (Finset ι)}

private def separates (Z : Finset (Finset ι)) (U : Finset ι) : Prop :=
  Set.InjOn (fun x => x ∩ U) Z

private lemma choose_axes (hZ : Z ⊆ X.powerset) :
    ∃ U ⊆ X, separates Z U ∧ ∀ i ∈ U, ¬separates Z (U.erase i) := by
  let W := X.powerset.filter (separates Z)
  have hx : X ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr le_rfl,?_⟩
    intro a ha b hb h
    simpa only [inter_eq_left.mpr (mem_powerset.mp (hZ ha)),
      inter_eq_left.mpr (mem_powerset.mp (hZ hb))] using h
  obtain ⟨u,hu,hm⟩ := exists_min_image W card ⟨X,hx⟩
  obtain ⟨hs,hi⟩ := mem_filter.mp hu
  replace hs := mem_powerset.mp hs
  refine ⟨u,hs,hi,fun i hi h => ?_⟩
  have ht := hm (u.erase i) (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset i u).trans hs),h⟩)
  exact (card_erase_lt_of_mem hi).not_ge ht

structure Axes (X U : Finset ι) (Z : Finset (Finset ι)) where
  inside : U ⊆ X
  enough : #Z ≤ 2^#U
  lo : ι → Finset ι
  hi : ι → Finset ι
  good : ∀ i ∈ U, lo i ∈ Z ∧ hi i ∈ Z
  low : ∀ i ∈ U, i ∉ lo i
  high : ∀ i ∈ U, i ∈ hi i
  agree : ∀ i ∈ U, ∀ j ∈ U, j ≠ i → (j ∈ lo i ↔ j ∈ hi i)

theorem axes (hZ : Z ⊆ X.powerset) : ∃ U, Nonempty (Axes X U Z) := by
  obtain ⟨U,hu,hinj,hmin⟩ := choose_axes hZ
  have pair (i) (hi : i ∈ U) :
      ∃ x y, (x ∈ Z ∧ y ∈ Z) ∧ i ∉ x ∧ i ∈ y ∧ ∀ j ∈ U, j ≠ i → (j ∈ x ↔ j ∈ y) := by
    have hz := hmin i hi
    unfold separates Set.InjOn at hz
    push Not at hz
    obtain ⟨x,hx,y,hy,he,hn⟩ := hz
    have other (j) (hj : j ∈ U) (hne : j ≠ i) : j ∈ x ↔ j ∈ y := by
      have h : j ∈ x ∩ U.erase i ↔ j ∈ y ∩ U.erase i := by rw [he]
      simpa [hj,hne] using h
    have diff : ¬(i ∈ x ↔ i ∈ y) := by
      intro hi'
      apply hn
      apply hinj hx hy
      ext j
      simp only [mem_inter]
      by_cases hj : j ∈ U
      · by_cases hji : j = i
        · subst j; tauto
        · rw [other j hj hji]
      · tauto
    by_cases h : i ∈ x
    · exact ⟨y,x,⟨hy,hx⟩,by tauto,h,fun j hj hn => (other j hj hn).symm⟩
    · exact ⟨x,y,⟨hx,hy⟩,h,by tauto,other⟩
  choose! lo high hh using pair
  have hc : #Z ≤ #(U.powerset) := card_le_card_of_injOn (fun x => x ∩ U)
    (fun _ _ => mem_powerset.mpr inter_subset_right) hinj
  rw [card_powerset] at hc
  exact ⟨U,⟨hu,hc,lo,high,fun i hi => (hh i hi).1,fun i hi => (hh i hi).2.1,
    fun i hi => (hh i hi).2.2.1,fun i hi => (hh i hi).2.2.2⟩⟩

end CubeSections.Packing
