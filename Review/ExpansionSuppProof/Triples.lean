module

public import Review.ExpansionProof.Overlap
public import Review.ExpansionProof.ReducedMajority

@[expose] public section

/-! # Three rows above half success

A five-term row cannot be joined by two contained triples, and three triples need a
common pair of inputs.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.Overlap

open Finset
open scoped Classical

variable {k : ℕ} {f g h : Form k}

theorem fail_split (A : Finset (Fin k → Bool)) :
    (A ∩ valid h).card + (A \ valid h).card = A.card := by
  rw [← card_sdiff_add_card_inter A (valid h), add_comm]

/-- A contained triple which fails on a successful five-term row is the majority set. -/
theorem failing_support {b x : Fin k → Bool} {e : Bool}
    (hf : Oriented f b true) (hg : Oriented g b e) (hu : (support f).card = 5)
    (ht : (support g).card = 3) (hs : support g ⊆ support f) (hx : x ∈ valid f)
    (hx' : x ∉ valid g) : support g =
      if (hits b x (support f)).card = 3 then hits b x (support f)
        else support f \ hits b x (support f) := by
  let A := hits b x (support f)
  have hA : A ⊆ support f := filter_subset ..
  have hgood := (valid_iff hf x).mp hx
  have hbad := mt (valid_iff hg x).mpr hx'
  have hi : hits b x (support g) = A ∩ support g := by
    ext j
    simp only [hits, A, mem_filter, mem_inter]
    exact ⟨fun ⟨h, h'⟩ => ⟨⟨hs h, h'⟩, h⟩, fun ⟨⟨_, h'⟩, h⟩ => ⟨h, h'⟩⟩
  rw [hu] at hgood
  rw [ht, hi] at hbad
  change good 5 A.card at hgood
  unfold good at hgood hbad
  have hinter : (A ∩ support g).card ≤ A.card := card_le_card inter_subset_left
  have hle : (A ∩ support g).card ≤ 3 := ht ▸ card_le_card inter_subset_right
  change support g = if A.card = 3 then A else support f \ A
  have hd := card_sdiff_add_card_inter (support f) A
  rw [inter_eq_right.mpr hA, hu] at hd
  have hz (h0 : (A ∩ support g).card = 0) : support g ⊆ support f \ A := by
    rw [card_eq_zero] at h0
    intro j hj
    refine mem_sdiff.mpr ⟨hs hj, fun ha => ?_⟩
    have : j ∈ A ∩ support g := mem_inter.mpr ⟨ha, hj⟩
    rw [h0] at this
    exact absurd this (notMem_empty _)
  split
  · by_cases h0 : (A ∩ support g).card = 0
    · have := card_le_card (hz h0)
      omega
    have he : (A ∩ support g).card = 3 := by omega
    exact (eq_of_subset_of_card_le inter_subset_right (by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_left (by omega))
  · exact eq_of_subset_of_card_le (hz (by omega)) (by omega)

variable (hf : ∀ j, ternary (coeff f j)) (hg : ∀ j, ternary (coeff g j))
  (hh : ∀ j, ternary (coeff h j))

include hf hg hh in
/-- A five-term row with two distinct triples reaches only half of the cube. -/
theorem five_two (hu : (support f).card = 5) (hv : (support g).card = 3)
    (hw : (support h).card = 3) (hfg : Aligned f g) (hfh : Aligned f h)
    (hne : support g ≠ support h) : 2 * (valid f ∩ valid g ∩ valid h).card ≤ 2^k := by
  by_contra! hc
  have hp : 0 < (2:ℕ)^k := by positivity
  have h1 : (valid f ∩ valid g ∩ valid h).card ≤ (valid f ∩ valid g).card :=
    card_le_card inter_subset_left
  have h2 : (valid f ∩ valid g ∩ valid h).card ≤ (valid f ∩ valid h).card :=
    card_le_card (inter_subset_inter inter_subset_left Subset.rfl)
  have sub {u : Form k} (hu' : ∀ j, ternary (coeff u j)) (h3 : (support u).card = 3)
      (ha : Aligned f u) (hl : 2^k < 2 * (valid f ∩ valid u).card) :
      support u ⊆ support f ∧ 16 * (valid f ∩ valid u).card = 9 * 2^k := by
    rcases five_three hf hu' ha hu h3 hl.le with ⟨_, he⟩ | ⟨hi, he⟩
    · omega
    · exact ⟨by rw [← eq_of_subset_of_card_le inter_subset_right (h3.trans hi.symm).le]
                exact inter_subset_left, he⟩
  obtain ⟨sg, eg⟩ := sub hg hv hfg (by omega)
  obtain ⟨sh, eh⟩ := sub hh hw hfh (by omega)
  have ef := five hf hu
  obtain ⟨b, _, hb, _⟩ := orient_pair hf hf (aligned_self f)
  obtain ⟨e, he⟩ := oriented_subset hb hfg sg
  obtain ⟨d, hd⟩ := oriented_subset hb hfh sh
  have hdis : Disjoint (valid f \ valid g) (valid f \ valid h) := by
    rw [disjoint_left]
    intro x hx hx'
    exact hne ((failing_support hb he hu hv sg (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).trans
      (failing_support hb hd hu hw sh (mem_sdiff.mp hx').1 (mem_sdiff.mp hx').2).symm)
  have hsub : (valid f \ valid g) ∪ (valid f \ valid h) ⊆
      valid f \ (valid f ∩ valid g ∩ valid h) := by
    intro x hx
    simp only [mem_union, mem_sdiff, mem_inter] at hx ⊢
    tauto
  have h3 := card_le_card hsub
  rw [card_union_of_disjoint hdis] at h3
  have h4 := fail_split (h := g) (valid f)
  have h5 := fail_split (h := h) (valid f)
  have h6 := card_sdiff_add_card_inter (valid f) (valid f ∩ valid g ∩ valid h)
  rw [inter_eq_right.mpr (inter_subset_left.trans inter_subset_left)] at h6
  omega

theorem compl_count (A : Finset (Fin k → Bool)) : A.card + Aᶜ.card = 2^k := by
  rw [card_add_card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Two failures, by inclusion and exclusion. -/
theorem compl_inter_count (A B : Finset (Fin k → Bool)) :
    (Aᶜ ∩ Bᶜ).card + (A.card + B.card) = 2^k + (A ∩ B).card := by
  have h := compl_count (A ∪ B)
  rw [compl_union] at h
  have h' := card_union_add_card_inter A B
  omega

theorem loose_pair (hf : ∀ j, ternary (coeff f j)) (hg : ∀ j, ternary (coeff g j))
    (hu : (support f).card = 3) (hv : (support g).card = 3) (hfg : Aligned f g)
    (hi : (support f ∩ support g).card ≤ 1) :
    16 * ((valid f)ᶜ ∩ (valid g)ᶜ).card = 2^k := by
  have h1 := triples_le_one hf hg hfg hu hv hi
  have h2 := triple hf hu
  have h3 := triple hg hv
  have h4 := compl_inter_count (valid f) (valid g)
  omega

theorem fail_triple (hf : ∀ j, ternary (coeff f j)) (hu : (support f).card = 3) :
    4 * (valid f)ᶜ.card = 2^k := by
  have h1 := triple hf hu
  have h2 := compl_count (valid f)
  omega

theorem three_union (A B C : Finset (Fin k → Bool)) :
    A.card + B.card + C.card ≤
      (A ∪ B ∪ C).card + ((A ∩ B).card + (A ∩ C).card + (B ∩ C).card) := by
  have h1 := card_union_add_card_inter (A ∪ B) C
  have h2 := card_union_add_card_inter A B
  have h3 : ((A ∪ B) ∩ C).card ≤ (A ∩ C).card + (B ∩ C).card := by
    rw [union_inter_distrib_right]
    exact card_union_le ..
  omega

include hf hg hh in
/-- Three triples pairwise sharing at most one input reach less than half of the cube. -/
theorem three_loose (hu : (support f).card = 3) (hv : (support g).card = 3)
    (hw : (support h).card = 3) (hfg : Aligned f g) (hfh : Aligned f h) (hgh : Aligned g h)
    (h1 : (support f ∩ support g).card ≤ 1) (h2 : (support f ∩ support h).card ≤ 1)
    (h3 : (support g ∩ support h).card ≤ 1) :
    2 * (valid f ∩ valid g ∩ valid h).card < 2^k := by
  have hp : 0 < (2:ℕ)^k := by positivity
  have k1 := loose_pair hf hg hu hv hfg h1
  have k2 := loose_pair hf hh hu hw hfh h2
  have k3 := loose_pair hg hh hv hw hgh h3
  have l1 := fail_triple hf hu
  have l2 := fail_triple hg hv
  have l3 := fail_triple hh hw
  have hb := compl_count (valid f ∩ valid g ∩ valid h)
  rw [compl_inter, compl_inter] at hb
  have hs := three_union (valid f)ᶜ (valid g)ᶜ (valid h)ᶜ
  generalize ((valid f)ᶜ ∪ (valid g)ᶜ ∪ (valid h)ᶜ).card = a at *
  generalize ((valid f)ᶜ ∩ (valid g)ᶜ).card = b1 at *
  generalize ((valid f)ᶜ ∩ (valid h)ᶜ).card = b2 at *
  generalize ((valid g)ᶜ ∩ (valid h)ᶜ).card = b3 at *
  generalize (valid f)ᶜ.card = c1 at *
  generalize (valid g)ᶜ.card = c2 at *
  generalize (valid h)ᶜ.card = c3 at *
  generalize (valid f ∩ valid g ∩ valid h).card = z at *
  omega

/-- When the two common inputs cancel, a triple containing them succeeds. -/
theorem valid_cancel {b x : Fin k → Bool} {e : Bool} (ho : Oriented f b e)
    (hu : (support f).card = 3) {i j : Fin k} (hi : i ∈ support f) (hj : j ∈ support f)
    (hx : ¬(x i = b i ↔ x j = b j)) : x ∈ valid f := by
  rw [valid_iff ho, hu]
  have key {i j : Fin k} (hi : i ∈ support f) (hj : j ∈ support f) (hx : x i = b i)
      (hy : ¬ x j = b j) : good 3 (hits b x (support f)).card := by
    have hl : 0 < (hits b x (support f)).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hx⟩⟩
    have hr : (hits b x (support f)).card < 3 := by
      rw [← hu]
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset .., fun he => hy ?_⟩)
      rw [← he] at hj
      exact (mem_filter.mp hj).2
    unfold good
    omega
  by_cases hx' : x i = b i
  · exact key hi hj hx' (by tauto)
  · exact key hj hi (by tauto) hx'

include hf hg hh in
/-- A third triple which misses one of two shared inputs leaves at most half of the cube. -/
theorem three_missing (hu : (support f).card = 3) (hv : (support g).card = 3)
    (hw : (support h).card = 3) (hfg : Aligned f g) {i j : Fin k} (hij : i ≠ j)
    (hi : i ∈ support f ∩ support g) (hj : j ∈ support f ∩ support g)
    (htwo : (support f ∩ support g).card = 2) (hmiss : j ∉ support h) :
    2 * (valid f ∩ valid g ∩ valid h).card ≤ 2^k := by
  obtain ⟨b, e, hb, he⟩ := orient_pair hf hg hfg
  have hfg' := triples_two hf hg hfg hu hv htwo
  have ht := triple hh hw
  have hz : coeff h j = 0 := by simpa using hmiss
  let C := univ.filter fun x : Fin k → Bool => ¬(x i = b i ↔ x j = b j)
  have hfl (x : Fin k → Bool) : flipAt j x ∈ valid h ↔ x ∈ valid h := by
    simp only [mem_valid, form_flip, hz, mul_zero, sub_zero]
  have hC (x : Fin k → Bool) : flipAt j x ∈ C ↔ x ∉ C := by
    have hi' : flipAt j x i = x i := by
      simp [flipAt, FiniteMath.Review.ExpansionGeometry.switchAt, hij]
    have hj' : flipAt j x j = !x j := by
      simp [flipAt, FiniteMath.Review.ExpansionGeometry.switchAt]
    simp only [C, mem_filter, mem_univ, true_and, hi', hj']
    cases x i <;> cases x j <;> cases b i <;> cases b j <;> decide
  have hhalf : ((valid h)ᶜ ∩ C).card = ((valid h)ᶜ \ C).card := by
    apply card_bij' (fun x _ => flipAt j x) (fun x _ => flipAt j x)
    · intro x hx
      simp only [mem_inter, mem_compl, mem_sdiff, hfl, hC] at hx ⊢
      tauto
    · intro x hx
      simp only [mem_inter, mem_compl, mem_sdiff, hfl, hC] at hx ⊢
      tauto
    · intro x _
      exact flip_flip j x
    · intro x _
      exact flip_flip j x
  have hsum := card_sdiff_add_card_inter (valid h)ᶜ C
  have hcomp : (valid h).card + (valid h)ᶜ.card = 2^k := by
    rw [card_add_card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsub : (valid h)ᶜ ∩ C ⊆ (valid f ∩ valid g) \ valid h := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    have hx3 := (mem_filter.mp hx2).2
    exact mem_sdiff.mpr ⟨mem_inter.mpr
      ⟨valid_cancel hb hu (mem_inter.mp hi).1 (mem_inter.mp hj).1 hx3,
        valid_cancel he hv (mem_inter.mp hi).2 (mem_inter.mp hj).2 hx3⟩, mem_compl.mp hx1⟩
  have h1 := card_le_card hsub
  have h2 := fail_split (h := h) (valid f ∩ valid g)
  omega

end FiniteMath.Boundary.Core.Overlap
end
