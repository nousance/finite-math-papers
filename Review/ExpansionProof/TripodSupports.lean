module

public import Review.ExpansionProof.Reduced
public import Review.ExpansionProof.HexadPair

@[expose] public section

/-!
# Supports in the original all-triple chart

The recharting argument classifies the underlying real space without
needing the original arrangement of triples. This module recovers that
arrangement. Six inputs would leave just two pivots, whose joint success
for triples is strictly above half. On five inputs three pivots remain.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.Chart

open Module Finset Function
open scoped Classical

variable {m k : ℕ} {V : Space m}

/-- An all-triple chart at the threshold has five free inputs, hence
three pivots and eight total labels. -/
theorem triple_dimensions (P : Chart V k) (hr : Reduced V) (hs : signSpan V = V)
    (hc : 2 * (accepted V).card = 2 ^ k) (hk : 5 ≤ k)
    (ht : ∀ i ∈ P.pivots, (support (P.form i)).card = 3) : k = 5 ∧ m = 8 := by
  have hb := (hr.free_bounds P hs hc).2
  rcases (show k = 5 ∨ k = 6 by omega) with rfl|rfl
  · exact ⟨rfl,(hr.five_chart P hs hc).1⟩
  obtain ⟨Q,p,q,hp,hq,hpq,ha,hb,hab,he⟩ := hr.six_chart P hs hc
  have hm := Q.card_pivots
  rw [Q.no_more_pivots hr hs hc hp hq ha hb hab he,card_pair hpq] at hm
  obtain ⟨i,j,hij,hpiv⟩ := card_eq_two.mp
    (show P.pivots.card = 2 by rw [P.card_pivots,← hm])
  have hi : i ∈ P.pivots := by simp [hpiv]
  have hj : j ∈ P.pivots := by simp [hpiv]
  have htern (R : Chart V 6) := R.ternary_of_reduced hc.ge hs hr hk
  have hl := Overlap.triples_strict (htern P i) (htern P j) (P.aligned hi j htern)
    (ht i hi) (ht j hj) (fun h => hij (P.eq_of_support hr hs hc hk hi h))
  rw [← P.subsystem_pair,← hpiv,P.subsystem_pivots,P.card_inputs,hc] at hl
  exact (lt_irrefl _ hl).elim

variable (P : Chart V 5) (hr : Reduced V) (hs : signSpan V = V)
  (hc : 2 * (accepted V).card = 2 ^ 5)
  (ht : ∀ i ∈ P.pivots, (support (P.form i)).card = 3)

include hr hs hc ht in
theorem triple_intersections :
    ∃ p q r, P.pivots = {p,q,r} ∧
      (support (P.form p) ∩ support (P.form q)).card = 2 ∧
      (support (P.form p) ∩ support (P.form r)).card = 1 := by
  have hm := (hr.five_chart P hs hc).1
  have hpiv : P.pivots.card = 3 := by rw [P.card_pivots,hm]
  obtain ⟨p,hp,r,hr',hone⟩ := P.exists_single_intersection hr hs hc le_rfl ht
  have hpr : p ≠ r := by
    rintro rfl
    simp [ht p hp] at hone
  have hrp : r ∈ P.pivots.erase p := mem_erase.mpr ⟨hpr.symm,hr'⟩
  obtain ⟨q,hq⟩ := card_eq_one.mp (show ((P.pivots.erase p).erase r).card = 1 by
    rw [card_erase_of_mem hrp,card_erase_of_mem hp,hpiv])
  have hq' : q ∈ (P.pivots.erase p).erase r := by simp [hq]
  obtain ⟨hqr,hqp⟩ := mem_erase.mp hq'
  obtain ⟨hqp,hq''⟩ := mem_erase.mp hqp
  have hset : P.pivots = {p,q,r} := by
    rw [pair_comm q r,← hq,insert_erase hrp,insert_erase hp]
  let F := fun i => support (P.form i)
  have hlt (i) (hi : i ∈ P.pivots) (hne : q ≠ i) : (F i ∩ F q).card < 3 := by
    by_contra! h
    have he : F i = F q := (eq_of_subset_of_card_le inter_subset_left
      ((ht i hi).le.trans h)).symm.trans (eq_of_subset_of_card_le inter_subset_right
        ((ht q hq'').le.trans h))
    exact hne (P.eq_of_support hr hs hc le_rfl hi he).symm
  have hu : F p ∪ F r = univ := by
    apply eq_univ_of_card
    have h := card_union_add_card_inter (F p) (F r)
    change (F p ∩ F r).card = 1 at hone
    rw [hone,show (F p).card = 3 from ht _ hp,show (F r).card = 3 from ht _ hr'] at h
    rw [Fintype.card_fin]
    omega
  have hsub : F q ⊆ (F p ∩ F q) ∪ (F r ∩ F q) := by
    intro i hi
    rcases mem_union.mp (show i ∈ F p ∪ F r by simp [hu]) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨h,hi⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨h,hi⟩)
  have hsize := (card_le_card hsub).trans (card_union_le ..)
  have h1 := hlt p hp hqp
  have h2 := hlt r hr' hqr
  have h3 : (F q).card = 3 := ht q hq''
  by_cases h : (F p ∩ F q).card = 2
  · exact ⟨p,q,r,hset,h,hone⟩
  · refine ⟨r,q,p,?_,show (F r ∩ F q).card = 2 by omega,by rw [inter_comm,hone]⟩
    rw [hset]
    ext i
    simp only [mem_insert,mem_singleton]
    simp only [or_left_comm,or_comm]

private theorem perm_of_cover {a b c d e : Fin 5}
    (h : ({a,b,c,d,e} : Finset (Fin 5)) = univ) :
    ∃ f : Equiv.Perm (Fin 5), f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d ∧ f 4 = e := by
  let g : Fin 5 → Fin 5 := ![a,b,c,d,e]
  have hg : Surjective g := by
    intro x
    have hx : x ∈ ({a,b,c,d,e} : Finset (Fin 5)) := by simp [h]
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  exact ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hg,hg⟩,rfl,rfl,rfl,rfl,rfl⟩

include hr hs hc ht in
/-- The two shapes of the original triples, up to relabelling. -/
theorem triple_supports :
    ∃ (p q r : Fin m) (f : Equiv.Perm (Fin 5)), P.pivots = {p,q,r} ∧
      support (P.form p) = {f 0,f 1,f 2} ∧ support (P.form q) = {f 0,f 1,f 3} ∧
      (support (P.form r) = {f 0,f 2,f 4} ∨ support (P.form r) = {f 2,f 3,f 4}) := by
  obtain ⟨p,q,r,hpiv,hpq,hpr⟩ := P.triple_intersections hr hs hc ht
  let A := support (P.form p)
  let B := support (P.form q)
  let D := support (P.form r)
  have ha : A.card = 3 := ht p (by simp [hpiv])
  have hb : B.card = 3 := ht q (by simp [hpiv])
  have hd : D.card = 3 := ht r (by simp [hpiv])
  change (A ∩ B).card = 2 at hpq
  change (A ∩ D).card = 1 at hpr
  obtain ⟨a,b,-,hab⟩ := card_eq_two.mp hpq
  obtain ⟨c,hc'⟩ := card_eq_one.mp (show (A \ B).card = 1 by
    rw [card_sdiff,inter_comm,hpq,ha])
  obtain ⟨d,hd'⟩ := card_eq_one.mp (show (B \ A).card = 1 by rw [card_sdiff,hpq,hb])
  obtain ⟨e,he⟩ := card_eq_one.mp (show (A ∪ B)ᶜ.card = 1 by
    have h := card_union_add_card_inter A B
    rw [card_compl,Fintype.card_fin]
    omega)
  obtain ⟨u,hu⟩ := card_eq_one.mp hpr
  have hu' : u ∈ A := (mem_inter.mp (show u ∈ A ∩ D by simp [hu])).1
  have hA : A = {a,b,c} := by
    rw [← sdiff_union_inter A B,hc',hab]
    ext i
    simp only [mem_union,mem_insert,mem_singleton]
    simp only [or_left_comm,or_comm]
  have hB : B = {a,b,d} := by
    rw [← sdiff_union_inter B A,hd',inter_comm B A,hab]
    ext i
    simp only [mem_union,mem_insert,mem_singleton]
    simp only [or_left_comm,or_comm]
  have hcomp : Aᶜ = {d,e} := by
    have hh : Aᶜ = (B \ A) ∪ (A ∪ B)ᶜ := by
      ext i
      simp only [mem_compl,mem_union,mem_sdiff]
      by_cases hi : i ∈ B <;> simp [hi]
    rw [hh,hd',he,singleton_union]
  have hD : D = {u,d,e} := by
    have hh : D \ A = Aᶜ := by
      apply eq_of_subset_of_card_le
      · exact fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
      · rw [card_compl,Fintype.card_fin,ha,card_sdiff,hpr,hd]
    rw [← sdiff_union_inter D A,hh,hcomp,inter_comm D A,hu,union_singleton]
  have hall := union_compl (A ∪ B)
  rw [he,hA,hB] at hall
  have hswap : P.pivots = {q,p,r} := by rw [hpiv,insert_comm p q]
  rw [hA,mem_insert,mem_insert,mem_singleton] at hu'
  rcases hu' with rfl|rfl|rfl
  · obtain ⟨f,h₀,h₁,h₂,h₃,h₄⟩ := perm_of_cover (a := u) (b := b) (c := d) (d := c) (e := e) (by
      rw [← hall]; ext i; simp [or_left_comm,or_comm])
    refine ⟨q,p,r,f,hswap,?_,?_,Or.inl ?_⟩ <;> simp only [h₀,h₁,h₂,h₃,h₄]
    · exact hB
    · exact hA
    · exact hD
  · obtain ⟨f,h₀,h₁,h₂,h₃,h₄⟩ := perm_of_cover (a := u) (b := a) (c := d) (d := c) (e := e) (by
      rw [← hall]; ext i; simp [or_left_comm,or_comm])
    refine ⟨q,p,r,f,hswap,?_,?_,Or.inl ?_⟩ <;> simp only [h₀,h₁,h₂,h₃,h₄]
    · exact hB.trans (insert_comm _ _ _)
    · exact hA.trans (insert_comm _ _ _)
    · exact hD
  · obtain ⟨f,h₀,h₁,h₂,h₃,h₄⟩ := perm_of_cover (a := a) (b := b) (c := u) (d := d) (e := e) (by
      rw [← hall]; ext i; simp [or_left_comm,or_comm])
    refine ⟨p,q,r,f,hpiv,?_,?_,Or.inr ?_⟩ <;> simp only [h₀,h₁,h₂,h₃,h₄]
    · exact hA
    · exact hB
    · exact hD

end FiniteMath.Boundary.Core.Chart
end
