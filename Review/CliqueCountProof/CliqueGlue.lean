module

public import Review.CliqueCountProof.CliqueParts

@[expose] public section
/-!
# Gluing cliques at a common core

An attachment of value c uses k extra vertices on a complete core of
size m. Only the cliques meeting an extra vertex contribute to c.
The core may be enlarged without changing c. Attachments on the same
core can be added, using disjoint sets of extra vertices.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

variable {A B X Y : Type}

def combine (P : Part A X) (Q : Part A Y) : Part A (X ⊕ Y) where
  edges := {
    Adj := fun x y => match x, y with
      | .inl u, .inl v => P.edges.Adj u v
      | .inr u, .inr v => Q.edges.Adj u v
      | _, _ => False
    symm := by
      constructor
      rintro (a|x) (b|y) h
      · exact P.edges.symm.symm _ _ h
      · exact h.elim
      · exact h.elim
      · exact Q.edges.symm.symm _ _ h
    loopless := by
      constructor
      rintro (a|x)
      · exact P.edges.loopless.irrefl _
      · exact Q.edges.loopless.irrefl _
  }
  link := fun a => Sum.elim (P.link a) (Q.link a)

def enlarge (P : Part A X) (f : A ↪ B) : Part B X where
  edges := P.edges
  link b x := ∃ a, f a = b ∧ P.link a x

variable [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

theorem combine_count (P : Part A X) (Q : Part A Y) :
    #(cliques (partGraph (combine P Q))) + 2^Fintype.card A =
      #(cliques (partGraph P)) + #(cliques (partGraph Q)) := by
  let G := partGraph (combine P Q)
  let f : A ⊕ X ↪ A ⊕ X ⊕ Y :=
    (Function.Embedding.refl A).sumMap Function.Embedding.inl
  let g : A ⊕ Y ↪ A ⊕ X ⊕ Y :=
    (Function.Embedding.refl A).sumMap Function.Embedding.inr
  have left : #(contained G (univ.map f)) = #(cliques (partGraph P)) :=
    induced_count f (by rintro (a|x) (b|y) <;> rfl)
  have right : #(contained G (univ.map g)) = #(cliques (partGraph Q)) :=
    induced_count g (by rintro (a|x) (b|y) <;> rfl)
  have fa (a : A) : Sum.inl a ∈ univ.map f := mem_map.mpr ⟨.inl a, mem_univ _, rfl⟩
  have ga (a : A) : Sum.inl a ∈ univ.map g := mem_map.mpr ⟨.inl a, mem_univ _, rfl⟩
  have fx (x : X) : Sum.inr (.inl x) ∈ univ.map f := mem_map.mpr ⟨.inr x, mem_univ _,rfl⟩
  have gy (y : Y) : Sum.inr (.inr y) ∈ univ.map g := mem_map.mpr ⟨.inr y, mem_univ _,rfl⟩
  have overlap : univ.map f ∩ univ.map g = core A (X ⊕ Y) := by
    ext z
    rw [mem_inter]
    rcases z with a|x|y
    · simp [fa,ga]
    · simp only [inr_core,iff_false]
      intro h
      obtain ⟨a|b,_,he⟩ := mem_map.mp h.2 <;> cases he
    · simp only [inr_core,iff_false]
      intro h
      obtain ⟨a|b,_,he⟩ := mem_map.mp h.1 <;> cases he
  have h := split_count G (univ.map f) (univ.map g)
    (by rintro (a|x|y); exact .inl (fa a); exact .inl (fx x); exact .inr (gy y))
    (by
      rintro (a|x|y) h
      · exact (h (ga a)).elim
      · rintro (b|x'|y') h'
        · exact (h' (fa b)).elim
        · exact (h' (fx x')).elim
        · exact id
      · exact (h (gy y)).elim)
  rw [overlap,complete_count (core_complete (combine P Q)),card_core,left,right] at h
  exact h

theorem enlarge_count (P : Part A X) (f : A ↪ B) :
    #(cliques (partGraph (enlarge P f))) + 2^Fintype.card A =
      #(cliques (partGraph P)) + 2^Fintype.card B := by
  let G := partGraph (enlarge P f)
  let g := f.sumMap (Function.Embedding.refl X)
  have main : #(contained G (univ.map g)) = #(cliques (partGraph P)) := by
    apply induced_count g
    rintro (a|x) (b|y)
    · change f a ≠ f b ↔ a ≠ b
      exact not_congr f.injective.eq_iff
    · change (∃ i, f i = f a ∧ P.link i y) ↔ P.link a y
      simp [f.injective.eq_iff]
    · change (∃ i, f i = f b ∧ P.link i x) ↔ P.link b x
      simp [f.injective.eq_iff]
    · rfl
  have gx (x : X) : Sum.inr x ∈ univ.map g := mem_map.mpr ⟨.inr x,mem_univ _,rfl⟩
  have overlap : univ.map g ∩ core B X = (univ.map f).map Function.Embedding.inl := by
    ext z
    rw [mem_inter]
    rcases z with b|x
    · rw [and_iff_left (inl_core _)]
      refine Iff.trans ?_ (mem_map' (Function.Embedding.inl : B ↪ B ⊕ X) (a := b)).symm
      constructor
      · intro h
        obtain ⟨a|y,_,he⟩ := mem_map.mp h
        · exact mem_map.mpr ⟨a,mem_univ _,Sum.inl.inj he⟩
        · cases he
      · intro h
        obtain ⟨a,_,rfl⟩ := mem_map.mp h
        exact mem_map.mpr ⟨.inl a,mem_univ _,rfl⟩
    · simp only [inr_core,and_false,false_iff]
      intro h
      obtain ⟨_,_,he⟩ := mem_map.mp h
      cases he
  have h := split_count G (univ.map g) (core B X)
    (by rintro (b|x); exact .inr (inl_core b); exact .inl (gx x))
    (by
      rintro (b|x) hb (b'|x') h
      · exact (hb (inl_core b)).elim
      · exact (hb (inl_core b)).elim
      · rintro ⟨a,rfl,_⟩
        exact h (mem_map.mpr ⟨.inl a,mem_univ _,rfl⟩)
      · exact (h (gx x')).elim)
  have small := (core_complete (enlarge P f)).subset
    (coe_subset.mpr (inter_subset_right (s₁ := univ.map g)))
  rw [complete_count small,overlap,card_map,card_map,card_univ,main,
    complete_count (core_complete (enlarge P f)),card_core] at h
  exact h

end CliqueCounts
