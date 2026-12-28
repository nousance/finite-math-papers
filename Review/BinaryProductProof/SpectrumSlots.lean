module

public import Review.BinaryProductProof.SpectrumCode

@[expose] public section

/-! # Occupied and vacant slots

A column without a mate leaves the opposite orientation vacant. At most
one vacancy is possible, so every coordinate occurs and at most one
column can lack a mate.
-/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy Labels
open scoped Classical

variable {J : Type} {h : ℕ}

private lemma other_bit {x y : Fin h × Bool} (same : x.1 = y.1) (diff : x ≠ y) :
    x.2 = !y.2 := by
  have ne : x.2 ≠ y.2 := fun e => diff (Prod.ext same e)
  exact (show ∀ r s : Bool, r ≠ s → r = !s by decide) _ _ ne

lemma mate (u : Slots J h) {j : J} (p : Paired u j) :
    ∃ k, (u k).1 = (u j).1 ∧ (u k).2 = !(u j).2 ∧ Paired u k := by
  obtain ⟨k,ne,same⟩ := p
  exact ⟨k, same, other_bit same (u.injective.ne ne), j, ne.symm, same.symm⟩

variable [Fintype J]

private def vacant (u : Slots J h) := (univ.image u)ᶜ

private lemma vacant_card (u : Slots J h) :
    (vacant u).card = 2*h - Fintype.card J := by
  rw [vacant, card_compl, card_image_of_injective _ u.injective, card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm h 2]

private lemma mem_vacant (u : Slots J h) (x : Fin h × Bool) :
    x ∈ vacant u ↔ ∀ j, u j ≠ x := by
  simp [vacant]

private lemma opposite_vacant (u : Slots J h) {j : J} (s : ¬ Paired u j) :
    ((u j).1, !(u j).2) ∈ vacant u := by
  apply (mem_vacant u _).mpr
  intro k eq
  have ne : k ≠ j := by
    rintro rfl
    have e := congrArg Prod.snd eq
    exact (show ∀ b : Bool, b ≠ !b by decide) _ e
  have same := congrArg Prod.fst eq
  exact s ⟨k, ne, same⟩

lemma slots_onto (u : Slots J h) (b : Fintype.card J = 2*h-1 ∨ Fintype.card J = 2*h) :
    Function.Surjective fun j => (u j).1 := by
  intro i
  by_contra! missing
  have cap : (vacant u).card ≤ 1 := by rw [vacant_card]; omega
  have both (r : Bool) : (i,r) ∈ vacant u :=
    (mem_vacant u _).mpr fun j e => missing j (congrArg Prod.fst e)
  have e := card_le_one_iff.mp cap (both false) (both true)
  exact Bool.false_ne_true (congrArg Prod.snd e)

lemma paired_exists (u : Slots J h) (hs : 5 ≤ h)
    (b : Fintype.card J = 2*h-1 ∨ Fintype.card J = 2*h) : ∃ j, Paired u j := by
  by_contra! none
  have inj : Function.Injective fun j => (u j).1 := by
    intro i j eq
    by_contra ne
    exact none j ⟨i, ne, eq⟩
  have bound := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at bound
  omega

lemma paired_all (u : Slots J h) (b : Fintype.card J = 2*h) : ∀ j, Paired u j := by
  intro j
  by_contra s
  have pos := card_pos.mpr ⟨_, opposite_vacant u s⟩
  rw [vacant_card, b, Nat.sub_self] at pos
  exact lt_irrefl _ pos

lemma single_exists (u : Slots J h) (hs : 5 ≤ h) (b : Fintype.card J = 2*h-1) :
    ∃ j, ¬ Paired u j := by
  have pos : 0 < (vacant u).card := by rw [vacant_card]; omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  have missing := (mem_vacant u x).mp hx
  obtain ⟨j,hj⟩ := slots_onto u (.inl b) x.1
  refine ⟨j, fun p => ?_⟩
  obtain ⟨k,hk,bit,_⟩ := mate u p
  have flip : x.2 = !(u j).2 := other_bit hj.symm (missing j).symm
  exact missing k (Prod.ext (hk.trans hj) (bit.trans flip.symm))

lemma single_unique (u : Slots J h) (b : Fintype.card J = 2*h-1 ∨ Fintype.card J = 2*h)
    {i j : J} (si : ¬ Paired u i) (sj : ¬ Paired u j) : i = j := by
  have cap : (vacant u).card ≤ 1 := by rw [vacant_card]; omega
  have e := card_le_one_iff.mp cap (opposite_vacant u si) (opposite_vacant u sj)
  by_contra ne
  have same := congrArg Prod.fst e
  exact sj ⟨i, ne, same⟩

end SignProjection.Spectrum
