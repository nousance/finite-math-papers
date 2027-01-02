module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Pairing the positions that are filled last with positions taking the opposite value -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset
open scoped Classical

/-- The number of ones. -/
def ones {F : Type} [Fintype F] (x : F → Bool) : ℕ := ∑ f, if x f = true then 1 else 0

theorem pair_count {F J : Type} [Fintype F] [Fintype J] (y : ℕ) (R : Finset F) (par : ↥R ↪ J)
    (Good : (F → Bool) → Prop) (hG : ∀ x : F → Bool, ∃ x' : F → Bool, (∀ f ∉ R, x' f = x f) ∧ Good x') :
    (Fintype.card F + Fintype.card J - 2*R.card).choose y ≤
      (univ.filter fun p : (F → Bool) × (J → Bool) => Good p.1 ∧ ones p.1 + ones p.2 = R.card + y).card := by
  choose rep hrep hgood using hG
  set P : Finset J := univ.map par with hP
  have cP : P.card = R.card := by rw [hP, card_map, card_univ, Fintype.card_coe]
  set U : Finset (F ⊕ J) := Rᶜ.disjSum Pᶜ with hU
  have cU : U.card = Fintype.card F + Fintype.card J - 2*R.card := by
    rw [hU, card_disjSum, card_compl, card_compl, cP]
    have h1 := card_le_univ R
    have h2 := card_le_univ P
    omega
  rw [← cU, ← card_powersetCard]
  let x : Finset (F ⊕ J) → F → Bool := fun S f => decide (Sum.inl f ∈ S)
  let w : Finset (F ⊕ J) → J → Bool := fun S j =>
    if h : ∃ r : ↥R, par r = j then !(rep (x S) h.choose.1) else decide (Sum.inr j ∈ S)
  have wpar : ∀ S (r : ↥R), w S (par r) = !(rep (x S) r.1) := by
    intro S r
    have h : ∃ r' : ↥R, par r' = par r := ⟨r, rfl⟩
    simp only [w, h, dite_eq_left]
    rw [par.injective h.choose_spec]
  have wout : ∀ S j, j ∉ P → w S j = decide (Sum.inr j ∈ S) := by
    intro S j hj
    have h : ¬ ∃ r : ↥R, par r = j := by
      rintro ⟨r, rfl⟩; exact hj (mem_map_of_mem _ (mem_univ _))
    simp only [w, h, dite_eq_right, not_false_eq_true]
  refine card_le_card_of_injOn (fun S => (rep (x S), w S)) ?_ ?_
  · intro S hS
    obtain ⟨hSU, hSc⟩ := mem_powersetCard.1 hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨hgood _, ?_⟩
    unfold ones
    rw [← sum_add_sum_compl R, ← sum_add_sum_compl P (fun j => if w S j = true then 1 else 0)]
    have e1 : ∑ f ∈ Rᶜ, (if rep (x S) f = true then 1 else 0) = ∑ f ∈ Rᶜ, if Sum.inl f ∈ S then 1 else 0 := by
      refine sum_congr rfl fun f hf => ?_
      rw [hrep _ f (mem_compl.1 hf)]; simp [x]
    have e2 : ∑ j ∈ Pᶜ, (if w S j = true then 1 else 0) = ∑ j ∈ Pᶜ, if Sum.inr j ∈ S then 1 else 0 := by
      refine sum_congr rfl fun j hj => ?_
      rw [wout _ j (mem_compl.1 hj)]; simp
    have e3 : ∑ j ∈ P, (if w S j = true then 1 else 0) = ∑ f ∈ R, if rep (x S) f = true then 0 else 1 := by
      rw [hP, sum_map, ← sum_coe_sort R]
      refine sum_congr rfl fun r _ => ?_
      rw [wpar]; cases rep (x S) r.1 <;> simp
    have e4 : ∑ f ∈ R, (if rep (x S) f = true then 1 else 0) + ∑ f ∈ R, (if rep (x S) f = true then 0 else 1) = R.card := by
      rw [← sum_add_distrib, card_eq_sum_ones]
      refine sum_congr rfl fun r _ => ?_
      split <;> rfl
    have e5 : (∑ f ∈ Rᶜ, if Sum.inl f ∈ S then 1 else 0) + (∑ j ∈ Pᶜ, if Sum.inr j ∈ S then 1 else 0) = y := by
      have : ∑ v ∈ U, (if v ∈ S then 1 else 0) = S.card := by
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 hSU]
      rw [← hSc, ← this, hU, sum_disjSum]
    rw [e1, e2, e3]
    omega
  · intro S hS S' hS' h
    obtain ⟨hSU, -⟩ := mem_powersetCard.1 hS
    obtain ⟨hSU', -⟩ := mem_powersetCard.1 hS'
    simp only [Prod.mk.injEq] at h
    ext v
    by_cases hv : v ∈ U
    · rcases v with f | j
      · have hf : f ∉ R := by simpa [hU] using hv
        have := congrFun h.1 f
        rw [hrep _ f hf, hrep _ f hf] at this
        simpa [x] using this
      · have hj : j ∉ P := by simpa [hU] using hv
        have := congrFun h.2 j
        rw [wout _ j hj, wout _ j hj] at this
        simpa using this
    · exact ⟨fun h => absurd (hSU h) hv, fun h => absurd (hSU' h) hv⟩

end FiniteMath.SymmLaws
