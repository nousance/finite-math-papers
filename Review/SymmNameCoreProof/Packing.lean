module

public import Review.SymmCountStructureProof.Intersection
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # Disjoint bases, from Edmonds' intersection theorem -/

namespace FiniteMath.SymmName
open Finset FiniteMath.SymmCount

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- If deleting any set `J` lowers the rank by at most `|J| / l`, there are `l` disjoint bases. -/
theorem disjoint_bases (r : Finset σ → ℕ) (hr : RankFn r) (l : ℕ)
    (h : ∀ J : Finset σ, l * r univ ≤ l * r Jᶜ + J.card) :
    ∃ B : Fin l → Finset σ, (∀ a b, a ≠ b → Disjoint (B a) (B b)) ∧
      ∀ a, r (B a) = r univ ∧ (B a).card = r univ := by
  classical
  let sl : Fin l → Finset (σ × Fin l) → Finset σ := fun a X => univ.filter fun s => (s, a) ∈ X
  let r₁ : Finset (σ × Fin l) → ℕ := fun X => ∑ a, r (sl a X)
  let r₂ : Finset (σ × Fin l) → ℕ := fun X => (X.image Prod.fst).card
  have cardX : ∀ X : Finset (σ × Fin l), X.card = ∑ a, (sl a X).card := by
    intro X
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (by simp)]
    refine sum_congr rfl fun a _ => ?_
    refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · rintro ⟨s, b⟩ hp; simp only [mem_filter] at hp; obtain ⟨h1, rfl⟩ := hp; simpa [sl] using h1
    · rintro ⟨s, b⟩ hp ⟨s', b'⟩ hp' e
      simp only [mem_filter] at hp hp' e; rw [hp.2, hp'.2, e]
    · intro s hs; exact ⟨(s, a), by simpa [sl] using hs, rfl⟩
  have h₁ : RankFn r₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [r₁, sl, hr.empty]
    · intro X Y hXY
      refine sum_le_sum fun a _ => hr.mono _ _ fun s hs => ?_
      simp only [sl, mem_filter, mem_univ, true_and] at hs ⊢; exact hXY hs
    · intro X Y
      simp only [r₁, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      have e1 : sl a (X ∪ Y) = sl a X ∪ sl a Y := by ext; simp [sl]
      have e2 : sl a (X ∩ Y) = sl a X ∩ sl a Y := by ext; simp [sl]
      rw [e1, e2]; exact hr.submod _ _
    · intro p
      have := cardX {p}
      rw [card_singleton] at this
      rw [this]; exact sum_le_sum fun a _ => hr.le_card _
  have h₂ : RankFn r₂ := by
    refine ⟨by simp [r₂], fun X Y hXY => card_le_card (image_subset_image hXY), fun X Y => ?_,
      fun p => by simp [r₂]⟩
    simp only [r₂, image_union]
    rw [← card_union_add_card_inter (X.image Prod.fst)]
    exact Nat.add_le_add_left (card_le_card (image_inter_subset _ _ _)) _
  obtain ⟨I, -, hI, i₁, i₂⟩ := common_of_le _ univ rfl r₁ r₂ h₁ h₂ (l * r univ) (by
    intro A _
    set J := (univ \ A).image Prod.fst with hJ
    have h1 : l * r Jᶜ ≤ r₁ A := by
      have : ∑ a : Fin l, r Jᶜ ≤ r₁ A := by
        refine sum_le_sum fun a _ => hr.mono _ _ fun s hs => ?_
        simp only [sl, mem_filter, mem_univ, true_and]
        by_contra hn
        exact (mem_compl.1 hs) (mem_image.2 ⟨(s, a), by simp [hn], rfl⟩)
      simpa using this
    exact (h J).trans (Nat.add_le_add_right h1 _))
  refine ⟨fun a => sl a I, ?_, ?_⟩
  · intro a b hab
    rw [disjoint_left]
    intro s hs hs'
    simp only [sl, mem_filter, mem_univ, true_and] at hs hs'
    have := card_image_iff.1 i₂ hs hs' rfl
    exact hab (Prod.ext_iff.1 this).2
  · have b1 : ∀ a, r (sl a I) ≤ r univ := fun a => hr.mono _ _ (subset_univ _)
    have b2 : ∀ a, r (sl a I) ≤ (sl a I).card := fun a => hr.le_card _
    have s1 : ∑ a, r (sl a I) = ∑ _a : Fin l, r univ := by
      rw [show ∑ a, r (sl a I) = r₁ I from rfl, i₁, hI]; simp
    have s2 : ∑ a, r (sl a I) = ∑ a, (sl a I).card := by
      rw [show ∑ a, r (sl a I) = r₁ I from rfl, i₁, cardX]
    have c1 := (sum_eq_sum_iff_of_le fun a _ => b1 a).1 s1
    have c2 := (sum_eq_sum_iff_of_le fun a _ => b2 a).1 s2
    intro a
    exact ⟨c1 a (mem_univ a), by rw [← c2 a (mem_univ a)]; exact c1 a (mem_univ a)⟩

end FiniteMath.SymmName
