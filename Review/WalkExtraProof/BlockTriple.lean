module

public import Review.WalkExtraProof.BlockCount

@[expose] public section

/-! # One signed triple against two signed pairs -/

noncomputable section
namespace FiniteMath.WalkExtra

open Finset Module
open scoped Classical

variable {m : ℕ}

theorem fiber_eq {f : Fin m → Fin m} {b : Fin m} (S : Finset (Fin m))
    (h : ∀ a, f a = b ↔ a ∈ S) : fiber f b = S.card := by
  unfold fiber
  congr 1
  ext a
  simp [h]

theorem triple_space (p : ℝ) {i j l : Fin m} (s t : Bool) (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) {T : Submodule ℝ (Fin m → ℝ)}
    (hT : ∀ x, x ∈ T ↔ x i = unit s * x j ∧ x i = unit t * x l) :
    Maximal 2 T ∧ massOf p T = (1-2*p)^3 + 2*p^3 := by
  let f : Fin m → Fin m := fun a => if a = j ∨ a = l then i else a
  let e : Fin m → Bool := fun a => if a = j then s else if a = l then t else true
  have fi : f i = i := by simp [f]
  have fj : f j = i := by simp [f]
  have fl : f l = i := by simp [f]
  have fo : ∀ a, a ≠ j → a ≠ l → f a = a := fun a h h' => by simp [f, h, h']
  have ei : unit (e i) = 1 := by simp [e, hij, hil, unit]
  have ej : e j = s := by simp [e]
  have el : e l = t := by simp [e, hjl.symm]
  have hg : T = glue f e := by
    ext x
    rw [hT, mem_glue]
    constructor
    · rintro ⟨h1, h2⟩
      have hall : ∀ a, unit (e a) * x a = x (f a) := by
        intro a
        by_cases ha : a = j
        · subst a; rw [ej, fj, h1]
        · by_cases hb : a = l
          · subst a; rw [el, fl, h2]
          · rw [fo a ha hb]; simp [e, ha, hb, unit]
      intro a b hab
      rw [hall, hall, hab]
    · intro h
      have h1 := h i j (fi.trans fj.symm)
      have h2 := h i l (fi.trans fl.symm)
      rw [ei, one_mul, ej] at h1
      rw [ei, one_mul, el] at h2
      exact ⟨h1, h2⟩
  have him : univ.image f = univ \ {j, l} := by
    ext b
    simp only [mem_image, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      by_cases ha : a = j ∨ a = l
      · simp only [f, ha, ite_true]; tauto
      · simp only [f, ha, ite_false]; exact not_false
    · intro hb
      exact ⟨b, fo b (fun h => hb (.inl h)) (fun h => hb (.inr h))⟩
  have hcard : (univ.image f).card + 2 = m := by
    have h1 : ({j, l} : Finset (Fin m)).card = 2 := card_pair hjl
    have h2 := card_sdiff_add_card_eq_card (subset_univ ({j, l} : Finset (Fin m)))
    rw [h1, card_univ, Fintype.card_fin] at h2
    rw [him, h2]
  refine ⟨hg ▸ maximal_image f e hcard, ?_⟩
  rw [hg, mass_image, prod_eq_single i]
  · rw [fiber_eq {i, j, l} fun a => ?_]
    · rw [card_insert_of_notMem (by simp [hij, hil]), card_pair hjl]
    · simp only [mem_insert, mem_singleton, f]
      split
      · tauto
      · tauto
  · intro b hb hbi
    rw [him, mem_sdiff, mem_insert, mem_singleton] at hb
    rw [fiber_eq {b} fun a => ?_]
    · rw [card_singleton]; ring
    · simp only [mem_singleton, f]
      split
      · next h => exact iff_of_false (Ne.symm hbi) (fun h' => hb.2 (h' ▸ h))
      · rfl
  · intro h
    exact absurd (mem_image.mpr ⟨i, mem_univ i, fi⟩) h

theorem pairs_space (p : ℝ) {i j l n : Fin m} (s t : Bool) (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (hin : i ≠ n) (hjn : j ≠ n) (hln : l ≠ n) {P : Submodule ℝ (Fin m → ℝ)}
    (hP : ∀ x, x ∈ P ↔ x i = unit s * x j ∧ x l = unit t * x n) :
    Maximal 2 P ∧ massOf p P = (1 - 4*p + 6*p^2)^2 := by
  let f : Fin m → Fin m := fun a => if a = j then i else if a = n then l else a
  let e : Fin m → Bool := fun a => if a = j then s else if a = n then t else true
  have fi : f i = i := by simp [f, hij, hin]
  have fj : f j = i := by simp [f]
  have fl : f l = l := by simp [f, hjl.symm, hln]
  have fn : f n = l := by simp [f, hjn.symm]
  have fo : ∀ a, a ≠ j → a ≠ n → f a = a := fun a h h' => by simp [f, h, h']
  have ei : unit (e i) = 1 := by simp [e, hij, hin, unit]
  have ej : e j = s := by simp [e]
  have el : unit (e l) = 1 := by simp [e, hjl.symm, hln, unit]
  have en : e n = t := by simp [e, hjn.symm]
  have hg : P = glue f e := by
    ext x
    rw [hP, mem_glue]
    constructor
    · rintro ⟨h1, h2⟩
      have hall : ∀ a, unit (e a) * x a = x (f a) := by
        intro a
        by_cases ha : a = j
        · subst a; rw [ej, fj, h1]
        · by_cases hb : a = n
          · subst a; rw [en, fn, h2]
          · rw [fo a ha hb]; simp [e, ha, hb, unit]
      intro a b hab
      rw [hall, hall, hab]
    · intro h
      have h1 := h i j (fi.trans fj.symm)
      have h2 := h l n (fl.trans fn.symm)
      rw [ei, one_mul, ej] at h1
      rw [el, one_mul, en] at h2
      exact ⟨h1, h2⟩
  have him : univ.image f = univ \ {j, n} := by
    ext b
    simp only [mem_image, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      by_cases ha : a = j
      · subst a; rw [fj]; tauto
      · by_cases hb : a = n
        · subst a; rw [fn]; rintro (h | h)
          · exact hjl h.symm
          · exact hln h
        · rw [fo a ha hb]; tauto
    · intro hb
      exact ⟨b, fo b (fun h => hb (.inl h)) (fun h => hb (.inr h))⟩
  have hcard : (univ.image f).card + 2 = m := by
    have h1 : ({j, n} : Finset (Fin m)).card = 2 := card_pair hjn
    have h2 := card_sdiff_add_card_eq_card (subset_univ ({j, n} : Finset (Fin m)))
    rw [h1, card_univ, Fintype.card_fin] at h2
    rw [him, h2]
  refine ⟨hg ▸ maximal_image f e hcard, ?_⟩
  have h1 : fiber f i = 2 := by
    rw [fiber_eq {i, j} fun a => ?_, card_pair hij]
    simp only [mem_insert, mem_singleton]
    by_cases ha : a = j
    · subst a; simp [fj]
    · by_cases hb : a = n
      · subst a; rw [fn]
        exact iff_of_false hil.symm (by rintro (h | h); exacts [hin h.symm, hjn h.symm])
      · rw [fo a ha hb]; tauto
  have h2 : fiber f l = 2 := by
    rw [fiber_eq {l, n} fun a => ?_, card_pair hln]
    simp only [mem_insert, mem_singleton]
    by_cases ha : a = j
    · subst a; rw [fj]
      exact iff_of_false hil (by rintro (h | h); exacts [hjl h, hjn h])
    · by_cases hb : a = n
      · subst a; simp [fn]
      · rw [fo a ha hb]; tauto
  rw [hg, mass_image, prod_eq_mul i l hil]
  · rw [h1, h2]; ring
  · intro b hb hne
    rw [him, mem_sdiff, mem_insert, mem_singleton] at hb
    rw [fiber_eq {b} fun a => ?_]
    · rw [card_singleton]; ring
    · simp only [mem_singleton]
      by_cases ha : a = j
      · subst a; rw [fj]
        exact iff_of_false (Ne.symm hne.1) (fun h => hb.2 (.inl h.symm))
      · by_cases hc : a = n
        · subst a; rw [fn]
          exact iff_of_false (Ne.symm hne.2) (fun h => hb.2 (.inr h.symm))
        · rw [fo a ha hc]
  · intro h
    exact absurd (mem_image.mpr ⟨i, mem_univ i, fi⟩) h
  · intro h
    exact absurd (mem_image.mpr ⟨l, mem_univ l, fl⟩) h

end FiniteMath.WalkExtra
