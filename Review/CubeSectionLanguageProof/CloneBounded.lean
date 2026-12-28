module

public import Review.CubeSectionLanguageProof.ExampleBridge
public import Review.CubeSectionLanguageProof.LangClauses

@[expose] public section

/-! # Proposition 11.8: two languages with the clone of the projections

An operation `f` that preserves `P₃` is additive. If it also preserves `x ∨ y`, then `f(1,…,1) = 1`, so
`f` is one at some unit vector `e_i`. It is one at no other: with `f(e_i) = f(e_j) = 1` it would map the
pairs of `1 + e_i` and `1 + e_j`, which satisfy `x ∨ y`, to `(0,0)`. So `f` is the projection to `i`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionExamples.Bridge

open Finset
open scoped Classical

/-- An operation that preserves `x + y + z = 0` is additive. -/
theorem additive {m : ℕ} {f : Operation m} (hf : Preserves f parity3) (a b : Fin m → ZMod 2) :
    f (a + b) = f a + f b := by
  have h := hf (fun i => (![a i, b i, a i + b i] : Fin 3 → ZMod 2)) (fun i => by
    show a i + b i + (a i + b i) = 0
    exact CharTwo.add_self_eq_zero _)
  have h' : f a + f b + f (a + b) = 0 := h
  revert h'
  generalize f a = u
  generalize f b = v
  generalize f (a + b) = w
  revert u v w
  decide

/-- An operation that preserves `x ∨ y` has no two arguments with `x ∨ y` everywhere and the value zero. -/
theorem or_values {m : ℕ} {f : Operation m} (hf : Preserves f or2) (a b : Fin m → ZMod 2)
    (h : ∀ i, a i = 1 ∨ b i = 1) : f a = 1 ∨ f b = 1 :=
  hf (fun i => (![a i, b i] : Fin 2 → ZMod 2)) h

theorem projection_of {m : ℕ} {f : Operation m} (h₂ : Preserves f or2) (h₃ : Preserves f parity3) :
    f ∈ projections m := by
  let F : (Fin m → ZMod 2) →+ ZMod 2 := AddMonoidHom.mk' f (additive h₃)
  have hone : f 1 = 1 := by simpa using or_values h₂ 1 1 fun _ => Or.inl rfl
  have hsum : ∀ x : Fin m → ZMod 2, f x = ∑ j, f (Pi.single j (x j)) := by
    intro x
    have h : F x = ∑ j, F (Pi.single j (x j)) := by
      rw [← map_sum, univ_sum_single]
    exact h
  have hzero : f 0 = 0 := map_zero F
  obtain ⟨i, hi⟩ : ∃ i, f (Pi.single i 1) = 1 := by
    by_contra hc
    push Not at hc
    have h0 : f 1 = 0 := by
      rw [hsum]
      refine sum_eq_zero fun j _ => ?_
      exact (CubeSectionLanguages.Lang.zmod2_cases _).resolve_right (hc j)
    rw [hone] at h0
    exact one_ne_zero h0
  have hother : ∀ j, j ≠ i → f (Pi.single j 1) = 0 := by
    intro j hj
    by_contra hc
    have hj1 : f (Pi.single j 1) = 1 := (CubeSectionLanguages.Lang.zmod2_cases _).resolve_left hc
    have h := or_values h₂ (1 + Pi.single i 1) (1 + Pi.single j 1) fun l => by
      by_cases hl : l = i
      · right
        subst hl
        rw [Pi.add_apply, Pi.single_eq_of_ne hj.symm]
        rfl
      · left
        rw [Pi.add_apply, Pi.single_eq_of_ne hl]
        rfl
    rw [additive h₃, additive h₃, hone, hi, hj1] at h
    revert h; decide
  refine ⟨i, funext fun x => ?_⟩
  rw [hsum, sum_eq_single i]
  · rcases CubeSectionLanguages.Lang.zmod2_cases (x i) with h | h
    · rw [h, Pi.single_zero, hzero]
    · rw [h, hi]
  · intro j _ hj
    rcases CubeSectionLanguages.Lang.zmod2_cases (x j) with h | h
    · rw [h, Pi.single_zero, hzero]
    · rw [h, hother j hj]
  · exact fun h => absurd (mem_univ i) h

theorem pol_eq {L : Set Relation} (h₂ : or2 ∈ L) (h₃ : parity3 ∈ L) : Pol L = projections := by
  funext m
  apply Set.Subset.antisymm
  · exact fun f hf => projection_of (hf _ h₂) (hf _ h₃)
  · rintro f ⟨i, rfl⟩ R _ t ht
    exact ht i

theorem parity3_affine : IsAffine parity3.tuples := by
  rw [isAffine_iff, CubeSectionLanguages.Lang.isAffine_iff]
  intro x hx y hy z hz
  have h : ∀ u v w : Fin 3 → ZMod 2, u 0 + u 1 + u 2 = 0 → v 0 + v 1 + v 2 = 0 →
      w 0 + w 1 + w 2 = 0 → (u + v + w) 0 + (u + v + w) 1 + (u + v + w) 2 = 0 := by
    intro u v w hu hv hw
    simp only [Pi.add_apply]
    linear_combination hu + hv + hw
  exact h x y z hx hy hz

/-- Proposition 11.8. -/
theorem clone_bounded_proof :
    Pol {or2, parity3} = projections ∧ Pol {or2, parity3, or3} = projections ∧
    CA {or2, parity3} ∧ ¬ CA {or2, parity3, or3} := by
  refine ⟨pol_eq (by simp) (by simp), pol_eq (by simp) (by simp), ?_, ?_⟩
  · rw [ca_iff]
    have hsub : lang {or2, parity3} ⊆ lang {or2} ∪ lang {parity3} := by
      rintro R (hR | hR)
      · exact Or.inl hR
      · exact Or.inr hR
    refine CubeSectionLanguages.Lang.ca_mono hsub (CubeSectionLanguages.Lang.ca_union ?_ ?_)
    · rw [lang_singleton]
      exact CubeSectionLanguages.Lang.ca_arity_two (by rintro R rfl; exact le_rfl)
    · rw [lang_singleton]
      exact CubeSectionLanguages.Lang.ca_affine (by rintro R rfl; exact parity3_affine)
  · rw [ca_iff]
    refine CubeSectionLanguages.Lang.not_ca_clause (R := toL or3)
      (toL_mem (show or3 ∈ ({or2, parity3, or3} : Set Relation) by simp)) rfl
      (ξ := (![0,0,0] : Fin 3 → ZMod 2)) (Set.ext ?_)
    show ∀ x : Fin 3 → ZMod 2, (x 0 = 1 ∨ x 1 = 1 ∨ x 2 = 1) ↔ x ≠ ![0,0,0]
    decide

end FiniteMath.Verification.CubeSectionExamples.Bridge
