module

public import Review.ExpansionProof.ClassSymmetry

@[expose] public section

/-!
# Multiplicity of labelled presentations

Two nonempty blocks allow a swap and two independent sign changes.
Three nonempty blocks allow all permutations and a single sign change.
-/

noncomputable section
namespace FiniteMath.Boundary.Classes

open Finset Function
open scoped Classical

variable {s : ℕ} {f g : Fin s → Fin 3} {b c : Fin s → Bool}

abbrev Code (s : ℕ) := (Fin s → Fin 3) × (Fin s → Bool)

def codes (s : ℕ) : Finset (Code s) := univ.filter (fun p => present p.1)

@[simp] theorem mem_codes {p : Code s} : p ∈ codes s ↔ present p.1 := by simp [codes]

def decode (p : Code s) : Core.Space s := plane p.1 p.2

def fiber (V : Core.Space s) : Finset (Code s) := (codes s).filter (fun p => decode p = V)

@[simp] theorem mem_fiber {p : Code s} {V : Core.Space s} :
    p ∈ fiber V ↔ present p.1 ∧ decode p = V := by simp [fiber]

private def three (f : Fin s → Fin 3) (b : Fin s → Bool)
    (u : Equiv.Perm (Fin 3) × Bool) : Code s :=
  (u.1 ∘ f,fun i => orient u.2 (b i))

private theorem three_inj (hf : Surjective f) (b : Fin s → Bool) : Injective (three f b) := by
  rintro ⟨σ,a⟩ ⟨τ,d⟩ h
  have h₁ : σ ∘ f = τ ∘ f := congrArg Prod.fst h
  have h₂ : (fun i => orient a (b i)) = fun i => orient d (b i) := congrArg Prod.snd h
  have he : σ = τ := by
    apply Equiv.ext
    intro j
    obtain ⟨i,rfl⟩ := hf j
    exact congrFun h₁ i
  obtain ⟨i,-⟩ := hf 0
  exact Prod.ext he (orient_inj (b i) (congrFun h₂ i))

theorem fiber_three (hf : Surjective f) (b : Fin s → Bool) :
    (fiber (plane f b)).card = 12 := by
  have he : fiber (plane f b) = univ.image (three f b) := by
    ext ⟨g,c⟩
    rw [mem_fiber,mem_image]
    constructor
    · rintro ⟨-,h⟩
      change plane g c = plane f b at h
      obtain ⟨σ,rfl⟩ := permutation_of_eq hf h.symm
      rw [plane_relabel] at h
      obtain ⟨a,rfl⟩ := orient_of_eq hf h.symm
      exact ⟨(σ,a),mem_univ _,rfl⟩
    · rintro ⟨⟨σ,a⟩,-,he⟩
      have hg : g = σ ∘ f := (congrArg Prod.fst he).symm
      have hc : c = fun i => orient a (b i) := (congrArg Prod.snd he).symm
      subst g c
      have hs := σ.surjective.comp hf
      obtain ⟨i,hi⟩ := hs 0
      obtain ⟨j,hj⟩ := hs 1
      exact ⟨⟨⟨i,mem_block.mpr hi⟩,⟨j,mem_block.mpr hj⟩⟩,
        (plane_relabel _ _ σ).trans (plane_orient ..)⟩
  rw [he,card_image_of_injective _ (three_inj hf b),card_univ,
    Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.card_bool]
  decide

private def exchange (e : Bool) : Equiv.Perm (Fin 3) :=
  if e then Equiv.refl _ else Equiv.swap 0 1

private theorem exchange_zero (e : Bool) :
    exchange e 0 = if e then 0 else 1 := by cases e <;> simp [exchange]

private theorem exchange_one (e : Bool) :
    exchange e 1 = if e then 1 else 0 := by cases e <;> simp [exchange]

private theorem only_two (ht : block f 2 = ∅) (i : Fin s) : f i = 0 ∨ f i = 1 := by
  have hi : f i ≠ 2 := fun h => by
    have := mem_block.mpr h
    simp [ht] at this
  revert hi
  generalize f i = j
  fin_cases j <;> decide

private theorem permutation_two (hf : present f) (ht : block f 2 = ∅) (hg : present g)
    (h : plane f b = plane g c) : ∃ e, g = exchange e ∘ f := by
  obtain ⟨i,hi⟩ := hf.1
  obtain ⟨j,hj⟩ := hf.2
  rw [mem_block] at hi hj
  have hi' (k : Fin s) (hk : f k = 0) : g k = g i := (same_direction h (hk.trans hi.symm)).1
  have hj' (k : Fin s) (hk : f k = 1) : g k = g j := (same_direction h (hk.trans hj.symm)).1
  have hy (d : Fin 3) (hd : (block g d).Nonempty) : g i = d ∨ g j = d := by
    obtain ⟨k,hk⟩ := hd
    rw [mem_block] at hk
    rcases only_two ht k with hx|hx
    · exact Or.inl ((hi' _ hx).symm.trans hk)
    · exact Or.inr ((hj' _ hx).symm.trans hk)
  have hex : ∃ e, g i = exchange e 0 ∧ g j = exchange e 1 := by
    rcases hy 0 hg.1 with h₀|h₀ <;> rcases hy 1 hg.2 with h₁|h₁
    · exact False.elim (by simp [h₀] at h₁)
    · exact ⟨true,by simp [h₀,h₁,exchange_zero,exchange_one]⟩
    · exact ⟨false,by simp [h₀,h₁,exchange_zero,exchange_one]⟩
    · exact False.elim (by simp [h₀] at h₁)
  obtain ⟨e,he,he'⟩ := hex
  refine ⟨e,funext fun k => ?_⟩
  rcases only_two ht k with hk|hk
  · exact (hi' _ hk).trans (by rw [comp_apply,hk,he])
  · exact (hj' _ hk).trans (by rw [comp_apply,hk,he'])

private theorem orientation_two (hf : present f) (ht : block f 2 = ∅)
    (h : plane f b = plane g c) :
    ∃ a d, c = fun i => orient (if f i = 0 then a else d) (b i) := by
  obtain ⟨i,hi⟩ := hf.1
  obtain ⟨j,hj⟩ := hf.2
  rw [mem_block] at hi hj
  refine ⟨orient (c i) (b i), orient (c j) (b j),funext fun k => ?_⟩
  rcases only_two ht k with hk|hk
  · simp [hk,← (same_direction h (hk.trans hi.symm)).2,orient_cancel]
  · simp [hk,← (same_direction h (hk.trans hj.symm)).2,orient_cancel]

private def two (f : Fin s → Fin 3) (b : Fin s → Bool)
    (u : Bool × Bool × Bool) : Code s :=
  (exchange u.1 ∘ f,fun i => orient (if f i = 0 then u.2.1 else u.2.2) (b i))

private theorem two_inj (hf : present f) (b : Fin s → Bool) : Injective (two f b) := by
  obtain ⟨i,hi⟩ := hf.1
  obtain ⟨j,hj⟩ := hf.2
  rw [mem_block] at hi hj
  rintro ⟨e,a,d⟩ ⟨e',a',d'⟩ h
  have h₀ : exchange e (f i) = exchange e' (f i) := congrFun (congrArg Prod.fst h) i
  have h₁ := congrFun (congrArg Prod.snd h) i
  have h₂ := congrFun (congrArg Prod.snd h) j
  simp only [two,hi,ite_true] at h₁
  simp [two,hj] at h₂
  refine Prod.ext ?_ (Prod.ext (orient_inj (b i) h₁) (orient_inj (b j) h₂))
  change e = e'
  cases e <;> cases e' <;> simp [hi,exchange_zero] at h₀ ⊢

theorem fiber_two (hf : present f) (ht : block f 2 = ∅) (b : Fin s → Bool) :
    (fiber (plane f b)).card = 8 := by
  have he : fiber (plane f b) = univ.image (two f b) := by
    ext ⟨g,c⟩
    rw [mem_fiber,mem_image]
    constructor
    · rintro ⟨hg,h⟩
      change plane g c = plane f b at h
      obtain ⟨e,rfl⟩ := permutation_two hf ht hg h.symm
      obtain ⟨a,d,rfl⟩ := orientation_two hf ht h.symm
      exact ⟨(e,a,d),mem_univ _,rfl⟩
    · rintro ⟨⟨e,a,d⟩,-,he⟩
      have hg : g = exchange e ∘ f := (congrArg Prod.fst he).symm
      have hc : c = fun i => orient (if f i = 0 then a else d) (b i) :=
        (congrArg Prod.snd he).symm
      subst g c
      obtain ⟨i,hi⟩ := hf.1
      obtain ⟨j,hj⟩ := hf.2
      rw [mem_block] at hi hj
      refine ⟨?_,(plane_relabel _ _ (exchange e)).trans (plane_orient_two ht b a d)⟩
      change present (exchange e ∘ f)
      cases e
      · exact ⟨⟨j,by simp [hj,exchange_one]⟩,⟨i,by simp [hi,exchange_zero]⟩⟩
      · exact ⟨⟨i,by simp [hi,exchange_zero]⟩,⟨j,by simp [hj,exchange_one]⟩⟩
  rw [he,card_image_of_injective _ (two_inj hf b),card_univ]
  simp

theorem fiber_card (hf : present f) (b : Fin s → Bool) :
    (fiber (plane f b)).card = if (block f 2).card = 0 then 8 else 12 := by
  simp only [card_eq_zero]
  split
  · exact fiber_two hf ‹_› b
  · exact fiber_three (all_present hf ‹_›) b

end FiniteMath.Boundary.Classes
end
