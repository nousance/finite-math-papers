module

public import Review.CorankLowProof.Surjections
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # Lists of vectors with prescribed nonzero classes -/

noncomputable section
namespace CorankFinite

open Finset
open CorankLow (onto onto_eq)
open scoped Classical

variable {M N j : ℕ}

abbrev Tab (M N : ℕ) := Fin M → Fin N → ZMod 2

/-- Every one of the `j` classes occurs. -/
def cov (M j : ℕ) : Finset (Fin M → Option (Fin j)) := univ.filter fun f => ∀ c, ∃ i, f i = some c

theorem cov_card (M j : ℕ) : #(cov M j) = j.factorial * Nat.stirlingSecond (M+1) (j+1) := by
  have h1 : #((cov M j).filter fun f => ∃ i, f i = none) = onto M (j+1) := by
    refine card_equiv ((Equiv.refl _).arrowCongr (finSuccEquiv j).symm) fun f => ?_
    simp only [cov, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, i, hi⟩ y
      obtain ⟨z, rfl⟩ := (finSuccEquiv j).symm.surjective y
      cases z with
      | none => exact ⟨i, congrArg (finSuccEquiv j).symm hi⟩
      | some c => obtain ⟨i, hi⟩ := h c; exact ⟨i, congrArg (finSuccEquiv j).symm hi⟩
    · intro h
      refine ⟨fun c => ?_, ?_⟩
      · obtain ⟨i, hi⟩ := h ((finSuccEquiv j).symm (some c))
        exact ⟨i, (finSuccEquiv j).symm.injective hi⟩
      · obtain ⟨i, hi⟩ := h ((finSuccEquiv j).symm none)
        exact ⟨i, (finSuccEquiv j).symm.injective hi⟩
  have h2 : #((cov M j).filter fun f => ¬ ∃ i, f i = none) = onto M j := by
    symm
    unfold onto
    refine card_bij (fun g _ => fun i => some (g i)) ?_ ?_ ?_
    · intro g hg
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun c => ?_⟩, by simp⟩
      obtain ⟨i, hi⟩ := (mem_filter.1 hg).2 c
      exact ⟨i, congrArg some hi⟩
    · intro g _ g' _ h
      exact funext fun i => Option.some_injective _ (congrFun h i)
    · intro f hf
      obtain ⟨hf, no⟩ := mem_filter.1 hf
      have hf := (mem_filter.1 hf).2
      push Not at no
      choose g hg using fun i => Option.ne_none_iff_exists'.1 (no i)
      refine ⟨g, mem_filter.2 ⟨mem_univ _, fun c => ?_⟩, funext fun i => (hg i).symm⟩
      obtain ⟨i, hi⟩ := hf c
      exact ⟨i, Option.some_injective _ ((hg i).symm.trans hi)⟩
  have h := card_filter_add_card_filter_not (s := cov M j) fun f => ∃ i, f i = none
  rw [← h, h1, h2, onto_eq, onto_eq, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
  ring

/-- Zero or one of the vectors `V` in each place. -/
def fill (f : Fin M → Option (Fin j)) (V : Tab j N) : Tab M N := fun i => (f i).elim 0 V

theorem fill_none {f : Fin M → Option (Fin j)} {V : Tab j N} {i : Fin M} (h : f i = none) :
    fill f V i = 0 := by simp [fill, h]

theorem fill_some {f : Fin M → Option (Fin j)} {V : Tab j N} {i : Fin M} {c : Fin j}
    (h : f i = some c) : fill f V i = V c := by simp [fill, h]

def fam (M : ℕ) (Q : Finset (Tab j N)) : Finset (Tab M N) :=
  (cov M j ×ˢ Q).image fun z => fill z.1 z.2

theorem mem_fam {Q : Finset (Tab j N)} {x : Tab M N} :
    x ∈ fam M Q ↔ ∃ f ∈ cov M j, ∃ V ∈ Q, x = fill f V := by
  simp only [fam, mem_image, mem_product]
  constructor
  · rintro ⟨⟨f, V⟩, ⟨hf, hV⟩, rfl⟩; exact ⟨f, hf, V, hV, rfl⟩
  · rintro ⟨f, hf, V, hV, rfl⟩; exact ⟨(f, V), ⟨hf, hV⟩, rfl⟩

/-- The number of lists with representatives in `Q`. -/
theorem fam_card {Q : Finset (Tab j N)} (closed : ∀ V ∈ Q, ∀ σ : Equiv.Perm (Fin j), V ∘ σ ∈ Q)
    (inj : ∀ V ∈ Q, Function.Injective V) (nz : ∀ V ∈ Q, ∀ c, V c ≠ 0) :
    #(fam M Q) = Nat.stirlingSecond (M+1) (j+1) * #Q := by
  have fib : ∀ x ∈ fam M Q, #((cov M j ×ˢ Q).filter fun z => fill z.1 z.2 = x) = j.factorial := by
    intro x hx
    obtain ⟨f, hf, V, hV, rfl⟩ := mem_fam.1 hx
    have cf := (mem_filter.1 hf).2
    let act : Equiv.Perm (Fin j) → (Fin M → Option (Fin j)) × Tab j N := fun σ =>
      (fun i => (f i).map σ.symm, V ∘ σ)
    have ai : Function.Injective act := fun σ τ h => by
      have h2 : V ∘ σ = V ∘ τ := congrArg Prod.snd h
      exact Equiv.ext fun c => inj V hV (congrFun h2 c)
    rw [show j.factorial = #(univ.image act) by
      rw [card_image_of_injective _ ai, card_univ, Fintype.card_perm, Fintype.card_fin]]
    congr 1
    ext ⟨f', V'⟩
    simp only [mem_filter, mem_product, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hf', hV'⟩, e⟩
      have cf' := (mem_filter.1 hf').2
      have ex (c : Fin j) : ∃ d, V d = V' c := by
        obtain ⟨i, hi⟩ := cf' c
        have h := congrFun e i
        rw [fill_some hi] at h
        cases h' : f i with
        | none => rw [fill_none h'] at h; exact absurd h (nz V' hV' c)
        | some d => rw [fill_some h'] at h; exact ⟨d, h.symm⟩
      choose τ hτ using ex
      have τi : Function.Injective τ := fun c d h => inj V' hV' (by rw [← hτ, ← hτ, h])
      let σ : Equiv.Perm (Fin j) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 τi)
      refine ⟨σ, Prod.ext (funext fun i => ?_) (funext fun c => hτ c)⟩
      change (f i).map σ.symm = f' i
      have h := congrFun e i
      cases h1 : f i with
      | none =>
        rw [fill_none h1] at h
        cases h2 : f' i with
        | none => rfl
        | some c => rw [fill_some h2] at h; exact absurd h (nz V' hV' c)
      | some d =>
        rw [fill_some h1] at h
        cases h2 : f' i with
        | none => rw [fill_none h2] at h; exact absurd h.symm (nz V hV d)
        | some c =>
          rw [fill_some h2, ← hτ] at h
          have : d = σ c := (inj V hV h).symm
          rw [this]; simp
    · rintro ⟨σ, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      refine ⟨⟨mem_filter.2 ⟨mem_univ _, fun c => ?_⟩, closed V hV σ⟩, funext fun i => ?_⟩
      · obtain ⟨i, hi⟩ := cf (σ c)
        exact ⟨i, by simp [act, hi]⟩
      · cases h1 : f i with
        | none => rw [fill_none h1, fill_none (by simp [act, h1])]
        | some d =>
          rw [fill_some h1, fill_some (c := σ.symm d) (by simp [act, h1])]
          simp [act]
  have h := card_eq_sum_card_fiberwise (f := fun z : (Fin M → Option (Fin j)) × Tab j N =>
    fill z.1 z.2) (s := cov M j ×ˢ Q) (t := fam M Q) fun z hz => mem_image_of_mem _ hz
  rw [sum_congr rfl fib, sum_const, smul_eq_mul, card_product, cov_card] at h
  refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos j) ?_
  rw [← h]; ring

end CorankFinite
