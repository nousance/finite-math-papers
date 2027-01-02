module

public import Review.BallsNormalProof.Fourier
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! # The number of lists with given letter counts -/

noncomputable section
namespace BallsNormal
open Finset
open scoped Classical

variable {K X : Type} [Fintype K] [Fintype X]

def times (f : K → X) (x : X) : ℕ := #{j | f j = x}

lemma times_card (f : K → X) (x : X) : Fintype.card {j // f j = x} = times f x := by
  rw [Fintype.card_subtype]; unfold times; congr

lemma times_sum (f : K → X) : ∑ x, times f x = Fintype.card K := by
  unfold times
  rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]

lemma exists_times (N : X → ℕ) (h : ∑ x, N x = Fintype.card K) : ∃ f : K → X, times f = N := by
  have e : Fintype.card K = Fintype.card (Σ x, Fin (N x)) := by simp [h]
  let g := Fintype.equivOfCardEq e
  refine ⟨fun j => (g j).1, funext fun x => ?_⟩
  rw [← times_card]
  have e1 : {j // (g j).1 = x} ≃ {y : Σ x, Fin (N x) // y.1 = x} :=
    g.subtypeEquiv fun j => Iff.rfl
  have e2 : {y : Σ x, Fin (N x) // y.1 = x} ≃ Fin (N x) :=
    { toFun := fun y => Fin.cast (by rw [y.2]) y.1.2
      invFun := fun i => ⟨⟨x, i⟩, rfl⟩
      left_inv := by rintro ⟨⟨a, i⟩, rfl⟩; rfl
      right_inv := fun i => rfl }
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_fin]

lemma orbit (f g : K → X) (h : times f = times g) : ∃ σ : Equiv.Perm K, f ∘ σ = g := by
  have e : ∀ x, Nonempty ({j // g j = x} ≃ {j // f j = x}) := fun x =>
    ⟨Fintype.equivOfCardEq (by rw [times_card, times_card, h])⟩
  refine ⟨Equiv.ofFiberEquiv fun x => (e x).some, funext fun j => ?_⟩
  exact Equiv.ofFiberEquiv_map _ j

theorem count_lists (N : X → ℕ) (h : ∑ x, N x = Fintype.card K) :
    #{f : K → X | times f = N} * ∏ x, (N x).factorial = (Fintype.card K).factorial := by
  obtain ⟨f, hf⟩ := exists_times N h
  rw [← Fintype.card_perm, ← card_univ,
    card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm K => f ∘ σ) (t := {f : K → X | times f = N})]
  · rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun g hg => ?_
    have hg : times g = N := (mem_filter.1 hg).2
    obtain ⟨σ, hσ⟩ := orbit f g (hf.trans hg.symm)
    have st := DomMulAct.stabilizer_card f
    have : ∏ x, (N x).factorial = ∏ x, (Fintype.card {a // f a = x}).factorial :=
      prod_congr rfl fun x _ => by rw [times_card, hf]
    rw [this, ← st, Fintype.card_subtype]
    refine card_nbij' (fun τ => τ * σ) (fun τ => τ * σ⁻¹) ?_ ?_ ?_ ?_
    · intro τ hτ
      have : f ∘ τ = f := (mem_filter.1 (mem_coe.1 hτ)).2
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, this, hσ]
    · intro τ hτ
      have : f ∘ τ = g := (mem_filter.1 (mem_coe.1 hτ)).2
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, this, ← hσ, Function.comp_assoc, ← Equiv.Perm.coe_mul]
      simp
    · intro τ _; simp
    · intro τ _; simp
  · intro σ _
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [← hf]
    funext x
    rw [← times_card, ← times_card]
    exact Fintype.card_congr (σ.subtypeEquiv fun j => Iff.rfl)

end BallsNormal
