module

public import Review.CubeSectionRateProof.PayTwice
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Algebra.Operations

@[expose] public section
/-! # The normal form after exposing controls -/

noncomputable section
namespace CubeRate
open Finset Module
open scoped Classical

/-- Functions of the settings of `h` controls. -/
abbrev Fn (h : ℕ) := Finset (Fin h) → ℚ

/-- Affine functions. -/
def W1 (h : ℕ) : Submodule ℚ (Fn h) :=
  Submodule.span ℚ (Set.range fun o : Option (Fin h) => fun x : Finset (Fin h) =>
    match o with
    | none => (1:ℚ)
    | some i => if i ∈ x then 1 else 0)

lemma one_mem_W1 (h : ℕ) : (1 : Fn h) ∈ W1 h := Submodule.subset_span ⟨none, rfl⟩

lemma affine_mem_W1 {h : ℕ} (β : ℚ) (l : Fin h → ℚ) :
    (fun x : Finset (Fin h) => β + ∑ i ∈ x, l i) ∈ W1 h := by
  have : (fun x : Finset (Fin h) => β + ∑ i ∈ x, l i) =
      β • (1 : Fn h) + ∑ i, l i • (fun x : Finset (Fin h) => if i ∈ x then (1:ℚ) else 0) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.one_apply, smul_eq_mul, mul_one,
      mul_ite, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [this]
  exact add_mem ((W1 h).smul_mem _ (one_mem_W1 h))
    (sum_mem fun i _ => (W1 h).smul_mem _ (Submodule.subset_span ⟨some i, rfl⟩))

/-- Normal form: `h` controls with feasible settings `F`, `n` exterior bits with their shifts,
all affine in `r` chosen shifts `u`, and one vector equation. -/
structure Core (s h r n : ℕ) where
  F : Finset (Finset (Fin h))
  hF : ∃ R : Set (Fn h), R ⊆ (W1 h * W1 h * W1 h : Submodule ℚ (Fn h)) ∧
    ∀ x, x ∈ F ↔ ∀ f ∈ R, f x = 0
  u : Fin r → Fn h
  hu : ∀ j, u j ∈ W1 h
  hu1 : ∀ j, ∀ x ∈ F, u j x = 0 ∨ u j x = 1 ∨ u j x = -1
  Sh : Fin n → Set (Fn h)
  hSh : ∀ e, ∀ f ∈ Sh e, f ∈ Submodule.span ℚ (insert 1 (Set.range u))
  hSh1 : ∀ e, ∀ f ∈ Sh e, ∀ x ∈ F, f x = 0 ∨ f x = 1 ∨ f x = -1
  hSh2 : ∀ e, ∀ f ∈ Sh e, ∀ g ∈ Sh e, ∀ x ∈ F, f x = 1 → g x ≠ -1
  w : Fin n → Fin s → ℚ
  c₀ : Fin s → ℚ
  c : Fin h → Fin s → ℚ

variable {s h r n : ℕ}

/-- The assignments of the exterior bits that pass at `x`. -/
def Core.fibre (D : Core s h r n) (x : Finset (Fin h)) : Finset (Finset (Fin n)) :=
  univ.filter fun y => (∀ e, ∀ f ∈ D.Sh e, (f x = 1 → e ∉ y) ∧ (f x = -1 → e ∈ y)) ∧
    D.c₀ + ∑ i ∈ x, D.c i + ∑ e ∈ y, D.w e = 0

def Core.count (D : Core s h r n) : ℕ := ∑ x ∈ D.F, #(D.fibre x)

lemma Core.count_le (D : Core s h r n) : D.count ≤ #D.F * maxHits D.w := by
  have h0 : ∀ x ∈ D.F, #(D.fibre x) ≤ maxHits D.w := by
    intro x _
    have h1 := hits_le_max D.w (-(D.c₀ + ∑ i ∈ x, D.c i))
    refine le_trans (card_le_card fun y hy => ?_) h1
    have h2 := (mem_filter.mp hy).2.2
    simp only [mem_filter, mem_univ, true_and]
    exact eq_neg_of_add_eq_zero_right h2
  exact (sum_le_card_nsmul D.F _ _ h0).trans_eq (smul_eq_mul _ _)

end CubeRate
