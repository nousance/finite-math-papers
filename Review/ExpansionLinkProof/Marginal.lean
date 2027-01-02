module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! # Sums over words that depend on a few letters only -/

noncomputable section
namespace FiniteMath.Verification.LinkMarginal

open Finset
open scoped Classical

variable {α : Type*} [Fintype α] {m s : ℕ}

theorem total (κ : Type*) [Fintype κ] [DecidableEq κ] (w : α → ℝ) (hw : ∑ a, w a = 1) :
    ∑ u : κ → α, ∏ i, w (u i) = 1 := by
  have h := (Finset.prod_univ_sum (fun _ : κ => (univ : Finset α)) (fun _ a => w a)).symm
  simp only [Fintype.piFinset_univ] at h
  rw [h, hw, prod_const_one]

/-- The letters outside the image of `e` contribute the factor one. -/
theorem marginal (e : Fin s ↪ Fin m) (w : α → ℝ) (hw : ∑ a, w a = 1) (f : (Fin s → α) → ℝ) :
    ∑ y : Fin m → α, f (y ∘ e) * ∏ i, w (y i) = ∑ z : Fin s → α, f z * ∏ i, w (z i) := by
  let g : Fin s ⊕ {j : Fin m // j ∉ Set.range e} ≃ Fin m :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range e))
  have hg (i : Fin s) : g (.inl i) = e i := rfl
  let q : (Fin m → α) ≃ (Fin s → α) × ({j : Fin m // j ∉ Set.range e} → α) :=
    (Equiv.arrowCongr g.symm (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have h1 (y : Fin m → α) : (q y).1 = y ∘ e := funext fun i => congrArg y (hg i)
  have h2 (y : Fin m → α) (j) : (q y).2 j = y (g (.inr j)) := rfl
  calc
    _ = ∑ z : (Fin s → α) × ({j : Fin m // j ∉ Set.range e} → α),
        (f z.1 * ∏ i, w (z.1 i)) * ∏ i, w (z.2 i) := by
      refine Fintype.sum_equiv q _ _ fun y => ?_
      rw [← g.prod_comp, Fintype.prod_sum_type, h1, mul_assoc]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun z _ => ?_
      dsimp only
      rw [← mul_sum, total _ w hw, mul_one]

theorem marginal_if (e : Fin s ↪ Fin m) (w : α → ℝ) (hw : ∑ a, w a = 1)
    (P : (Fin m → α) → Prop) (Q : (Fin s → α) → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ y, P y ↔ Q (y ∘ e)) :
    ∑ y : Fin m → α, (if P y then 1 else 0) * ∏ i, w (y i) =
      ∑ z : Fin s → α, (if Q z then 1 else 0) * ∏ i, w (z i) := by
  rw [← marginal e w hw]
  exact sum_congr rfl fun y _ => by simp only [h]

theorem sum_cons (F : (Fin (s+1) → α) → ℝ) :
    ∑ z, F z = ∑ a, ∑ y : Fin s → α, F (Fin.cons a y) := by
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_three (F : (Fin 3 → α) → ℝ) : ∑ z, F z = ∑ a, ∑ b, ∑ c, F ![a,b,c] := by
  simp only [sum_cons, Fintype.sum_unique]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => congrArg F ?_
  funext i
  fin_cases i <;> rfl

theorem sum_four (F : (Fin 4 → α) → ℝ) : ∑ z, F z = ∑ a, ∑ b, ∑ c, ∑ d, F ![a,b,c,d] := by
  rw [sum_cons]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_three]
  rfl

end FiniteMath.Verification.LinkMarginal
end
