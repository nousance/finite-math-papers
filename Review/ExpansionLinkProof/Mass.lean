module

public import Review.ExpansionLinkProof.SupportDefs
public import Review.ExpansionLinkProof.Marginal

@[expose] public section

/-! # Fair and lazy mass of a triple and of two pairs -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkSupport

open Finset
open scoped Classical
open LinkMarginal

variable {m : ℕ} {s t : ℝ}

theorem mem_triple (e : Fin 3 ↪ Fin m) (x : Fin m → ℝ) :
    x ∈ tripleSpace e s t ↔ x (e 1) = s * x (e 0) ∧ x (e 2) = t * x (e 0) := Iff.rfl

theorem mem_pairs (e : Fin 4 ↪ Fin m) (x : Fin m → ℝ) :
    x ∈ pairsSpace e s t ↔ x (e 1) = s * x (e 0) ∧ x (e 3) = t * x (e 2) := Iff.rfl

theorem fair_sum (V : Space m) :
    fair V = ∑ y : Fin m → Bool, (if signs y ∈ V then 1 else 0) * ∏ _i : Fin m, (1/2 : ℝ) := by
  rw [← sum_mul, fair, accepted, card_filter, prod_const, card_univ, Fintype.card_fin, one_div_pow]
  push_cast
  ring

theorem lazy_sum (p : ℝ) (V : Space m) :
    lazy p V = ∑ y : Fin m → Fin 3,
      (if (fun i => ![(0:ℝ),1,-1] (y i)) ∈ V then 1 else 0) * ∏ i, ![1-2*p,p,p] (y i) := by
  refine sum_congr rfl fun y _ => ?_
  split <;> simp

theorem half_total : ∑ _b : Bool, (1/2 : ℝ) = 1 := by norm_num

theorem lazy_total (p : ℝ) : ∑ a, ![1-2*p,p,p] a = 1 := by
  simp [Fin.sum_univ_three]
  ring

theorem fair_triple (e : Fin 3 ↪ Fin m) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    fair (tripleSpace e s t) = 1/4 := by
  rw [fair_sum]
  refine (marginal_if e (fun _ : Bool => (1/2 : ℝ)) half_total _
    (fun z => signs z 1 = s * signs z 0 ∧ signs z 2 = t * signs z 0) ?_).trans ?_
  · exact fun _ => Iff.rfl
  rw [sum_three]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num [signs]

theorem fair_pairs (e : Fin 4 ↪ Fin m) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    fair (pairsSpace e s t) = 1/4 := by
  rw [fair_sum]
  refine (marginal_if e (fun _ : Bool => (1/2 : ℝ)) half_total _
    (fun z => signs z 1 = s * signs z 0 ∧ signs z 3 = t * signs z 2) ?_).trans ?_
  · exact fun _ => Iff.rfl
  rw [sum_four]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num [signs]

theorem lazy_triple (p : ℝ) (e : Fin 3 ↪ Fin m) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    lazy p (tripleSpace e s t) = (1-2*p)^3 + 2*p^3 := by
  rw [lazy_sum]
  refine (marginal_if e _ (lazy_total p) _ (fun z => ![(0:ℝ),1,-1] (z 1) = s * ![(0:ℝ),1,-1] (z 0) ∧
    ![(0:ℝ),1,-1] (z 2) = t * ![(0:ℝ),1,-1] (z 0)) ?_).trans ?_
  · exact fun _ => Iff.rfl
  rw [sum_three]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    norm_num [Fin.sum_univ_three, Fin.prod_univ_three] <;> ring

theorem lazy_pairs (p : ℝ) (e : Fin 4 ↪ Fin m) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    lazy p (pairsSpace e s t) = ((1-2*p)^2 + 2*p^2)^2 := by
  rw [lazy_sum]
  refine (marginal_if e _ (lazy_total p) _ (fun z => ![(0:ℝ),1,-1] (z 1) = s * ![(0:ℝ),1,-1] (z 0) ∧
    ![(0:ℝ),1,-1] (z 3) = t * ![(0:ℝ),1,-1] (z 2)) ?_).trans ?_
  · exact fun _ => Iff.rfl
  rw [sum_four]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    norm_num [Fin.sum_univ_three, Fin.prod_univ_four] <;> ring

end FiniteMath.Verification.ExpansionLinkSupport
end
