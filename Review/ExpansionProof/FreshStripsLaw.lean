module

public import Review.ExpansionProof.Law

@[expose] public section

/-! # Exact conditioning on three disjoint sets of entries -/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

variable {m l k d u v a b : ℕ} {r p z : ℝ}

/-- Read three arbitrary disjoint families of entries. Each family has
its product law, independently of both others. Empty families are allowed. -/
theorem expect_three_entries {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] (h : r + p + z = 1)
    {f : ι → Entry m l} {g : κ → Entry m l} {w : τ → Entry m l}
    (hf : Function.Injective f) (hg : Function.Injective g) (hw : Function.Injective w)
    (hfg : ∀ i j, f i ≠ g j) (hfw : ∀ i j, f i ≠ w j) (hgw : ∀ i j, g i ≠ w j)
    (P : (ι → Fin 3) → (κ → Fin 3) → (τ → Fin 3) → ℝ) :
    (∑ x, weight r p z x * P (readEntries f x) (readEntries g x) (readEntries w x)) =
      ∑ y, (∏ i, ![r, p, z] (y i)) * ∑ y', (∏ j, ![r, p, z] (y' j)) *
        ∑ y'', (∏ k, ![r, p, z] (y'' k)) * P y y' y'' := by
  let e := Equiv.sumArrowEquivProdArrow κ τ (Fin 3)
  have hne : ∀ i j, f i ≠ Sum.elim g w j := by
    rintro i (j | j)
    · exact hfg i j
    · exact hfw i j
  refine (expect_entries_split h hf (hg.sumElim hw hgw) hne
    (fun y t => P y (e t).1 (e t).2)).trans ?_
  refine sum_congr rfl fun y _ => congrArg ((∏ i, ![r, p, z] (y i)) * ·) ?_
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [mul_sum, Fintype.prod_sum_type, mul_assoc, Equiv.apply_symm_apply]
  rfl

theorem expect_three_blocks (h : r + p + z = 1)
    {f : Entry k d → Entry m l} {g : Entry u v → Entry m l} {w : Entry a b → Entry m l}
    (hf : Function.Injective f) (hg : Function.Injective g) (hw : Function.Injective w)
    (hfg : ∀ i j, f i ≠ g j) (hfw : ∀ i j, f i ≠ w j) (hgw : ∀ i j, g i ≠ w j)
    (P : Sample k d → Sample u v → Sample a b → ℝ) :
    (∑ x, weight r p z x * P (readBlock f x) (readBlock g x) (readBlock w x)) =
      ∑ y, weight r p z y * ∑ y', weight r p z y' *
        ∑ y'', weight r p z y'' * P y y' y'' := by
  rw [expect_as_entries (fun y => ∑ y', weight r p z y' *
    ∑ y'', weight r p z y'' * P y y' y'')]
  simp_rw [expect_as_entries (P := fun y' => ∑ y'', weight r p z y'' * P _ y' y'')]
  simp_rw [expect_as_entries (P := P _ _)]
  exact expect_three_entries h hf hg hw hfg hfw hgw
    (fun y y' y'' => P (Function.curry y) (Function.curry y') (Function.curry y''))

/-- After fixing the first block, the two remaining tests may depend on
that block. Their conditional probabilities multiply exactly. -/
theorem prob_three_blocks (h : r + p + z = 1)
    {f : Entry k d → Entry m l} {g : Entry u v → Entry m l} {w : Entry a b → Entry m l}
    (hf : Function.Injective f) (hg : Function.Injective g) (hw : Function.Injective w)
    (hfg : ∀ i j, f i ≠ g j) (hfw : ∀ i j, f i ≠ w j) (hgw : ∀ i j, g i ≠ w j)
    (P : Sample k d → Prop) (Q : Sample k d → Sample u v → Prop)
    (R : Sample k d → Sample a b → Prop) :
    prob r p z (fun x => P (readBlock f x) ∧ Q (readBlock f x) (readBlock g x) ∧
      R (readBlock f x) (readBlock w x)) =
      ∑ y, if P y then weight r p z y * (prob r p z (Q y) * prob r p z (R y)) else 0 := by
  let score (E : Prop) : ℝ := if E then 1 else 0
  rw [prob_eq_sum, expect_three_blocks h hf hg hw hfg hfw hgw
    (fun y y' y'' => score (P y ∧ Q y y' ∧ R y y''))]
  unfold score
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : P y
  · rw [ite_eq_left hy]
    congr 1
    rw [prob, sum_mul]
    refine sum_congr rfl fun y' _ => ?_
    by_cases hy' : Q y y'
    · simp [hy, hy', prob_eq_sum]
    · simp [hy, hy']
  · simp [hy]

/-- The first strip adds columns on the selected rows, and the second adds
rows on the selected columns. The latter is transposed to give the same
column-wise law. The opposite corner is never read. -/
theorem prob_fresh_strips_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hz : 0 ≤ z) (h : r + p + z = 1)
    {s : Fin k → Fin m} {t : Fin d → Fin l} {s' : Fin a → Fin m} {t' : Fin b → Fin l}
    (hs : Function.Injective s) (ht : Function.Injective t)
    (hs' : Function.Injective s') (ht' : Function.Injective t')
    (hss' : ∀ i j, s i ≠ s' j) (htt' : ∀ i j, t i ≠ t' j)
    (P : Sample k d → Prop) (Q : Sample k d → Sample k b → Prop)
    (R : Sample k d → Sample d a → Prop) {C : ℝ}
    (hcost : ∀ y, P y → prob r p z (Q y) * prob r p z (R y) ≤ C) :
    prob r p z (fun x => P (subSample s t x) ∧
      Q (subSample s t x) (subSample s t' x) ∧
      R (subSample s t x) (subSample t s' (transpose x))) ≤ prob r p z P * C := by
  have hinj : Function.Injective (Prod.map t s' ∘ Prod.swap : Entry d a → Entry m l) :=
    (ht.prodMap hs').comp Prod.swap_injective
  refine (prob_three_blocks h (ht.prodMap hs) (ht'.prodMap hs) hinj
    (fun i j he => htt' i.1 j.1 (congrArg Prod.fst he))
    (fun i j he => hss' i.2 j.1 (congrArg Prod.snd he))
    (fun i j he => hss' i.2 j.1 (congrArg Prod.snd he)) P Q R).trans_le ?_
  conv_rhs => rw [prob, sum_mul]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : P y
  · rw [ite_eq_left hy, ite_eq_left hy]
    exact mul_le_mul_of_nonneg_left (hcost y hy) (weight_nonneg hr hp hz y)
  · simp [hy]

end FiniteMath.Boundary
end
