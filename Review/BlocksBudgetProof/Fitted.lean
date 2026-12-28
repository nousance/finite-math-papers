module

public import Review.BlocksBudgetProof.Lists

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Groups of several sizes, spread evenly over the blocks: upper bound from labelled designs -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Budget
open Rates Fit Transfer Design

/-- With all labels some estimator has error at most r for the sizes l. -/
def ListFit (κ : Type*) [Fintype κ] {k : ℕ} (l : Fin k → ℕ) (h : ℕ) (r : ℝ) : Prop :=
  ∃ T : (∀ i, Fin (l i) → κ) → Measure (κ → ℝ), (∀ d, isLaw (T d)) ∧
    (∀ d e, (∀ i s, count (d i) s = count (e i) s) → T d = T e) ∧
    ∀ μ, isLaw μ → atMost h μ → listError T μ ≤ ENNReal.ofReal r

theorem fit_rename {κ κ' : Type*} [Fintype κ] [Fintype κ'] (e : κ ≃ κ') {k : ℕ} {l : Fin k → ℕ}
    {h : ℕ} {r : ℝ} (H : ListFit κ' l h r) : ListFit κ l h r := by
  obtain ⟨T, lT, rT, hT⟩ := H
  have cnt {n : ℕ} (x : Fin n → κ) (i : κ') : count (fun t => e (x t)) i = count x (e.symm i) := by
    unfold count
    congr 1
    ext t
    simp [Equiv.eq_symm_apply]
  refine ⟨fun d => (T fun j t => e (d j t)).map (rename e), fun d => rename_law e (lT _),
    fun d d' h => congrArg (fun ν => ν.map (rename e)) (rT _ _ fun j i => by rw [cnt, cnt]; exact h j _),
    fun μ lμ aμ => ?_⟩
  set μ' := μ.map (rename e.symm) with hμ'
  have lμ' := rename_law e.symm lμ
  have back : μ'.map (rename e) = μ := by
    rw [hμ', Measure.map_map (rename_measurable e) (rename_measurable e.symm)]
    have : rename e ∘ rename e.symm = id := by funext p i; simp [rename]
    rw [this, Measure.map_id]
  have on {n : ℕ} (x : Fin n → κ) : one μ' (fun t => e (x t)) = one μ x := by
    rw [one, hμ', integral_map (rename_measurable e.symm).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)), one]
    simp [rename]
  let E : (∀ i, Fin (l i) → κ) ≃ (∀ i, Fin (l i) → κ') :=
    Equiv.piCongrRight fun i => Equiv.arrowCongr (Equiv.refl _) e
  refine le_trans ?_ (hT μ' lμ' (rename_atMost e.symm aμ))
  rw [listError, listError, ← Equiv.sum_comp E]
  refine Finset.sum_le_sum fun d _ => ?_
  have e1 : ∏ i, one μ' (E d i) = ∏ i, one μ (d i) := Finset.prod_congr rfl fun j _ => on (d j)
  rw [e1]
  refine mul_le_mul_right ?_ _
  conv_lhs => rw [← back]
  exact rename_wasserstein e _ _

variable {ι : Type*} [Fintype ι] {b : ℕ}

theorem list_total {μ : Measure (ι → ℝ)} (hμ : isLaw μ) {k : ℕ} (l : Fin k → ℕ) :
    ∑ y : ∀ i, Fin (l i) → ι, ENNReal.ofReal (∏ i, one μ (y i)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.prod_nonneg fun i _ => one_nonneg hμ (y i),
    ← ENNReal.ofReal_one]
  congr 1
  have := Finset.prod_univ_sum (fun i : Fin k => (univ : Finset (Fin (l i) → ι))) fun i y => one μ y
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp [one_total hμ]

/-- The estimates of the pooled laws can be combined. -/
theorem fitted [Nonempty ι] (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) {h : ℕ} (hh : 1 ≤ h)
    (hF : 2*h < bound (Fintype.card ι) b) : ∃ A : ℝ, 0 ≤ A ∧ ∀ R : Kind ι, R = lost ∨ R = pooled →
      ∀ {k : ℕ} (l : Fin k → ℕ) (r : ℝ), 0 < r →
        (∀ B : Blk ι b, ListFit (Option {i // i ∉ B.1}) l h r) →
          riskList R b h l ≤ ENNReal.ofReal (A * r) := by
  obtain ⟨A, A0, hA⟩ := join_spec (ι := ι) hb hm hh hF
  refine ⟨A * (Fintype.card (Blk ι b) + 1), by positivity, fun R hR k l r r0 input => ?_⟩
  choose t lt rt et using input
  let τ (d : DataList ι b l) (B : Blk ι b) : Measure (Option {i // i ∉ B.1} → ℝ) :=
    t B fun j x => merged B.1 (d B j x)
  refine iInf₂_le_of_le (fun d => join h r (τ d)) ⟨fun d => (hA r r0 (τ d) fun B => lt B _).1,
    fun d e k => ?_⟩ (iSup₂_le fun μ ⟨lμ, aμ⟩ => ?_)
  · refine congrArg (join h r) (funext fun B => rt B _ _ fun j o => ?_)
    exact merged_count (pooled_kind hR (k B j)) o
  have pt (d : DataList ι b l) := (hA r r0 (τ d) fun B => lt B _).2 μ lμ aμ
  let P (y : ∀ i, Fin (l i) → ι) : ℝ≥0∞ := ENNReal.ofReal (∏ i, one μ (y i))
  have P1 : ∑ y, P y = 1 := list_total lμ l
  have wt (d : DataList ι b l) : ENNReal.ofReal (∏ B, ∏ i, ∫ p, ∏ t, p (d B i t) ∂μ) = ∏ B, P (d B) :=
    ENNReal.ofReal_prod_of_nonneg fun B _ => Finset.prod_nonneg fun i _ => one_nonneg lμ (d B i)
  have tot : ∑ d : DataList ι b l, ∏ B, P (d B) = 1 := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum fun _ => univ]
    simp [P1]
  have each (B : Blk ι b) : ∑ d : DataList ι b l, (∏ B, P (d B)) *
      wasserstein (τ d B) (μ.map (project B.1)) ≤ ENNReal.ofReal r := by
    rw [marginal' P1 B fun y => wasserstein (t B fun j x => merged B.1 (y j x)) (μ.map (project B.1))]
    refine le_trans (le_of_eq ?_) (et B _ (project_law B.1 lμ) (project_atMost B.1 aμ))
    have := fiber_list (fun i (x : Fin (l i) → ι) t => merged B.1 (x t)) (fun i => one_nonneg lμ)
      fun z => wasserstein (t B z) (μ.map (project B.1))
    refine this.trans ?_
    rw [listError]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← one_project B.1 lμ]
    exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl
  calc errorList (fun d => join h r (τ d)) μ
      ≤ ∑ d : DataList ι b l, (∏ B, P (d B)) * (ENNReal.ofReal A *
          (∑ B, wasserstein (τ d B) (μ.map (project B.1)) + ENNReal.ofReal r)) :=
        Finset.sum_le_sum fun d _ => by rw [wt]; exact mul_le_mul_right (pt d) _
    _ = ENNReal.ofReal A * (∑ B, ∑ d : DataList ι b l, (∏ B, P (d B)) *
          wasserstein (τ d B) (μ.map (project B.1)) + ENNReal.ofReal r) := by
        rw [Finset.sum_comm]
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun B _ => by ring
        · rw [← Finset.sum_mul, tot, one_mul]
    _ ≤ ENNReal.ofReal A * (∑ _B : Blk ι b, ENNReal.ofReal r + ENNReal.ofReal r) :=
        mul_le_mul_right (add_le_add (Finset.sum_le_sum fun B _ => each B) le_rfl) _
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => r0.le,
          ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => r0.le) r0.le, ← ENNReal.ofReal_mul A0]
        congr 1
        simp; ring

end Budget
end ChangingBlocks
