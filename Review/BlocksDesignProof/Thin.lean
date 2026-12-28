module

public import Review.BlocksDesignProof.Drawn

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Random blocks: enough groups for every block -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Design
open Rates Fit Transfer

/-- The mean of a function of some of several independent draws. -/
theorem sub_marginal {S J J' Y : Type*} [CommSemiring S] [Fintype J] [DecidableEq J] [Fintype J']
    [DecidableEq J'] [Fintype Y] {P : Y → S} (P1 : ∑ y, P y = 1) {f : J' → J}
    (hf : Function.Injective f) (g : (J' → Y) → S) :
    ∑ d : J → Y, (∏ j, P (d j)) * g (fun j => d (f j)) = ∑ z : J' → Y, (∏ j, P (z j)) * g z := by
  let E : J' ⊕ {j // j ∉ Set.range f} ≃ J :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range f))
  have El (j) : E (.inl j) = f j := rfl
  rw [← Equiv.sum_comp ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr E (Equiv.refl Y))),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e (u : {j // j ∉ Set.range f} → Y) (j) : ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      (Equiv.arrowCongr E (Equiv.refl Y))) (z, u) (E j) = Sum.elim z u j := by
    simp [Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
  have total : ∑ u : {j // j ∉ Set.range f} → Y, ∏ j, P (u j) = 1 := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum fun _ => univ]
    simp [P1]
  calc _ = ∑ u : {j // j ∉ Set.range f} → Y, (∏ j, P (u j)) * ((∏ j, P (z j)) * g z) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Equiv.prod_comp E]
        simp only [← El, e]
        rw [Fintype.prod_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        ring
    _ = _ := by rw [← Finset.sum_mul, total, one_mul]

variable {ι : Type*} [Fintype ι] {b : ℕ}

/-- The number of groups with block B. -/
def times {N : ℕ} (β : Fin N → Blk ι b) (B : Blk ι b) : ℕ := (univ.filter fun j => β j = B).card

/-- Every block has at least M groups. -/
def full {N : ℕ} (M : ℕ) (β : Fin N → Blk ι b) : Prop := ∀ B, M ≤ times β B

theorem exists_places {N M : ℕ} {β : Fin N → Blk ι b} (h : full M β) :
    ∃ f : Blk ι b × Fin M → Fin N, Function.Injective f ∧ ∀ B j, β (f (B, j)) = B := by
  have (B : Blk ι b) : ∃ g : Fin M ↪ Fin N, ∀ j, β (g j) = B := by
    have c : Fintype.card (Fin M) ≤ Fintype.card {j // β j = B} := by
      rw [Fintype.card_fin, Fintype.card_subtype]; exact h B
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le c
    exact ⟨g.trans (Function.Embedding.subtype _), fun j => (g j).2⟩
  choose g hg using this
  refine ⟨fun x => g x.1 x.2, fun x y e => ?_, fun B j => hg B j⟩
  have : x.1 = y.1 := by rw [← hg x.1 x.2, ← hg y.1 y.2]; exact congrArg β e
  obtain ⟨B, i⟩ := x
  obtain ⟨B', j⟩ := y
  obtain rfl : B = B' := this
  exact congrArg _ ((g B).injective e)

def places {N M : ℕ} (β : Fin N → Blk ι b) (h : full M β) : Blk ι b × Fin M → Fin N :=
  (exists_places h).choose

/-- The estimator for M groups of every block, used on the first groups found, and another
estimator if there are not enough groups. -/
def patched {n N M : ℕ} (T : Data ι b n M → Measure (ι → ℝ)) (T' : Drawn ι b n N → Measure (ι → ℝ))
    (d : Drawn ι b n N) : Measure (ι → ℝ) :=
  if h : full M (fun j => (d j).1) then T fun B j => (d (places _ h (B, j))).2 else T' d

theorem patched_estimator {R : Kind ι} {n N M : ℕ} {T : Data ι b n M → Measure (ι → ℝ)}
    {T' : Drawn ι b n N → Measure (ι → ℝ)} (hT : estimator R T) (hT' : drawnEstimator R T') :
    drawnEstimator R (patched T T') := by
  refine ⟨fun d => ?_, fun d e h => ?_⟩
  · unfold patched
    split_ifs
    · exact hT.1 _
    · exact hT'.1 _
  · have eβ : (fun j => (d j).1) = fun j => (e j).1 := funext fun j => (h j).1
    by_cases k : full M fun j => (d j).1
    · have k' : full M fun j => (e j).1 := eβ ▸ k
      have pe : places _ k = places _ k' := by
        have : ∀ (β β' : Fin N → Blk ι b) (e : β = β') (k : full M β) (k' : full M β'),
            places β k = places β' k' := by rintro β _ rfl _ _; rfl
        exact this _ _ eβ _ _
      rw [patched, patched, dif_pos k, dif_pos k']
      refine hT.2 _ _ fun B j => ?_
      rw [← pe]
      have := h (places _ k (B, j))
      rw [show (d (places _ k (B, j))).1 = B from (exists_places k).choose_spec.2 B j] at this
      exact this.2
    · have k' : ¬ full M fun j => (e j).1 := eβ ▸ k
      rw [patched, patched, dif_neg k, dif_neg k']
      exact hT'.2 _ _ h

theorem patched_error {w : Blk ι b → ℝ} (hw : weights w) {μ : Measure (ι → ℝ)} (hμ : isLaw μ)
    {n N M : ℕ} (T : Data ι b n M → Measure (ι → ℝ)) (T' : Drawn ι b n N → Measure (ι → ℝ)) :
    drawnError w (patched T T') μ ≤ error T μ +
      ∑ β : Fin N → Blk ι b, if full M β then 0 else ENNReal.ofReal (∏ j, w (β j)) *
        ∑ y, ENNReal.ofReal (LostSample.draws (one μ) y) * wasserstein (T' (pair β y)) μ := by
  have v0 (β : Fin N → Blk ι b) : 0 ≤ ∏ j, w (β j) := Finset.prod_nonneg fun j _ => (hw.1 _).le
  have tot : ∑ β : Fin N → Blk ι b, ENNReal.ofReal (∏ j, w (β j)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun β _ => v0 β, weights_total hw, ENNReal.ofReal_one]
  have t1 : ∑ y : Fin n → ι, ENNReal.ofReal (one μ y) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => one_nonneg hμ y, one_total hμ, ENNReal.ofReal_one]
  have good (β : Fin N → Blk ι b) (h : full M β) :
      ∑ y, ENNReal.ofReal (LostSample.draws (one μ) y) * wasserstein (patched T T' (pair β y)) μ =
        error T μ := by
    have p (y : Fin N → Fin n → ι) : patched T T' (pair β y) = T fun B j => y (places β h (B, j)) := by
      rw [patched, dif_pos (show full M fun j => (pair β y j).1 from h)]; rfl
    simp only [p, LostSample.draws, ENNReal.ofReal_prod_of_nonneg fun j _ => one_nonneg hμ _]
    have := sub_marginal t1 (exists_places h).choose_spec.1 fun z : Blk ι b × Fin M → Fin n → ι =>
      wasserstein (T fun B j => z (B, j)) μ
    refine this.trans ?_
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.curry (Blk ι b) (Fin M) (Fin n → ι))
      fun d : Data ι b n M => ENNReal.ofReal (dataChance μ d) * wasserstein (T d) μ)
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    have a : dataChance μ (Equiv.curry (Blk ι b) (Fin M) (Fin n → ι) z) = ∏ B, ∏ j, one μ (z (B, j)) := rfl
    rw [a, ENNReal.ofReal_prod_of_nonneg fun B (_ : B ∈ univ) =>
      Finset.prod_nonneg fun j (_ : j ∈ univ) => one_nonneg hμ (z (B, j)), Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun B _ =>
      (ENNReal.ofReal_prod_of_nonneg fun j _ => one_nonneg hμ (z (B, j))).symm
  rw [drawnError_eq hw hμ]
  calc _ ≤ ∑ β : Fin N → Blk ι b, (ENNReal.ofReal (∏ j, w (β j)) * error T μ +
        if full M β then 0 else ENNReal.ofReal (∏ j, w (β j)) *
          ∑ y, ENNReal.ofReal (LostSample.draws (one μ) y) * wasserstein (T' (pair β y)) μ) := by
        refine Finset.sum_le_sum fun β _ => ?_
        by_cases h : full M β
        · rw [good β h, if_pos h, add_zero]
        · rw [if_neg h]
          refine le_add_left (le_of_eq ?_)
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [patched, dif_neg (show ¬ full M fun j => (pair β y j).1 from h)]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, tot, one_mul]

/-- Few groups with a block of a set are unlikely. -/
theorem few_tail {w : Blk ι b → ℝ} (hw : weights w) (S : Finset (Blk ι b)) {p : ℝ} (p0 : 0 < p)
    (hp : p ≤ ∑ B ∈ S, w B) {N : ℕ} (hN : 1 ≤ N) :
    ∑ β : Fin N → Blk ι b with ((univ.filter fun j => β j ∈ S).card : ℝ) < N * (p/2),
      ∏ j, w (β j) ≤ 2 / (p^2 * N) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  let Z (β : Fin N → Blk ι b) : ℝ := (∑ j, -(if β j ∈ S then (1:ℝ) else 0)) / N
  have t := LostSample.tail (fun B => (hw.1 B).le) hw.2 hN Z (fun i z x y => by
      simp only [Z]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      refine div_le_div_of_nonneg_right ?_ N0.le
      rw [Finset.sum_eq_single i]
      · simp only [Function.update_self]
        split_ifs <;> norm_num
      · intro j _ hj
        simp [Function.update_of_ne hj]
      · simp) (half_pos p0)
  have mean : ∑ β : Fin N → Blk ι b, LostSample.draws w β * Z β = -∑ B ∈ S, w B := by
    simp only [Z, mul_div_assoc', Finset.mul_sum]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [LostSample.draws_one hw.2 _ fun B => -(if B ∈ S then (1:ℝ) else 0)]
    simp
    field_simp
  have Ze (β : Fin N → Blk ι b) : Z β = -((univ.filter fun j => β j ∈ S).card : ℝ) / N := by
    simp only [Z, Finset.sum_neg_distrib, Finset.sum_boole]
  rw [mean] at t
  refine le_trans ?_ (t.trans ?_)
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun β hβ => ?_) fun β _ _ =>
      LostSample.draws_nonneg (fun B => (hw.1 B).le) β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    rw [Ze, lt_div_iff₀ N0]
    nlinarith
  · have e : -2 * (N:ℝ) * (p/2)^2 = -(p^2 * N / 2) := by ring
    have x0 : 0 < p^2 * N / 2 := by positivity
    rw [e, Real.exp_neg, show 2 / (p^2 * (N:ℝ)) = (p^2 * N / 2)⁻¹ by field_simp]
    exact inv_anti₀ x0 (by linarith [Real.add_one_le_exp (p^2 * N / 2)])

end Design
end ChangingBlocks
