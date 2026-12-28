module

public import Review.BlocksDesignProof.Balanced

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Independent random blocks: definitions and lower bounds -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Design
open Rates Fit Transfer

variable {ι : Type*} [Fintype ι] {b : ℕ}

abbrev Blk (ι : Type*) (b : ℕ) := {B : Finset ι // B.card = b}

/-- N groups with their blocks. -/
abbrev Drawn (ι : Type*) (b n N : ℕ) := Fin N → Blk ι b × (Fin n → ι)

/-- Positive probabilities of the blocks. -/
def weights (w : Blk ι b → ℝ) : Prop := (∀ B, 0 < w B) ∧ ∑ B, w B = 1

def drawnChance (w : Blk ι b → ℝ) (μ : Measure (ι → ℝ)) {n N : ℕ} (d : Drawn ι b n N) : ℝ :=
  ∏ j, (w (d j).1 * ∫ p, ∏ t, p ((d j).2 t) ∂μ)

def drawnEstimator (R : Kind ι) {n N : ℕ} (T : Drawn ι b n N → Measure (ι → ℝ)) : Prop :=
  (∀ d, isLaw (T d)) ∧ ∀ d e, (∀ j, (d j).1 = (e j).1 ∧ R (d j).1.1 n (d j).2 (e j).2) → T d = T e

def drawnError (w : Blk ι b → ℝ) {n N : ℕ} (T : Drawn ι b n N → Measure (ι → ℝ))
    (μ : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ∑ d, ENNReal.ofReal (drawnChance w μ d) * wasserstein (T d) μ

def pair {n N : ℕ} (β : Fin N → Blk ι b) (y : Fin N → Fin n → ι) : Drawn ι b n N :=
  fun j => (β j, y j)

/-- The mean over the blocks and then over the results. -/
theorem drawnError_eq {w : Blk ι b → ℝ} (hw : weights w) {μ : Measure (ι → ℝ)} (hμ : isLaw μ)
    {n N : ℕ} (T : Drawn ι b n N → Measure (ι → ℝ)) :
    drawnError w T μ = ∑ β : Fin N → Blk ι b, ENNReal.ofReal (∏ j, w (β j)) *
      ∑ y, ENNReal.ofReal (LostSample.draws (one μ) y) * wasserstein (T (pair β y)) μ := by
  rw [drawnError, ← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Blk ι b)
    (fun _ => Fin n → ι)).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => (hw.1 _).le)]
  congr 2
  exact Finset.prod_mul_distrib

theorem weights_total {w : Blk ι b → ℝ} (hw : weights w) (N : ℕ) :
    ∑ β : Fin N → Blk ι b, ∏ j, w (β j) = 1 :=
  LostSample.draws_total hw.2 N

theorem sum_app {J X : Type*} [Fintype J] [MeasurableSpace X] (v : J → ℝ) (ρ : J → Measure X)
    (A : Set X) : (∑ j, ENNReal.ofReal (v j) • ρ j) A = ∑ j, ENNReal.ofReal (v j) * ρ j A := by
  simp [Measure.finsetSum_apply]

/-- A mean of laws is at most as far from μ as the laws are on average. -/
theorem wasserstein_mean {J : Type*} [Fintype J] {v : J → ℝ} (v0 : ∀ j, 0 ≤ v j) (v1 : ∑ j, v j = 1)
    {τ : J → Measure (ι → ℝ)} (hτ : ∀ j, isLaw (τ j)) {μ : Measure (ι → ℝ)} (hμ : isLaw μ) :
    isLaw (∑ j, ENNReal.ofReal (v j) • τ j) ∧
      wasserstein (∑ j, ENNReal.ofReal (v j) • τ j) μ ≤
        ∑ j, ENNReal.ofReal (v j) * wasserstein (τ j) μ := by
  have tot : ∑ j, ENNReal.ofReal (v j) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => v0 j, v1, ENNReal.ofReal_one]
  constructor
  · refine ⟨⟨?_⟩, ?_⟩
    · rw [sum_app]
      have this (j : J) : τ j Set.univ = 1 := (hτ j).1.measure_univ
      simp only [this, mul_one, tot]
    · rw [ae_iff, sum_app]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ae_iff.mp (hτ j).2, mul_zero]
  · refine ENNReal.le_of_forall_pos_le_add fun ε ε0 _ => ?_
    have ch (j) : ∃ π : Measure ((ι → ℝ) × (ι → ℝ)), (π.map Prod.fst = τ j ∧ π.map Prod.snd = μ) ∧
        ∫⁻ z, edist z.1 z.2 ∂π ≤ wasserstein (τ j) μ + ε := by
      have top : wasserstein (τ j) μ ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (Fit.wasserstein_le_one (hτ j) hμ)
      have : wasserstein (τ j) μ < wasserstein (τ j) μ + ε :=
        ENNReal.lt_add_right top (by exact_mod_cast ε0.ne')
      obtain ⟨π, h⟩ := iInf_lt_iff.mp this
      obtain ⟨hπ, h⟩ := iInf_lt_iff.mp h
      exact ⟨π, hπ, h.le⟩
    choose π hπ cost using ch
    refine (iInf₂_le (∑ j, ENNReal.ofReal (v j) • π j) ⟨?_, ?_⟩).trans ?_
    · rw [lintegral_finsetSum_measure]
      simp only [lintegral_smul_measure, smul_eq_mul]
      calc _ ≤ ∑ j, ENNReal.ofReal (v j) * (wasserstein (τ j) μ + ε) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_right (cost j) _
        _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib]
            rw [← Finset.sum_mul, tot, one_mul]
    · ext A hA
      rw [Measure.map_apply measurable_fst hA, sum_app, sum_app]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (hπ j).1, Measure.map_apply measurable_fst hA]
    · ext A hA
      rw [Measure.map_apply measurable_snd hA, sum_app]
      have this (j : J) : π j (Prod.snd ⁻¹' A) = μ A := by
        rw [← (hπ j).2, Measure.map_apply measurable_snd hA]
      simp only [this]
      rw [← Finset.sum_mul, tot, one_mul]

/-- Lower bound from groups with all labels. -/
theorem drawn_lower (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) : ∃ a : ℝ, 0 < a ∧ ∀ (R : Kind (Fin m)),
    (∀ (B : Finset (Fin m)) (n : ℕ) (x y : Fin n → Fin m), kept B n x y → R B n x y) →
    ∀ (b : ℕ) (w : Blk (Fin m) b → ℝ), weights w → ∀ n N : ℕ, 2*h-1 ≤ n → 1 ≤ N →
      ∀ T : Drawn (Fin m) b n N → Measure (Fin m → ℝ), drawnEstimator R T →
        ∃ μ, isLaw μ ∧ atMost h μ ∧
          ENNReal.ofReal (a * LostRisk.rate 1 h n N) ≤ drawnError w T μ := by
  obtain ⟨a, a0, ha⟩ := lower_any m h hm hh
  refine ⟨a, a0, fun R hR b w hw n N hn hN T hT => ?_⟩
  let U : Blk (Fin m) m := ⟨univ, by simp⟩
  let M (y : Fin N → Fin n → Fin m) : Measure (Fin m → ℝ) :=
    ∑ β : Fin N → Blk (Fin m) b, ENNReal.ofReal (∏ j, w (β j)) • T (pair β y)
  have v0 (β : Fin N → Blk (Fin m) b) : 0 ≤ ∏ j, w (β j) := Finset.prod_nonneg fun j _ => (hw.1 _).le
  have mean (y) {μ : Measure (Fin m → ℝ)} (hμ : isLaw μ) :=
    wasserstein_mean v0 (weights_total hw N) (fun β => hT.1 (pair β y)) hμ
  obtain ⟨μ, lμ, aμ, l⟩ := ha kept (fun _ _ _ _ h => h) m n N le_rfl hn hN (fun d => M (d U))
    ⟨fun d => (mean (d U) (hT.1 (pair (fun _ => (Classical.choice (by
        by_contra k
        rw [not_nonempty_iff] at k
        have := hw.2
        simp at this))) (d U)))).1, fun d e h => by
      refine Finset.sum_congr rfl fun β _ => ?_
      congr 1
      exact hT.2 _ _ fun j => ⟨rfl, hR _ _ _ _ (h U j)⟩⟩
  refine ⟨μ, lμ, aμ, ?_⟩
  rw [Nat.choose_self, one_mul] at l
  refine l.trans ?_
  rw [error, data_one lμ U fun y => wasserstein (M y) μ, drawnError_eq hw lμ]
  calc _ ≤ ∑ y, ENNReal.ofReal (LostSample.draws (one μ) y) *
        ∑ β : Fin N → Blk (Fin m) b, ENNReal.ofReal (∏ j, w (β j)) * wasserstein (T (pair β y)) μ :=
        Finset.sum_le_sum fun y _ => mul_le_mul_right (mean y lμ).2 _
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun y _ => by ring

/-- Probability that both slots are in the block. -/
def hidden (w : Blk ι b → ℝ) (i j : ι) : ℝ := ∑ B with i ∈ B.1 ∧ j ∈ B.1, w B

theorem unit_law (i : ι) : isLaw (Measure.dirac (Pi.single i 1 : ι → ℝ)) := by
  refine ⟨inferInstance, ae_dirac_iff (by
    rw [← Rates.vec_range]; exact Rates.vec_embedding.measurableSet_range) |>.mpr ?_⟩
  refine ⟨fun k => ?_, by simp⟩
  by_cases h : k = i
  · subst h; simp
  · simp [h]

theorem unit_one (i : ι) {n : ℕ} : one (Measure.dirac (Pi.single i 1 : ι → ℝ)) (fun _ : Fin n => i) = 1 := by
  rw [one, integral_dirac]; simp

theorem lost_swap {B : Finset ι} {i k : ι} (hi : i ∈ B) (hk : k ∈ B) (n : ℕ) :
    lost B n (fun _ => i) (fun _ => k) := by
  refine ⟨Equiv.swap i k, fun l hl => Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hl hi)
    (by rintro rfl; exact hl hk), fun l => ?_⟩
  unfold count
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have := congrArg (Equiv.swap i k) h
    simpa using this
  · rintro rfl; simp

/-- Two pure types on slots that are hidden together in every group. -/
theorem hidden_lower {w : Blk ι b → ℝ} (hw : weights w) {R : Kind ι} (hR : R = lost ∨ R = pooled)
    {i k : ι} (ne : i ≠ k) {n N : ℕ} {T : Drawn ι b n N → Measure (ι → ℝ)}
    (hT : drawnEstimator R T) : ENNReal.ofReal (hidden w i k ^ N) ≤
      drawnError w T (Measure.dirac (Pi.single i 1)) + drawnError w T (Measure.dirac (Pi.single k 1)) := by
  have v0 (β : Fin N → Blk ι b) : 0 ≤ ∏ j, w (β j) := Finset.prod_nonneg fun j _ => (hw.1 _).le
  set S := univ.filter fun B : Blk ι b => i ∈ B.1 ∧ k ∈ B.1 with hS
  have part (l : ι) : ∑ β ∈ Fintype.piFinset fun _ : Fin N => S, ENNReal.ofReal (∏ j, w (β j)) *
      wasserstein (T (pair β fun _ _ => l)) (Measure.dirac (Pi.single l 1)) ≤
        drawnError w T (Measure.dirac (Pi.single l 1)) := by
    rw [drawnError_eq hw (unit_law l)]
    refine (Finset.sum_le_sum fun β _ => mul_le_mul_right ?_ _).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun y : Fin N → Fin n → ι =>
      ENNReal.ofReal (LostSample.draws (one (Measure.dirac (Pi.single l 1))) y) *
        wasserstein (T (pair β y)) (Measure.dirac (Pi.single l 1))) (fun _ _ => zero_le)
        (mem_univ fun _ _ => l))
    have : LostSample.draws (one (Measure.dirac (Pi.single l 1 : ι → ℝ)))
        (fun (_ : Fin N) (_ : Fin n) => l) = 1 := by
      simp [LostSample.draws, unit_one]
    rw [this, ENNReal.ofReal_one, one_mul]
  refine le_trans ?_ (add_le_add (part i) (part k))
  rw [← Finset.sum_add_distrib]
  have pw : hidden w i k ^ N = ∑ β ∈ Fintype.piFinset fun _ : Fin N => S, ∏ j, w (β j) := by
    rw [Finset.sum_prod_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
  rw [pw, ENNReal.ofReal_sum_of_nonneg fun β _ => v0 β]
  refine Finset.sum_le_sum fun β hβ => ?_
  rw [← mul_add]
  refine le_mul_of_one_le_right zero_le ?_
  have same : T (pair β fun _ _ => i) = T (pair β fun _ _ => k) := hT.2 _ _ fun j => by
    have m := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hβ j)).2
    have l := lost_swap m.1 m.2 n
    refine ⟨rfl, ?_⟩
    rcases hR with rfl | rfl
    · exact l
    · exact pooled_of_lost l
  rw [← same]
  set τ := T (pair β fun _ _ => i)
  have lτ : isLaw τ := hT.1 _
  have ev : ∀ x y : ι → ℝ, |x i - y i| ≤ dist x y := fun x y => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist x y i
  have n1 := near_of_wasserstein lτ (unit_law i) (fun x => x i) ev
  have n2 := near_of_wasserstein lτ (unit_law k) (fun x => x i) ev
  rw [integral_dirac] at n1 n2
  have f1 : wasserstein τ (Measure.dirac (Pi.single i 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Fit.wasserstein_le_one lτ (unit_law i))
  have f2 : wasserstein τ (Measure.dirac (Pi.single k 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Fit.wasserstein_le_one lτ (unit_law k))
  rw [← ENNReal.ofReal_toReal f1, ← ENNReal.ofReal_toReal f2,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne ne, sub_zero] at n1 n2
  have := neg_abs_le (∫ x : ι → ℝ, x i ∂τ - 1)
  have := le_abs_self (∫ x : ι → ℝ, x i ∂τ)
  linarith

end Design
end ChangingBlocks
