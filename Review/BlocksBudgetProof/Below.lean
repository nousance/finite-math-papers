module

public import Review.BlocksDesignProof.Main

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Lower bounds for every size, and trivial bounds -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Budget
open Rates Fit Transfer Design

/-- A lower bound for the risk with all labels is one for N groups of every block. -/
theorem from_labels {m h b n N : ℕ} (hm : 2 ≤ m) {v : ℝ} (v0 : 0 < v)
    (l1 : ENNReal.ofReal v ≤ LostRisk.risk (G0 (Fin m)) h n (m.choose b * N)) {R : Kind (Fin m)}
    (hR : ∀ (B : Finset (Fin m)) (n : ℕ) (x y : Fin n → Fin m), kept B n x y → R B n x y)
    {T : Data (Fin m) b n N → Measure (Fin m → ℝ)} (hT : estimator R T) :
    ∃ μ, isLaw μ ∧ atMost h μ ∧ ENNReal.ofReal (v/2) ≤ error T μ := by
  set M := m.choose b * N with hM
  have cM : Fintype.card ({B : Finset (Fin m) // B.card = b} × Fin N) = Fintype.card (Fin M) := by
    simp [hM]
  let e := Fintype.equivOfCardEq cM
  have down := fun d => (exists_down (hT.1 d))
  choose T' pT eT using down
  let S (d : Fin M → Quotient (LostTypes.reportSetoid (G0 (Fin m)) n)) :
      Measure (LostTypes.Types (G0 (Fin m))) := T' fun B j => (d (e (B, j))).out
  have lt : ENNReal.ofReal (v/2) < ENNReal.ofReal v :=
    (ENNReal.ofReal_lt_ofReal_iff v0).mpr (by linarith)
  have l2 := lt.trans_le (l1.trans (iInf₂_le S fun d => pT _))
  rw [lt_iSup_iff] at l2
  obtain ⟨μ', l2⟩ := l2
  rw [lt_iSup_iff] at l2
  obtain ⟨⟨pμ, aμ⟩, l2⟩ := l2
  refine ⟨μ'.map vec, up_law μ', up_atMost aμ, l2.le.trans (le_of_eq ?_)⟩
  have hμ := up_law μ'
  have key := fiber_sum (J := Fin M) (fun x => Quotient.mk (LostTypes.reportSetoid (G0 (Fin m)) n) x)
    (one_nonneg hμ) fun d => LostTypes.wasserstein (G0 (Fin m)) (S d) μ'
  simp only [chance_class] at key
  refine key.symm.trans ?_
  rw [error, data_sum e]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  · congr 1
    rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
    rfl
  · rw [← wasserstein_eq, eT]
    congr 1
    refine hT.2 _ _ fun B j => hR _ _ _ _ fun i => ?_
    exact (alike_iff _ _).mp (Quotient.mk_out (s := LostTypes.reportSetoid (G0 (Fin m)) n) (y (e (B, j)))) i

/-- The same for random blocks. -/
theorem drawn_from_labels {m h b n N : ℕ} (hm : 2 ≤ m) {v : ℝ} (v0 : 0 < v)
    (l1 : ENNReal.ofReal v ≤ LostRisk.risk (G0 (Fin m)) h n N) {R : Kind (Fin m)}
    (hR : ∀ (B : Finset (Fin m)) (n : ℕ) (x y : Fin n → Fin m), kept B n x y → R B n x y)
    {w : Blk (Fin m) b → ℝ} (hw : weights w)
    {T : Drawn (Fin m) b n N → Measure (Fin m → ℝ)} (hT : drawnEstimator R T) :
    ∃ μ, isLaw μ ∧ atMost h μ ∧ ENNReal.ofReal (v/2) ≤ drawnError w T μ := by
  let U : Blk (Fin m) m := ⟨univ, by simp⟩
  let M (y : Fin N → Fin n → Fin m) : Measure (Fin m → ℝ) :=
    ∑ β : Fin N → Blk (Fin m) b, ENNReal.ofReal (∏ j, w (β j)) • T (pair β y)
  have v0' (β : Fin N → Blk (Fin m) b) : 0 ≤ ∏ j, w (β j) := Finset.prod_nonneg fun j _ => (hw.1 _).le
  have mean (y) {μ : Measure (Fin m → ℝ)} (hμ : isLaw μ) :=
    wasserstein_mean v0' (weights_total hw N) (fun β => hT.1 (pair β y)) hμ
  obtain ⟨μ, lμ, aμ, l⟩ := from_labels (b := m) hm v0 (by rwa [Nat.choose_self, one_mul])
    (R := kept) (fun _ _ _ _ h => h) (T := fun d => M (d U))
    ⟨fun d => (mean (d U) (hT.1 (pair (fun _ => (Classical.choice (by
        by_contra k
        rw [not_nonempty_iff] at k
        have := hw.2
        simp at this))) (d U)))).1, fun d e h => by
      refine Finset.sum_congr rfl fun β _ => ?_
      congr 1
      exact hT.2 _ _ fun j => ⟨rfl, hR _ _ _ _ (h U j)⟩⟩
  refine ⟨μ, lμ, aμ, l.trans ?_⟩
  rw [error, data_one lμ U fun y => wasserstein (M y) μ, drawnError_eq hw lμ]
  calc _ ≤ ∑ y, ENNReal.ofReal (LostSample.draws (one μ) y) *
        ∑ β : Fin N → Blk (Fin m) b, ENNReal.ofReal (∏ j, w (β j)) * wasserstein (T (pair β y)) μ :=
        Finset.sum_le_sum fun y _ => mul_le_mul_right (mean y lμ).2 _
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun y _ => by ring

variable {ι : Type*} [Fintype ι] {b : ℕ}

/-- Without data one of two pure types is far from the estimate. -/
theorem no_data {i k : ι} (ne : i ≠ k) {τ : Measure (ι → ℝ)} (lτ : isLaw τ) :
    ∃ μ, isLaw μ ∧ atMost 1 μ ∧ ENNReal.ofReal (1/2) ≤ wasserstein τ μ := by
  have ev : ∀ x y : ι → ℝ, |x i - y i| ≤ dist x y := fun x y => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist x y i
  have n1 := near_of_wasserstein lτ (unit_law i) (fun x => x i) ev
  have n2 := near_of_wasserstein lτ (unit_law k) (fun x => x i) ev
  rw [integral_dirac] at n1 n2
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne ne, sub_zero] at n1 n2
  have a1 := neg_abs_le (∫ x : ι → ℝ, x i ∂τ - 1)
  have a2 := le_abs_self (∫ x : ι → ℝ, x i ∂τ)
  by_cases c : 1/2 ≤ (wasserstein τ (Measure.dirac (Pi.single i 1))).toReal
  · refine ⟨_, unit_law i, unit_most i, ?_⟩
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      (Fit.wasserstein_le_one lτ (unit_law i)))).mpr c
  · refine ⟨_, unit_law k, unit_most k, ?_⟩
    refine (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      (Fit.wasserstein_le_one lτ (unit_law k)))).mpr ?_
    push Not at c
    linarith

theorem error_le_one {R : Kind ι} {n N : ℕ} {T : Data ι b n N → Measure (ι → ℝ)} (hT : estimator R T)
    {μ : Measure (ι → ℝ)} (hμ : isLaw μ) : error T μ ≤ 1 := by
  have tot : ∑ d : Data ι b n N, ENNReal.ofReal (dataChance μ d) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun d _ => dataChance_nonneg hμ d, data_total hμ, ENNReal.ofReal_one]
  rw [← tot]
  exact Finset.sum_le_sum fun d _ => mul_le_of_le_one_right zero_le (Fit.wasserstein_le_one (hT.1 d) hμ)

theorem error_no_groups {n : ℕ} (T : Data ι b n 0 → Measure (ι → ℝ)) (μ : Measure (ι → ℝ)) :
    error T μ = wasserstein (T fun _ j => j.elim0) μ := by
  rw [error, Fintype.sum_eq_single fun _ j => j.elim0]
  · simp [dataChance]
  · intro d h
    exact absurd (funext fun B => funext fun j => j.elim0) h

theorem drawnError_no_groups {n : ℕ} (w : Blk ι b → ℝ) (T : Drawn ι b n 0 → Measure (ι → ℝ))
    (μ : Measure (ι → ℝ)) : drawnError w T μ = wasserstein (T fun j => j.elim0) μ := by
  rw [drawnError, Fintype.sum_eq_single fun j => j.elim0]
  · simp [drawnChance]
  · intro d h
    exact absurd (funext fun j => j.elim0) h

theorem risk_no_groups (R : Kind ι) [Nonempty ι] (h : ℕ) : risk R b h 0 0 ≤ 1 := by
  refine iInf₂_le_of_le (fun _ => Measure.dirac (nearest 0)) ⟨fun _ => dirac_law (nearest_mem _),
    fun _ _ _ => rfl⟩ (iSup₂_le fun μ hμ => ?_)
  rw [error_no_groups]
  exact Fit.wasserstein_le_one (dirac_law (nearest_mem _)) hμ.1

theorem riskDrawn_no_groups (R : Kind ι) [Nonempty ι] (w : Blk ι b → ℝ) (h : ℕ) :
    riskDrawn R w h 0 0 ≤ 1 := by
  refine iInf₂_le_of_le (fun _ => Measure.dirac (nearest 0)) ⟨fun _ => dirac_law (nearest_mem _),
    fun _ _ _ => rfl⟩ (iSup₂_le fun μ hμ => ?_)
  rw [drawnError_no_groups]
  exact Fit.wasserstein_le_one (dirac_law (nearest_mem _)) hμ.1

end Budget
end ChangingBlocks
