module

public import Review.BlocksBudgetProof.Lower
public import Review.BlocksBudgetProof.Fitted

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Several sizes, balanced blocks: the upper bound from one with all labels -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Budget
open Rates Fit Transfer Design

/-- A bound of the labelled risk gives a design and an estimator. -/
theorem fit_of_risk {q h T : ℕ} {r : ℝ} (hr : LostBudget.riskAny (G0 (Fin q)) h T < ENNReal.ofReal r) :
    ∃ (k : ℕ) (l : Fin k → ℕ), (∀ i, 1 ≤ l i) ∧ ∑ i, l i ≤ T ∧ ListFit (Fin q) l h r := by
  obtain ⟨k, hr⟩ := iInf_lt_iff.mp hr
  obtain ⟨l, hr⟩ := iInf_lt_iff.mp hr
  obtain ⟨⟨l1, lT⟩, hr⟩ := iInf_lt_iff.mp hr
  obtain ⟨T', hr⟩ := iInf_lt_iff.mp hr
  obtain ⟨pT, hr⟩ := iInf_lt_iff.mp hr
  refine ⟨k, l, l1, lT, fun d => (T' fun i => Quotient.mk (LostTypes.reportSetoid (G0 (Fin q)) (l i)) (d i)).map vec,
    fun d => ?_, fun d e h => ?_, fun μ lμ aμ => ?_⟩
  · have := pT fun i => Quotient.mk (LostTypes.reportSetoid (G0 (Fin q)) (l i)) (d i)
    exact up_law _
  · have : (fun i => Quotient.mk (LostTypes.reportSetoid (G0 (Fin q)) (l i)) (d i)) =
        fun i => Quotient.mk (LostTypes.reportSetoid (G0 (Fin q)) (l i)) (e i) :=
      funext fun i => Quotient.sound ((alike_iff _ _).mpr (h i))
    simp only [this]
  · obtain ⟨μ', pμ, rfl⟩ := exists_down lμ
    have s := (le_iSup₂_of_le μ' ⟨pμ, down_atMost aμ⟩ le_rfl).trans hr.le
    have key := fiber_list (J := Fin k)
      (fun i (x : Fin (l i) → Fin q) => Quotient.mk (LostTypes.reportSetoid (G0 (Fin q)) (l i)) x)
      (fun i => one_nonneg lμ) fun d => LostTypes.wasserstein (G0 (Fin q)) (T' d) μ'
    simp only [chance_class] at key
    calc _ = ∑ y : ∀ i, Fin (l i) → Fin q, ENNReal.ofReal (∏ i, one (μ'.map vec) (y i)) *
          LostTypes.wasserstein (G0 (Fin q))
            (T' fun i => Quotient.mk (LostTypes.reportSetoid (G0 (Fin q)) (l i)) (y i)) μ' :=
          Finset.sum_congr rfl fun y _ => by rw [wasserstein_eq]
      _ ≤ _ := key.trans_le s

theorem rateAny_scale {h T T' K : ℕ} (hT' : 1 ≤ T') (hT : T' ≤ T) (hK : 1 ≤ K) (l : T ≤ K * T') :
    rateAny h T' ≤ K * rateAny h T := by
  have T1 : (1:ℝ) ≤ T' := by exact_mod_cast hT'
  have T2 : (T':ℝ) ≤ T := by exact_mod_cast hT
  have K1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have lR : (T:ℝ) ≤ K * T' := by exact_mod_cast l
  unfold rateAny
  split_ifs
  · have := rateEqual_scale (h := 1) le_rfl (hT'.trans hT) hK l
    simpa [rateEqual] using this
  · have g0 : 0 ≤ Real.log (2*T) := Real.log_nonneg (by linarith)
    have : Real.log (2*T')/T' ≤ (K:ℝ)^2 * (Real.log (2*T)/T) := by
      have a : Real.log (2*T') ≤ Real.log (2*T) := Real.log_le_log (by linarith) (by linarith)
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
      calc Real.log (2*T') * T ≤ Real.log (2*T) * (K * (K*T')) :=
            mul_le_mul a (lR.trans (le_mul_of_one_le_left (by positivity) K1)) (by linarith) g0
        _ = _ := by ring
    calc _ ≤ √((K:ℝ)^2 * (Real.log (2*T)/T)) := Real.sqrt_le_sqrt this
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]

theorem rateAny_small {h T K : ℕ} (hT : 1 ≤ T) (hK : T ≤ K) : 1 ≤ 2 * K * rateAny h T := by
  have T1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have k : (T:ℝ) ≤ K := by exact_mod_cast hK
  have low : 1/(2*(T:ℝ)) ≤ rateAny h T := by
    unfold rateAny
    split_ifs
    · calc 1/(2*(T:ℝ)) ≤ (T:ℝ)^(-(1:ℝ)) := by
            rw [Real.rpow_neg_one, ← one_div]
            exact one_div_le_one_div_of_le (by linarith) (by linarith)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le T1 (by norm_num)
    · refine Real.le_sqrt_of_sq_le ?_
      have l2 : (1/4:ℝ) ≤ Real.log (2*T) := by
        have := Real.log_two_gt_d9
        have := Real.log_le_log (by norm_num) (by linarith : (2:ℝ) ≤ 2*T)
        linarith
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right l2 (by positivity : (0:ℝ) ≤ (2*(T:ℝ))^2)]
  calc (1:ℝ) = 2*T * (1/(2*(T:ℝ))) := by field_simp
    _ ≤ 2*K * rateAny h T := mul_le_mul (by linarith) low (by positivity) (by positivity)

variable {ι : Type*} [Fintype ι]

theorem any_le_one [Nonempty ι] (R : Kind ι) (b h T : ℕ) : riskAny R b h T ≤ 1 := by
  refine iInf_le_of_le 0 (iInf_le_of_le Fin.elim0 (iInf_le_of_le ⟨fun i => i.elim0, by simp⟩ ?_))
  refine iInf₂_le_of_le (fun _ => Measure.dirac (nearest 0)) ⟨fun _ => dirac_law (nearest_mem _),
    fun _ _ _ => rfl⟩ (iSup₂_le fun μ hμ => ?_)
  rw [errorList, Fintype.sum_eq_single fun _ i => i.elim0]
  · simpa using Fit.wasserstein_le_one (dirac_law (nearest_mem _)) hμ.1
  · intro d h
    exact absurd (funext fun B => funext fun i => i.elim0) h

theorem fitted_fin [Nonempty ι] {b : ℕ} (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) {h : ℕ} (hh : 1 ≤ h)
    (hF : 2*h < bound (Fintype.card ι) b) : ∃ A : ℝ, 0 ≤ A ∧ ∀ R : Kind ι, R = lost ∨ R = pooled →
      ∀ {k : ℕ} (l : Fin k → ℕ) (r : ℝ), 0 < r → ListFit (Fin (Fintype.card ι - b + 1)) l h r →
          riskList R b h l ≤ ENNReal.ofReal (A * r) := by
  obtain ⟨A, A0, hA⟩ := fitted hb hm hh hF
  refine ⟨A, A0, fun R hR k l r r0 fit => hA R hR l r r0 fun B => ?_⟩
  have cκ : Fintype.card (Option {i // i ∉ B.1}) = Fintype.card ι - b + 1 := by
    rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe, B.2]
  exact fit_rename (Fintype.equivFinOfCardEq cκ) fit

/-- An upper bound for all designs with all labels on m-b+1 slots gives one for balanced blocks. -/
theorem upper_balanced (m b h : ℕ) (hb : 2 ≤ b) (hm : b < m) (h0 : 1 ≤ h) (hh : 2*h < bound m b)
    (input : ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
      LostBudget.riskAny (G0 (Fin (m-b+1))) h T ≤ ENNReal.ofReal (C * rateAny h T)) :
    ∃ C : ℝ, ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ T : ℕ, 1 ≤ T →
      riskAny R b h T ≤ ENNReal.ofReal (C * rateAny h T) := by
  have ne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C, hC⟩ := input
  obtain ⟨A, A0, hA⟩ := fitted_fin (ι := Fin m) hb (by simpa using hm.le) h0 (by rwa [Fintype.card_fin])
  set M := m.choose b with hM
  have M0 : 0 < M := Nat.choose_pos hm.le
  set D := max C 0 + 1 with hD
  have D0 : 0 < D := by positivity
  refine ⟨A * (D * ((2*M : ℕ):ℝ)) + 2 * (M:ℝ), fun R hR T hT => ?_⟩
  have r0 := rateAny_pos (h := h) hT
  by_cases big : M ≤ T
  · have t1 : 1 ≤ T/M := (Nat.one_le_div_iff M0).mpr big
    have r1 := rateAny_pos (h := h) t1
    obtain ⟨k, l, l1, lT, fit⟩ := fit_of_risk (r := D * rateAny h (T/M))
      ((hC (T/M) t1).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by
        refine mul_lt_mul_of_pos_right ?_ r1
        have := le_max_left C 0
        linarith)))
    have f := hA R hR l (D * rateAny h (T/M)) (mul_pos D0 r1) (by rwa [Fintype.card_fin])
    refine le_trans (iInf_le_of_le k (iInf_le_of_le l (iInf_le_of_le ⟨l1, ?_⟩ le_rfl))) (f.trans ?_)
    · rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_left _ lT).trans (Nat.mul_div_le T M)
    · refine ENNReal.ofReal_le_ofReal ?_
      have sc : rateAny h (T/M) ≤ ((2*M : ℕ):ℝ) * rateAny h T := by
        refine rateAny_scale t1 (Nat.div_le_self _ _) (by omega) ?_
        have := Nat.div_add_mod T M
        have := Nat.mod_lt T M0
        nlinarith
      calc A * (D * rateAny h (T/M)) ≤ A * (D * (((2*M : ℕ):ℝ) * rateAny h T)) := by gcongr
        _ ≤ _ := by
            have : 0 ≤ 2 * (M:ℝ) * rateAny h T := by positivity
            linarith
  · refine (any_le_one R b h T).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((rateAny_small (h := h) hT (K := M) (by omega)).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ r0.le
    have : 0 ≤ A * (D * ((2*M : ℕ):ℝ)) := by positivity
    linarith

end Budget
end ChangingBlocks
