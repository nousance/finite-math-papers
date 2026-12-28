module

public import Review.LostFitProof.Rate

@[expose] public section

/-!
# The order of the risk and one estimator for all numbers of types
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostFit
open LostSample LostTypes LostRisk LostStable LostMove

theorem one_estimator (m : ℕ) (hm : 2 ≤ m) : ∃ C : ℕ → ℝ, ∀ (c : Fin m → Fin m) (n N : ℕ), 1 ≤ N →
    ∃ T : (Fin N → Quotient (reportSetoid (LostLabels.renamings c) n)) →
        Measure (Types (LostLabels.renamings c)), (∀ d, IsProbabilityMeasure (T d)) ∧
      ∀ h : ℕ, 1 ≤ h → LostLabels.largest c * (2*h-1) ≤ n →
        ∀ μ : Measure (Types (LostLabels.renamings c)), IsProbabilityMeasure μ ∧ LostPrinciple.atMost h μ →
          ∑ d : Fin N → Quotient (reportSetoid (LostLabels.renamings c) n),
            ENNReal.ofReal (∏ j, ∫ t, chance _ (d j).out t ∂μ) * wasserstein _ (T d) μ ≤
              ENNReal.ofReal (C h * rate (LostLabels.largest c) h n N) := by
  have ne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have pos (c : Fin m → Fin m) := largest_pos c ⟨0, by omega⟩
  obtain ⟨C₀, hC₀⟩ := empirical m hm
  have ctl (c : Fin m → Fin m) : Controlled (LostLabels.renamings c) (max C₀ 0) := by
    intro n N hn hN μ pμ
    have r0 : (0:ℝ) < √N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    have le : C₀/√N ≤ max C₀ 0/√N := div_le_div_of_nonneg_right (le_max_left _ _) r0.le
    obtain ⟨a, b⟩ := hC₀ c n N hn hN μ pμ
    refine ⟨a.trans le, fun t ht => le_trans ?_ (b t ht)⟩
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun d _ => ?_
    have p0 : 0 ≤ ∏ i, law μ n (d i) := Finset.prod_nonneg fun _ _ => report_nonneg _ _
    by_cases h : max C₀ 0/√N + t < discrepancy _ n (frequency d) (law μ n)
    · rw [ite_eq_left h, mul_one, ite_eq_left]
      · exact le_rfl
      · exact lt_of_le_of_lt (add_le_add (a.trans le) le_rfl) h
    · rw [ite_eq_right h, mul_zero]
      split_ifs
      · exact p0
      · exact le_rfl
  have H (c : Fin m → Fin m) (h : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (1 ≤ h → ∀ (n N : ℕ) (hn : 1 ≤ n),
      LostLabels.largest c * (2*h-1) ≤ n → 1 ≤ N →
      ∀ (q : (Fin N → Quotient (reportSetoid (LostLabels.renamings c) n)) →
          Fin N → Types (LostLabels.renamings c)),
        (∀ d, Fits hn (1/√n * (N:ℝ)^(1/8:ℝ)) (threshold N) (1/√N) d (q d)) →
      ∀ (μ : Measure (Types (LostLabels.renamings c))), IsProbabilityMeasure μ →
        LostPrinciple.atMost h μ →
        ∑ d : Fin N → Quotient (reportSetoid (LostLabels.renamings c) n),
          ENNReal.ofReal (∏ j, law μ n (d j)) * wasserstein _ (equal (q d)) μ ≤
            ENNReal.ofReal (C * rate (LostLabels.largest c) h n N)) := by
    by_cases hh : 1 ≤ h
    · obtain ⟨C, C0, hC⟩ := fit_rate c (pos c) hh (le_max_right _ _) (ctl c)
      exact ⟨C, C0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun k => absurd k hh⟩
  choose C C0 hC using H
  refine ⟨fun h => ∑ c, C c h, fun c n N hN => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let p : Simplex (Fin m) := ⟨Pi.single ⟨0, by omega⟩ 1, fun i => by
      by_cases h : i = ⟨0, by omega⟩
      · subst h; simp
      · simp [Pi.single_eq_of_ne h], by simp⟩
    refine ⟨fun _ => Measure.dirac (typeOf _ p), fun _ => inferInstance, fun h hh k => ?_⟩
    have := Nat.mul_pos (pos c) (by omega : 0 < 2*h-1)
    omega
  have r0 : (0:ℝ) < √N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  choose q hq using fits_exists (G := LostLabels.renamings c) (N := N) hn
    (by positivity : 0 ≤ 1/√(n:ℝ) * (N:ℝ)^(1/8:ℝ)) (threshold N) (by positivity : 0 < 1/√(N:ℝ))
  refine ⟨fun d => equal (q d), fun d => equal_prob hN _, fun h hh k μ ⟨pμ, aμ⟩ =>
    (hC c h hh n N hn k hN q hq μ pμ aμ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun c => C c h) (fun c _ => C0 c h) (Finset.mem_univ c)) ?_
  unfold rate
  split_ifs <;> positivity

theorem order (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) : ∃ a C : ℝ, 0 < a ∧ ∀ (c : Fin m → Fin m)
    (n N : ℕ), LostLabels.largest c * (2*h-1) ≤ n → 1 ≤ N →
      ENNReal.ofReal (a * rate (LostLabels.largest c) h n N) ≤ risk (LostLabels.renamings c) h n N ∧
      risk (LostLabels.renamings c) h n N ≤ ENNReal.ofReal (C * rate (LostLabels.largest c) h n N) := by
  obtain ⟨a, a0, ha⟩ := lower m h hm hh
  obtain ⟨C, hC⟩ := one_estimator m hm
  refine ⟨a, C h, a0, fun c n N hn hN => ⟨ha c n N hn hN, ?_⟩⟩
  obtain ⟨T, pT, hT⟩ := hC c n N hN
  exact iInf₂_le_of_le T pT (iSup₂_le fun μ hμ => hT h hh hn μ hμ)

end LostFit
