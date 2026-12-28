module

public import Review.LostBudgetProof.Two

@[expose] public section

/-!
# Two types with all labels kept: the upper bound
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

theorem any_le_one [Nonempty ι] [MeasurableSingletonClass (Types G)] (h : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    riskAny G h T ≤ 1 :=
  (any_le_equal h T).trans ((iInf_le_of_le 1 (iInf_le_of_le 1 (iInf_le _ ⟨le_rfl, le_rfl, by omega⟩)) :
    riskEqual G h T ≤ risk G h 1 1).trans (risk_le_one G h 1 1))

theorem two_design [Nonempty ι] [MeasurableSingletonClass (Types G)] (hG : G = ⊥) {T J : ℕ}
    (hT : 6*4^J ≤ T) : riskAny G 2 T ≤ ENNReal.ofReal (5600*(Fintype.card ι + 1) * (1/2^J)) := by
  have ne : Nonempty (Types G) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨typeOf G ⟨Pi.single i₀ 1, fun i => by
      by_cases h : i = i₀
      · subst h; simp
      · simp [Pi.single_eq_of_ne h], by simp⟩⟩
  choose y t t0 t1 best using fun d : ∀ i, Quotient (reportSetoid G (sizes J i)) =>
    score_min d (by positivity : (0:ℝ) < 1/2^J)
  refine any_le (sizes J) (sizes_pos J) ((sizes_sum J).trans hT) (fun d => pair (first d) (y d) (t d))
    (fun d => pair_prob _ _ (t0 d) (t1 d)) fun μ pμ ⟨S, cS, hμ⟩ => ?_
  refine (expect_error hμ _ (Ψ := fun ω => 14 * total μ ω)
    (fun ω => mul_nonneg (by norm_num) (total_nonneg ω))
    fun ω => point_error hG cS hμ ω (t0 _) (t1 _) (best _)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [expect_mul]
  have := total_mean (J := J) hG cS hμ
  linarith

theorem upper_two (m : ℕ) (hm : 2 ≤ m) : ∃ C : ℝ, ∀ (c : Fin m → Fin m) (T : ℕ), 1 ≤ T →
    LostLabels.largest c = 1 →
      riskAny (LostLabels.renamings c) 2 T ≤ ENNReal.ofReal (C * (T:ℝ)^(-(1/2:ℝ))) := by
  have ne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine ⟨5600*(m+1)*5, fun c T hT hc => ?_⟩
  have sing := singletons (block_separates (c := c) (by omega))
  have T0 : (0:ℝ) < T := by exact_mod_cast hT
  have r0 : (0:ℝ) < √T := Real.sqrt_pos.mpr T0
  rw [← root_power]
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  rcases Nat.lt_or_ge T 6 with small | big
  · refine (any_le_one 2 hT).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : √(T:ℝ) ≤ 3 := by
      rw [show (3:ℝ) = √(3^2) from (Real.sqrt_sq (by norm_num)).symm]
      refine Real.sqrt_le_sqrt ?_
      have : (T:ℝ) ≤ 6 := by exact_mod_cast small.le
      linarith
    rw [mul_one_div, le_div_iff₀ r0]
    linarith
  · set J := Nat.log 4 (T/6) with hJ
    have h6 : 1 ≤ T/6 := Nat.div_pos big (by norm_num)
    have h1 : 4^J ≤ T/6 := Nat.pow_log_le_self 4 (by omega)
    have h2 : T/6 < 4^(J+1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h3 : 6*4^J ≤ T := by omega
    refine (two_design (trivial_group hc) h3).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Fintype.card_fin, mul_assoc _ (5:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : (T:ℝ) ≤ (5*2^J)^2 := by
      have : T ≤ 24*4^J := by
        have : 4^(J+1) = 4*4^J := by ring
        omega
      have : (T:ℝ) ≤ 24*4^J := by exact_mod_cast this
      have e : (5*(2:ℝ)^J)^2 = 25*4^J := by rw [mul_pow, ← pow_mul, mul_comm J, pow_mul]; norm_num
      rw [e]
      have : (0:ℝ) < 4^J := by positivity
      linarith
    have h5 : √(T:ℝ) ≤ 5*2^J := Real.sqrt_le_iff.mpr ⟨by positivity, h4⟩
    rw [mul_one_div, div_le_div_iff₀ (by positivity) r0]
    linarith

theorem two_types (m : ℕ) (hm : 2 ≤ m) : ∃ a C : ℝ, 0 < a ∧ ∀ (c : Fin m → Fin m) (T : ℕ), 1 ≤ T →
    LostLabels.largest c = 1 →
      ENNReal.ofReal (a * (T:ℝ)^(-(1/2:ℝ))) ≤ riskAny (LostLabels.renamings c) 2 T ∧
      riskAny (LostLabels.renamings c) 2 T ≤ ENNReal.ofReal (C * (T:ℝ)^(-(1/2:ℝ))) := by
  obtain ⟨a, a0, ha⟩ := lower_one m 2 hm (by norm_num)
  obtain ⟨C, hC⟩ := upper_two m hm
  exact ⟨a, C, a0, fun c T hT hc => ⟨ha c T hT, hC c T hT hc⟩⟩

end LostBudget
