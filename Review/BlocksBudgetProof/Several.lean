module

public import Review.BlocksBudgetProof.Repeat
public import Review.BlocksBudgetProof.Upper

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Several sizes, random blocks: the upper bound -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Budget
open Rates Fit Transfer Design

variable {ι : Type*} [Fintype ι] {b : ℕ}

theorem drawnAny_le_one [Nonempty ι] (R : Kind ι) {w : Blk ι b → ℝ} (h T : ℕ) :
    riskDrawnAny R w h T ≤ 1 := by
  refine iInf_le_of_le 0 (iInf_le_of_le Fin.elim0 (iInf_le_of_le ⟨fun i => i.elim0, by simp⟩ ?_))
  refine iInf₂_le_of_le (fun _ => Measure.dirac (nearest 0)) ⟨fun _ => dirac_law (nearest_mem _),
    fun _ _ _ => rfl⟩ (iSup₂_le fun μ hμ => ?_)
  rw [drawnErrorList, Fintype.sum_eq_single fun i => i.elim0]
  · simpa using Fit.wasserstein_le_one (dirac_law (nearest_mem _)) hμ.1
  · intro d h
    exact absurd (funext fun i => i.elim0) h

/-- An upper bound for balanced blocks gives one for random blocks. -/
theorem upper_drawn (m b h : ℕ) (hb : 2 ≤ b) (hm : b < m)
    (input : ∃ C : ℝ, ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ T : ℕ, 1 ≤ T →
      riskAny R b h T ≤ ENNReal.ofReal (C * rateAny h T)) {w : Blk (Fin m) b → ℝ} (hw : weights w) :
    ∃ C : ℝ, ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ T : ℕ, 1 ≤ T →
      riskDrawnAny R w h T ≤ ENNReal.ofReal (C * rateAny h T) := by
  have ne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have β0 : Nonempty (Blk (Fin m) b) := by
    by_contra k
    rw [not_nonempty_iff] at k
    have := hw.2
    simp at this
  obtain ⟨B1, hB1⟩ := Finite.exists_min w
  obtain ⟨K, K1, hK⟩ := served_likely hw (hw.1 B1) hB1
  obtain ⟨C, hC⟩ := input
  set D := max C 0 + 1 with hD
  have D0 : 0 < D := by positivity
  have K0 : (1:ℝ) ≤ K := by exact_mod_cast K1
  set E := 16 * (D * ((4*K : ℕ):ℝ)) + 2 * ((2*K : ℕ):ℝ) with hE
  have E0 : 0 < E := by positivity
  refine ⟨E, fun R hR T => ?_⟩
  induction T using Nat.strong_induction_on with
  | _ T ih =>
  intro hT
  have r0 := rateAny_pos (h := h) hT
  by_cases big : 2*K ≤ T
  · have t1 : 1 ≤ T/(2*K) := (Nat.one_le_div_iff (by omega)).mpr big
    have t2 : 1 ≤ T/2 := by omega
    have H := (hC R hR _ t1).trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (mul_pos D0 (rateAny_pos (h := h) t1))).mpr (mul_lt_mul_of_pos_right (by
        have := le_max_left C 0
        linarith) (rateAny_pos t1)))
    have r2 := rateAny_pos (h := h) t2
    have H' := (ih (T/2) (by omega) t2).trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (mul_pos (show 0 < E * (13/12) by positivity) r2)).mpr (mul_lt_mul_of_pos_right (by linarith) r2))
    have s := repeat_step hR hw hK (mul_pos D0 (rateAny_pos t1)).le (by positivity) H H'
    have le : K*(T/(2*K)) + T/2 ≤ T := by
      have : K*(T/(2*K)) ≤ T/2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        have := Nat.mul_div_le T (2*K)
        nlinarith
      omega
    have mono : riskDrawnAny R w h T ≤ riskDrawnAny R w h (K*(T/(2*K)) + T/2) :=
      iInf_mono fun k => iInf_mono fun l => iInf_mono' fun p => ⟨⟨p.1, p.2.trans le⟩, le_rfl⟩
    refine mono.trans (s.trans (ENNReal.ofReal_le_ofReal ?_))
    have a1 : rateAny h (T/(2*K)) ≤ ((4*K : ℕ):ℝ) * rateAny h T := by
      refine rateAny_scale t1 (Nat.div_le_self _ _) (by omega) ?_
      have := Nat.div_add_mod T (2*K)
      have := Nat.mod_lt T (show 0 < 2*K by omega)
      nlinarith
    have a2 : rateAny h (T/2) ≤ ((3 : ℕ):ℝ) * rateAny h T :=
      rateAny_scale t2 (Nat.div_le_self _ _) (by omega) (by omega)
    have b1 : D * rateAny h (T/(2*K)) ≤ D * ((4*K : ℕ):ℝ) * rateAny h T := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a1 D0.le
    have b2 : E * (13/12) * rateAny h (T/2) ≤ E * (13/12) * (((3 : ℕ):ℝ) * rateAny h T) :=
      mul_le_mul_of_nonneg_left a2 (by positivity)
    have b3 : 16 * (D * ((4*K : ℕ):ℝ)) * rateAny h T ≤ E * rateAny h T :=
      mul_le_mul_of_nonneg_right (by rw [hE]; exact le_add_of_nonneg_right (by positivity)) r0.le
    push_cast at b1 b2 b3 ⊢
    nlinarith
  · refine (drawnAny_le_one R h T).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((rateAny_small (h := h) hT (K := 2*K) (by omega)).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ r0.le
    rw [hE]
    have : 0 ≤ 16 * (D * ((4*K : ℕ):ℝ)) := by positivity
    linarith

end Budget
end ChangingBlocks
