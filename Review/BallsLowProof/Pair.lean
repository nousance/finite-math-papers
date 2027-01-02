module

public import Review.BallsLowProof.Tails

@[expose] public section

/-! # The joint tail of two scores in an environment -/

set_option linter.unusedSectionVars false
noncomputable section
namespace BallsLow
open Finset MeasureTheory Filter Topology ProbabilityTheory
open BallsNormal (gauss Nonaffine)
open BallsGumbel (Q phi mills phi_pos)
open BallsGroup (Table Grouped W M Frequent places width log_top)
open BallsRows (tables env given)
open scoped Classical

lemma exp_one_le : Real.exp 1 ≤ 3 := by
  have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num))).2; linarith

set_option maxHeartbeats 2000000 in
/-- The joint tail of two scores with l common rows, less their conditional means. -/
theorem pair_tail {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) (V : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G), Grouped (width n) ρ →
      ∀ X₀ ∈ tables n d, Frequent h (d / n) ρ X₀ → ∀ I ∈ places ρ h, ∀ J ∈ places ρ h, ∀ t : ℝ, 0 ≤ t → t ≤ V * √(Real.log n) →
        given ρ d X₀ (fun X => √n * t < W h (d / n) f X I - M h (d / n) f ρ X₀ I ∧ √n * t < W h (d / n) f X J - M h (d / n) f ρ X₀ J) ≤
          (n : ℝ) ^ ε * Real.exp (-(t ^ 2 / (1 + BallsGumbel.rho h (d / n) f #(I ∩ J)))) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (V ^ 2)
  set τ : ℝ := min 1 (min (1 / 4) (ε / (8 * (V ^ 2 + 1)))) with hτ
  have τ0 : 0 < τ := by positivity
  obtain ⟨n₁, H⟩ := BallsSlice.conditional (η := η) (B := 1) hη zero_le_one h D hf τ0
  have w1 : Tendsto (fun n : ℕ => 2 * |V| * (Real.log n ^ 1 / (n : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa using (BallsGroup.log_pow_small 1 (s := 1 / 4) (by norm_num)).const_mul (2 * |V|)
  have w3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 4)) atTop atTop := (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 (((w1.eventually_le_const (show (0 : ℝ) < 1 by norm_num)).and (w3.eventually_ge_atTop 9)).and (log_top.eventually_ge_atTop (max 1 (4 / ε))))
  refine ⟨max (max n₁ n₂) 1, fun n d hn d1 d2 G _ ρ hρ X₀ h₀ ft I hI J hJ t t1 t2 => ?_⟩
  obtain ⟨⟨s1, s3⟩, l1'⟩ := h₂ n (by omega)
  have l1 : 1 ≤ Real.log n := (le_max_left _ _).trans l1'
  have l2 : 4 / ε ≤ Real.log n := (le_max_right _ _).trans l1'
  have nr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have nr1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have sn : 0 < √(n : ℝ) := Real.sqrt_pos.2 nr
  set L := Real.log n
  have L0 : 0 < L := by linarith
  have sL : √L ^ 2 = L := Real.sq_sqrt L0.le
  have sL1 : 1 ≤ √L := Real.one_le_sqrt.2 l1
  have tV : t ≤ |V| * √L := t2.trans (by gcongr; exact le_abs_self V)
  have tt : t ^ 2 ≤ V ^ 2 * L := by rw [← sq_abs V, ← sL, ← mul_pow]; gcongr
  obtain ⟨m, w, cov, tails⟩ := H n d (by omega) d1 d2 G ρ hρ X₀ h₀ ft ![I, J] (by intro i; fin_cases i; exacts [hI, hJ])
  have p0 : (0 : ℝ) < d / n := by have : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) d1; positivity
  have p1 : (d / n : ℝ) < 1 := by rw [div_lt_one nr]; nlinarith
  have hI2 := (mem_filter.1 hI).2.1
  have hJ2 := (mem_filter.1 hJ).2.1
  have c00 := cov 0 0
  have c01 := cov 0 1
  have c11 := cov 1 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inter_self, hI2, hJ2, BallsGumbel.rho_full p0 p1 hf] at c00 c01 c11
  set r := BallsGumbel.rho h (d / n) f #(I ∩ J) with hr
  have r0 : 0 ≤ r := BallsGumbel.rho_nonneg _
  set S := ∑ k, (w 0 k + w 1 k) ^ 2 with hS
  have Se : S = ∑ k, w 0 k * w 0 k + 2 * ∑ k, w 0 k * w 1 k + ∑ k, w 1 k * w 1 k := by
    rw [hS, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  have Sle : S ≤ 2 * (1 + r) + 4 * (τ / L) := by
    rw [Se]; linarith [(abs_le.1 c00).2, (abs_le.1 c01).2, (abs_le.1 c11).2]
  set s : ℝ := (n : ℝ) ^ (-(1 / 2) + τ) with hs
  have s0 : 0 < s := by positivity
  have sle : s ≤ 1 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [one_div, ← Real.rpow_neg nr.le]
    refine Real.rpow_le_rpow_of_exponent_le nr1 ?_
    have : τ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have T := (tails Unit (fun _ _ => 1) (fun _ i => by simp) fun _ => 2 * t).1
  simp only [Fin.sum_univ_two, forall_const, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at T
  have ch := BallsGumbel.form_chernoff (F := Fin m) (fun k => w 0 k + w 1 k) (2 * t - s) (t / (1 + r)) (by positivity)
  have ee : ∀ ξ : Fin m → ℝ, ∑ k, w 0 k * ξ k + ∑ k, w 1 k * ξ k = ∑ k, (w 0 k + w 1 k) * ξ k := fun ξ => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  simp only [ee] at T
  have expo : -(t / (1 + r) * (2 * t - s)) + (t / (1 + r)) ^ 2 * S / 2 ≤ -(t ^ 2 / (1 + r)) + (ε / 4 * L + 1) := by
    have r1 : 1 ≤ 1 + r := by linarith
    have a1 : (t / (1 + r)) ^ 2 * S / 2 ≤ t ^ 2 / (1 + r) + 2 * t ^ 2 * (τ / L) := by
      calc _ ≤ (t / (1 + r)) ^ 2 * (2 * (1 + r) + 4 * (τ / L)) / 2 := by gcongr
        _ = t ^ 2 / (1 + r) + 2 * (t / (1 + r)) ^ 2 * (τ / L) := by field_simp; ring
        _ ≤ _ := by gcongr; exact div_le_self t1 r1
    have a2 : 2 * t ^ 2 * (τ / L) ≤ ε / 4 := by
      have t3 : τ ≤ ε / (8 * (V ^ 2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      calc _ = 2 * τ * (t ^ 2 / L) := by ring
        _ ≤ 2 * τ * V ^ 2 := by gcongr; rw [div_le_iff₀ L0]; exact tt
        _ ≤ 2 * (ε / (8 * (V ^ 2 + 1))) * V ^ 2 := by gcongr
        _ = ε * V ^ 2 / (4 * (V ^ 2 + 1)) := by field_simp; ring
        _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have a3 : t / (1 + r) * s ≤ 1 := by
      calc _ ≤ t * (1 / (n : ℝ) ^ (1 / 4 : ℝ)) := by gcongr; exact div_le_self t1 r1
        _ ≤ (2 * |V| * L ^ 1) * (1 / (n : ℝ) ^ (1 / 4 : ℝ)) := by
            gcongr; rw [pow_one]
            have : √L ≤ L := by nlinarith
            have := abs_nonneg V
            nlinarith
        _ = 2 * |V| * (L ^ 1 / (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 1 := s1
    have a4 : ε / 4 ≤ ε / 4 * L := le_mul_of_one_le_right (by positivity) l1
    have a5 : t / (1 + r) * (2 * t - s) = 2 * (t ^ 2 / (1 + r)) - t / (1 + r) * s := by ring
    linarith
  have sub : BallsRows.given ρ d X₀ (fun X => √n * t < W h (d / n) f X I - M h (d / n) f ρ X₀ I ∧ √n * t < W h (d / n) f X J - M h (d / n) f ρ X₀ J) ≤
      BallsRows.given ρ d X₀ (fun X => 2 * t ≤ (W h (d / n) f X I - M h (d / n) f ρ X₀ I) / √n + (W h (d / n) f X J - M h (d / n) f ρ X₀ J) / √n) := by
    refine BallsRows.given_mono fun X hX => ?_
    obtain ⟨b1, b2⟩ := hX
    rw [← add_div, le_div_iff₀ sn]; linarith
  have e1 : (n : ℝ) ^ (ε / 4) = Real.exp (ε / 4 * L) := by rw [Real.rpow_def_of_pos nr, mul_comm]
  have main : Real.exp (-(t / (1 + r) * (2 * t - s)) + (t / (1 + r)) ^ 2 * S / 2) ≤ Real.exp (-(t ^ 2 / (1 + r))) * ((n : ℝ) ^ (ε / 4) * 3) := by
    rw [e1]
    calc _ ≤ Real.exp (-(t ^ 2 / (1 + r)) + (ε / 4 * L + 1)) := Real.exp_le_exp.2 expo
      _ = Real.exp (-(t ^ 2 / (1 + r))) * (Real.exp (ε / 4 * L) * Real.exp 1) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := by gcongr; exact exp_one_le
  have addi : 1 / (n : ℝ) ^ D ≤ Real.exp (-(t ^ 2 / (1 + r))) := by
    have : 1 / (n : ℝ) ^ D = Real.exp (-(D * L)) := by rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log nr, one_div]
    rw [this]; refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc _ ≤ t ^ 2 := div_le_self (sq_nonneg t) (by linarith)
      _ ≤ V ^ 2 * L := tt
      _ ≤ _ := by gcongr
  set E := Real.exp (-(t ^ 2 / (1 + r)))
  have E0 : 0 < E := Real.exp_pos _
  set N := (n : ℝ) ^ (ε / 4)
  have N9 : 9 ≤ N := s3
  have Ne : (n : ℝ) ^ ε = N ^ 4 := by simp only [N]; rw [← Real.rpow_natCast, ← Real.rpow_mul nr.le]; congr 1; push_cast; ring
  have τ1 : τ ≤ 1 := min_le_left _ _
  have T' : BallsRows.given ρ d X₀ (fun X => 2 * t ≤ (W h (d / n) f X I - M h (d / n) f ρ X₀ I) / √n + (W h (d / n) f X J - M h (d / n) f ρ X₀ J) / √n) ≤
      (1 + τ) * (gauss (Fin m)).real {ξ | 2 * t - s < ∑ k, (w 0 k + w 1 k) * ξ k} + 1 / (n : ℝ) ^ D := T
  calc _ ≤ _ := sub.trans T'
    _ ≤ (1 + 1) * (E * (N * 3)) + E := by
        refine add_le_add ?_ addi
        exact mul_le_mul (by linarith) (ch.trans main) (by positivity) (by norm_num)
    _ = E * (6 * N + 1) := by ring
    _ ≤ E * N ^ 4 := by
        gcongr
        have : N * N ≤ N ^ 4 := by
          have : 1 ≤ N ^ 2 := by nlinarith
          nlinarith [sq_nonneg N]
        nlinarith
    _ = _ := by rw [Ne, mul_comm]

end BallsLow
