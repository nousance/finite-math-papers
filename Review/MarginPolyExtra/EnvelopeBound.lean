module

public import Review.MarginPolyExtra.Slope

@[expose] public section

/-! # Majorizing the normalized envelope including its additive error -/

noncomputable section
namespace MarginPoly.Sharp
open Finset MarginCost MarginGood MeasureTheory
open scoped Real Classical

variable {n d : ℕ} {η p : ℝ}

def decay (p : ℝ) (y : Fin n → T) :=
  Real.exp (-(slope p n * (n - ‖MarginCost.total y‖)))

@[fun_prop] lemma continuous_decay (p : ℝ) : Continuous (decay (n := n) p) := by
  unfold decay; fun_prop

lemma mass_inv (hn : 1000 ≤ n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (hd : (d : ℝ) = p * n) (big : 8 ≤ η * n) : 1 / (n : ℝ) ≤ mass p n d := by
  have n0 : 0 < n := by omega
  have n1 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have nr : (0 : ℝ) < n := by linarith
  have h := mass_width n0 hη p1 p2 hd
  have a : 2 / η / (n : ℝ) ≤ 1 / 2 := by rw [div_div, div_le_iff₀ (by positivity)]; linarith
  have e : Real.exp (2 / η / n) ≤ 2 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith : 2 / η / (n : ℝ) < 1)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have m0 := mass_pos hη p1 p2 hd
  have w0 := width_pos hη p1 p2 n0
  have w : width p n ≤ (n : ℝ) / 2 := (width_le p n).trans (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩)
  have i : 2 / (n : ℝ) ≤ (width p n)⁻¹ := by rw [← one_div, div_le_div_iff₀ nr w0]; linarith
  rw [show 2 / (n : ℝ) = 2 * (1 / n) by ring] at i
  linarith [mul_le_mul_of_nonneg_right e m0.le]

lemma J_le_one {u : ℝ} (hu : 0 ≤ u) : J u ≤ 1 := by
  calc _ ≤ ∫ _ : T, (1 : ℝ) := by
          apply integral_mono (integrable_of_continuous (by fun_prop)) (integrable_const _)
          intro x
          exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hu (sub_nonneg.2 (e_re_le x))))
    _ = _ := by simp

theorem psi_bound (hn : 1000 ≤ n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (hd : (d : ℝ) = p * n) (big : 40 * Real.log n ≤ η * n) (y : Fin n → T) :
    Psi p y ≤ Real.exp (cost η / n) * decay p y * mass p n d + ((n : ℝ) ^ 10)⁻¹ := by
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have m0 := mass_pos hη p1 p2 hd
  have v := variance_lower hη p1 p2
  have v0 : 0 < p * (1 - p) := lt_of_lt_of_le (by positivity) v
  let a := ‖MarginCost.total y‖
  have a0 : 0 ≤ a := norm_nonneg _
  have a2 : a ≤ n := total_norm_le y
  refine (radial p y).trans ?_
  by_cases near : (n : ℝ) / 2 ≤ a
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left (J_radial n0 hη p1 p2 hd near a2)
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    unfold decay slope
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    unfold a
    congr 2; ring
  · have deficit : (n : ℝ) / 2 ≤ n - a := by linarith
    have h : 10 * Real.log n ≤ p * (1 - p) * (n - a) := by
      linarith [mul_le_mul v deficit (by positivity) v0.le]
    have dec : 0 < decay p y := Real.exp_pos _
    refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (J_le_one (mul_nonneg v0.le a0))).trans ?_
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_inv, Real.log_pow]
    push_cast; exact neg_le_neg h

lemma envelope_pos (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (hd : (d : ℝ) = p * n) (y : Fin n → T) : 0 ≤ envelope p d y :=
  div_nonneg (add_nonneg (Psi_nonneg _ _) (by positivity)) (mass_pos hη p1 p2 hd).le

theorem envelope_bound (hn : 1000 ≤ n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (hd : (d : ℝ) = p * n) (big : 8 ≤ η * n) (lg : 40 * Real.log n ≤ η * n)
    (y : Fin n → T) :
    envelope p d y ≤ Real.exp (cost η / n) * decay p y + (1 / n) * ((n : ℝ) ^ 5)⁻¹ := by
  have n1 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have nr : (0 : ℝ) < n := by linarith
  have m0 := mass_pos hη p1 p2 hd
  have low := mass_inv hn hη p1 p2 hd big
  have a : (3 : ℝ) ≤ (n : ℝ) ^ 3 :=
    (show (3 : ℝ) ≤ n by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  have b : 3 * ((n : ℝ) ^ 10)⁻¹ ≤ (1 / n) * ((n : ℝ) ^ 5)⁻¹ * mass p n d := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity))
    field_simp
    exact a
  change (Psi p y + 2 * ((n : ℝ) ^ 10)⁻¹) / mass p n d ≤ _
  rw [div_le_iff₀ m0, add_mul]
  linarith [psi_bound hn hη p1 p2 hd lg y]

lemma envelope_cap (hn : 1000 ≤ n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (hd : (d : ℝ) = p * n) (big : 8 ≤ η * n) (lg : 40 * Real.log n ≤ η * n)
    (c : cost η / n ≤ 1 / 10) (y : Fin n → T) : envelope p d y ≤ 3 / 2 := by
  have n1 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have nr : (0 : ℝ) < n := by linarith
  have e : Real.exp (cost η / n) ≤ 6 / 5 := by
    have s : 0 ≤ cost η / n := by unfold cost; positivity
    refine (Real.exp_bound_div_one_sub_of_interval s (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have a : decay p y ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg
    ((by positivity : 0 ≤ η / 4).trans (slope_pos (by omega) hη p1 p2 big))
      (sub_nonneg.2 (total_norm_le y))))
  have b : ((n : ℝ) ^ 5)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have e' : 1 / (n : ℝ) ≤ 1 / 10 := by rw [div_le_iff₀ nr]; linarith
  refine (envelope_bound hn hη p1 p2 hd big lg y).trans ?_
  linarith [mul_le_of_le_one_right (Real.exp_pos (cost η / n)).le a,
    mul_le_of_le_one_right (by positivity : 0 ≤ 1 / (n : ℝ)) b]

end MarginPoly.Sharp
