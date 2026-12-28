module

public import Review.MarginPolyExtra.PowerBound

@[expose] public section

/-! # The sharp starting bounds from dense enumeration and a reduction to fixed-phase tails -/

noncomputable section
namespace MarginPoly
open Finset MarginCost MarginGood MeasureTheory Sharp
open scoped Real Classical

lemma absorb_factor {A : ℝ} (a0 : 0 < A) {n j : ℕ} (hn : 1 ≤ n) :
    Real.exp 1 * (A * ratio n j ^ n + 1) ≤
      1 / 2 * Real.exp ((2 * Real.exp 1 * (A + 1) + 2) * n) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : ratio n j ^ n ≤ Real.exp (2 * n) := by
    have h : ratio n j ≤ 2 ^ (2 : ℕ) := by unfold ratio; split <;> norm_num
    refine (pow_le_pow_left₀ (ratio_pos _ _).le h n).trans ?_
    rw [← pow_mul]
    simpa using pow_two_exp (2 * n)
  have e1 : 1 ≤ Real.exp (2 * n) := Real.one_le_exp (by positivity)
  have u : 2 * Real.exp 1 * (A + 1) ≤ Real.exp (2 * Real.exp 1 * (A + 1) * n) := by
    have m := le_mul_of_one_le_right (show 0 ≤ 2 * Real.exp 1 * (A + 1) by positivity) n1
    linarith [Real.add_one_le_exp (2 * Real.exp 1 * (A + 1) * n)]
  calc _ ≤ Real.exp 1 * (A * Real.exp (2 * n) + Real.exp (2 * n)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left e a0.le) e1) (Real.exp_pos _).le
    _ = 1 / 2 * ((2 * Real.exp 1 * (A + 1)) * Real.exp (2 * n)) := by ring
    _ ≤ 1 / 2 * (Real.exp (2 * Real.exp 1 * (A + 1) * n) * Real.exp (2 * n)) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← add_mul]

theorem sharp_bounds (cgm : MarginPairs.DenseEnumeration) {η : ℝ} (hη : 0 < η) :
    SharpBounds η := by
  obtain ⟨N₁, H⟩ := denom_mass cgm hη
  obtain ⟨N₂, L⟩ := log_small (show 0 < η / 40 by positivity)
  let c := Real.exp (-3) * η
  have c0 : 0 < c := by unfold c; positivity
  let A := factor η c
  have a0 : 0 < A := factor_pos η c0
  obtain ⟨N₃, lg⟩ := exists_nat_ge (Real.exp 200)
  obtain ⟨N₄, b⟩ := exists_nat_ge (8 / η)
  obtain ⟨N₅, m⟩ := exists_nat_ge (1 / c)
  obtain ⟨N₆, e⟩ := exists_nat_ge (10 * cost η)
  let C := 2 * Real.exp 1 * (A + 1) + 2
  have C1 : 1 ≤ C := by unfold C; linarith [show 0 < 2 * Real.exp 1 * (A + 1) by positivity]
  refine ⟨C, C1, max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ (max N₆ 1000)), ?_⟩
  intro n d hn p p1 p2 hd
  have n1 : 1000 ≤ n := by omega
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have big : 8 ≤ η * n := by
    rw [mul_comm, ← div_le_iff₀ hη]; exact b.trans (Nat.cast_le.2 (by omega))
  have log : 200 ≤ Real.log n := (Real.le_log_iff_exp_le nr).2 (lg.trans (Nat.cast_le.2 (by omega)))
  have lc : 40 * Real.log n ≤ η * n := by linarith [L n (by omega)]
  have costle : cost η / n ≤ 1 / 10 := by
    rw [div_le_iff₀ nr]; linarith [e.trans (Nat.cast_le.2 (show N₆ ≤ n by omega))]
  have cn : 1 ≤ c * n := by
    rw [mul_comm, ← div_le_iff₀ c0]; exact m.trans (Nat.cast_le.2 (by omega))
  have hD : c * n * mass p n d ^ n ≤ denom n d := H n d (by omega) p p1 p2 hd
  have hP := denom_lower n1 log hη p1 p2 hd big
    ((le_mul_of_one_le_left (pow_nonneg (mass_pos hη p1 p2 hd).le n) cn).trans hD)
  have d0 := denom_nonneg n d
  refine ⟨hP, envelope_cap n1 hη p1 p2 hd big lc costle, ?_, ?_⟩
  · have h := envelope_integral n1 hη p1 p2 hd big lc (by linarith : 0.16 * n ≤ (n : ℝ))
      le_rfl c0 hD hP
    rw [ratio, ite_eq_left rfl, one_pow, mul_one] at h
    rw [← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_right (by unfold C A; linarith) d0)
  · have r : 0.16 * n ≤ (smallPower n : ℝ) := by linarith [smallPower_lower n1]
    have h := envelope_integral n1 hη p1 p2 hd big lc r (smallPower_le n) c0 hD hP
    rw [← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_right (absorb_factor a0 n0) d0)

/-- The dyadic moment estimate follows from a fixed-phase counting input and CGM. -/
theorem of_lift_tail (cgm : MarginPairs.DenseEnumeration) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) (tail : LiftTail η) : DyadicMoments η :=
  reduction hη hη1 (sharp_bounds cgm hη) tail

end MarginPoly

#print axioms MarginPoly.sharp_bounds
#print axioms MarginPoly.of_lift_tail
