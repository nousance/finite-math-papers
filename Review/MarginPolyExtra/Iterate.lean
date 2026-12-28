module

public import Review.MarginPolyExtra.Weights

@[expose] public section

/-! # Propagation of both powers across the unmarked moduli -/

noncomputable section
namespace MarginPoly
open Finset MarginGood MarginCost MeasureTheory
open scoped Classical

variable {n d s h j r k t S : ℕ} {ε a b c P C B : ℝ}

lemma allow_calc (hn : (1 : ℝ) ≤ n) (hc : c ≤ 1) (e0 : 0 < ε)
    (cost : b + 9 * n * ε ≤ c) (hb : 0 ≤ b)
    (grow : (1 + ε) ^ n ≤ 1 + 2 * n * ε)
    (hP : 0 ≤ P) (hA : 0 ≤ a) (ap : a ≤ P) :
    (1 + ε) ^ n * (b * P + ε * a) + ε * P ≤ c * P := by
  have e : 0 ≤ (n : ℝ) * ε := by positivity
  have bd : b ≤ 1 := by linarith
  have e' : ε ≤ (n : ℝ) * ε := le_mul_of_one_le_left e0.le hn
  have small : ε ≤ 1 := by linarith
  have aux : (1 + 2 * n * ε) * (b + ε) + ε ≤ c := by
    linarith [mul_le_of_le_one_right e bd, mul_le_of_le_one_right e small]
  calc _ ≤ (1 + 2 * n * ε) * (b * P + ε * P) + ε * P := by gcongr
    _ = ((1 + 2 * n * ε) * (b + ε) + ε) * P := by ring
    _ ≤ _ := by gcongr

def Controlled (d r : ℕ) (C B b : ℝ) (u : Point n t) : Prop :=
  height d u 0 ≤ 1 + b ∧
    power d n u ≤ b * (C * 2 ^ t * denom n d) ∧
    power d r u ≤ b * (B * 2 ^ t * denom n d)

lemma propagate_one {w : Lift n} (hk : h + k = s + 1)
    (hn : 1 ≤ n) (hr : r ≤ j) (hj : j ≤ n)
    (hC : 1 ≤ C) (hA : a ≤ 1) (a0 : 0 ≤ a) (tiny : a ^ r ≤ denom n d)
    (credit : allowance n d (s + 1) ≤ 1)
    (cap : height d (reduce (s + 1) w) 0 ≤ 2)
    (prior : power d j (reduce s w) ≤ allowance n d s * (C * 2 ^ s * denom n d))
    (error : charge d h k r (eps n d (s + 1) * a) (reduce (s + 1) w) ≤
      eps n d (s + 1) * 2 ^ (s + 1) * denom n d) :
    power d j (reduce (s + 1) w) ≤ allowance n d (s + 1) * (C * 2 ^ (s + 1) * denom n d) := by
  let P := C * 2 ^ (s + 1) * denom n d
  let e := eps n d (s + 1)
  have p0 := denom_nonneg n d
  have c0 : 0 ≤ C := by linarith
  have e0 : 0 < e := Real.exp_pos _
  have z : denom n d ≤ P :=
    le_mul_of_one_le_left p0 (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num)))
  have prior' : 2 * power d j (prev (reduce (s + 1) w)) ≤ allowance n d s * P := by
    rw [prev_reduce]
    refine (mul_le_mul_of_nonneg_left prior (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq ?_)
    unfold P; rw [pow_succ]; ring
  refine (power_step hk e0 a0 hA hr hj cap).trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add prior' le_rfl)
    (by positivity : 0 ≤ (1 + e) ^ n)) error) ?_
  have err : e * 2 ^ (s + 1) * denom n d ≤ e * P := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ e0.le
    unfold P; rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hC
  refine (add_le_add le_rfl err).trans ?_
  exact allow_calc (by exact_mod_cast hn) credit e0 (allowance_step n d s)
    (by linarith [half_allowance n d s]) (eps_est hn credit) (p0.trans z)
    (pow_nonneg a0 _) (tiny.trans z)

lemma propagate {w : Lift n} (hk : h + k = s + 1)
    (hn : 1000 ≤ n) (lg : 200 ≤ Real.log n) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hd : Real.exp (-(0.51 * n * Real.log n)) ≤ denom n d)
    (hK : s + 1 ≤ last n d) (bal : Balanced d w)
    {M : Finset (Point n (s + 1))} (ok : reduce (s + 1) w ∉ M)
    (step : StepOK n d s h k (smallPower n) B (eps n d (s + 1)) (threshold n d (s + 1)) M)
    (prior : Controlled d (smallPower n) C B (allowance n d s) (reduce s w))
    (base : Controlled d (smallPower n) C B (allowance n d h) (reduce h w)) :
    Controlled d (smallPower n) C B (allowance n d (s + 1)) (reduce (s + 1) w) := by
  have n0 : 0 < n := by omega
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have hs : 1 ≤ last n d := by omega
  have ch := allowance_le lg n0 hs (by omega : h ≤ last n d)
  have b0 : 0 ≤ B := by linarith
  have p0 := denom_nonneg n d
  obtain ⟨mass, err⟩ := step w bal ok (by linarith [base.1])
    (base.2.2.trans (mul_le_of_le_one_left (by positivity) ch))
  rw [threshold_eq] at mass err
  obtain ⟨a1, tiny⟩ := level_est hn hs hK
  have a0 : 0 ≤ level n d (s + 1) := (Real.exp_pos _).le
  have c := allowance_le lg n0 hs hK
  have m : height d (reduce (s + 1) w) 0 ≤ 1 + allowance n d (s + 1) := by
    have m' := height_add (reduce (s + 1) w) d 0
    change _ ≤ height d (prev (reduce (s + 1) w)) 0 + oddHeight d (reduce (s + 1) w) 0 at m'
    rw [prev_reduce] at m'
    have e0 : 0 ≤ eps n d (s + 1) := (Real.exp_pos _).le
    linarith [prior.1, allowance_step n d s, mul_le_of_le_one_right e0 a1,
      le_mul_of_one_le_left e0 n1]
  have cap : height d (reduce (s + 1) w) 0 ≤ 2 := by linarith
  have r := smallPower_le n
  exact ⟨m, propagate_one hk n0 r le_rfl hC a1 a0 (tiny.trans hd) c cap prior.2.1 err,
    propagate_one hk n0 le_rfl r hB a1 a0 (tiny.trans hd) c cap prior.2.2 err⟩

/-- From an initial block of k lower levels and the pointwise exception marks,
both powers stay controlled throughout the unmarked part of the sequence. -/
theorem iterate {w : Lift n} (hn : 1000 ≤ n) (lg : 200 ≤ Real.log n)
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hk : 1 ≤ k) (ks : k ≤ S)
    (hd : Real.exp (-(0.51 * n * Real.log n)) ≤ denom n d)
    (bal : Balanced d w) {M : Marks n}
    (steps : ∀ s, S ≤ s → s < last n d →
      StepOK n d s (s + 1 - k) k (smallPower n) B (eps n d (s + 1)) (threshold n d (s + 1)) (M s))
    (init : ∀ t, S ≤ t + k → t ≤ S → Controlled d (smallPower n) C B (1 / 2) (reduce t w))
    (ht : S ≤ t) (hK : t ≤ last n d) (ok : ∀ j, S ≤ j → j < t → reduce (j + 1) w ∉ M j) :
    Controlled d (smallPower n) C B (allowance n d t) (reduce t w) := by
  have all : ∀ a, a ≤ t → S ≤ a + k →
      Controlled d (smallPower n) C B (allowance n d a) (reduce a w) := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro at' sa
      by_cases low : a ≤ S
      · obtain ⟨m, x, y⟩ := init a sa low
        have c0 : 0 ≤ C := by linarith
        have b0 : 0 ≤ B := by linarith
        have p0 := denom_nonneg n d
        have z := half_allowance n d a
        exact ⟨m.trans (by linarith), x.trans (by gcongr), y.trans (by gcongr)⟩
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
      exact propagate (h := s + 1 - k) (by omega) hn lg hC hB hd (by omega) bal
        (ok s (by omega) (by omega)) (steps s (by omega) (by omega))
        (ih s (by omega) (by omega) (by omega))
        (ih (s + 1 - k) (by omega) (by omega) (by omega))
  exact all t le_rfl (by omega)

end MarginPoly
