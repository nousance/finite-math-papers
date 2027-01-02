module

public import Review.ExpansionSecondProof.Laws

@[expose] public section

/-! # An auxiliary probability

If the test w modulo an odd Q passes with probability above 16/Q and every frequency moves
many coordinates, then a lazy walk passes with a much larger probability. -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight)

variable {Q : ℕ} [NeZero Q] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The probability that the lazy walk with parameter β passes the test w. -/
def lazyProb (β : ℝ) (w : ι → ZMod Q) : ℝ := mass (weight fun _ : ι => lazy β) (test w · = 0)

theorem lazyProb_eq (β : ℝ) (w : ι → ZMod Q) :
    Q * lazyProb β w = ∑ h : ZMod Q, ∏ i, (1 - β * sn (h * w i)) :=
  mass_test_eq _ w (fun _ t => 1 - β * sn t) fun _ t => phi_lazy β t

theorem one_sub_ge_exp {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1/2) : Real.exp (-(2*x)) ≤ 1 - x := by
  have h₁ : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h₂ : 0 < 1 - x := by linarith
  have h₃ := Real.add_one_le_exp (2*x)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h₂, inv_le_iff_one_le_mul₀ h₂]
  nlinarith

omit [DecidableEq ι] in
theorem lazy_term_ge {β : ℝ} (h : 0 ≤ β) (h' : β ≤ 1/2) (w : ι → ZMod Q) (g : ZMod Q) :
    Real.exp (-(2 * β * ball w g)) ≤ ∏ i, (1 - β * sn (g * w i)) := by
  have : Real.exp (-(2 * β * ball w g)) = ∏ i, Real.exp (-(2 * (β * sn (g * w i)))) := by
    rw [← Real.exp_sum]
    congr 1
    rw [ball, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [this]
  refine prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
  have h0 := sn_nonneg (g * w i)
  have h1 := sn_le_one (g * w i)
  exact one_sub_ge_exp (mul_nonneg h h0) (by nlinarith)

/-- The comparison (big) of the paper. The constants are fixed before Q. -/
theorem lazy_big {a β G R L : ℝ} {k : ℕ} (hG : 1 ≤ G) (hR : 0 ≤ R)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (h₁ : 4 * G ≤ Real.exp (a * R ^ 2 / 2)) (h₂ : 16 * G ≤ k)
    (h₃ : 4 * β ≤ a) (h₄ : 2 * β * (k * R) ^ 2 ≤ Real.log 2) (h₅ : (k * R) ^ 2 < L / 2)
    (hQ : Odd Q) (l : ι → Fin 5 → ℝ) (hl : ∀ i, Mild a (l i)) (w : ι → ZMod Q)
    (hw : Wide L w) (hP : 16 / Q < mass (weight l) (test w · = 0)) :
    2 * G * mass (weight l) (test w · = 0) ≤ lazyProb β w := by
  have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  set P := mass (weight l) (test w · = 0)
  rw [div_lt_iff₀ hQ₀] at hP
  have h2 : IsUnit (2 : ZMod Q) := by
    have : IsUnit ((2 : ℕ) : ZMod Q) :=
      (ZMod.isUnit_iff_coprime 2 Q).mpr (Nat.coprime_two_left.mpr hQ)
    exact_mod_cast this
  -- the sum of the Gaussian terms, with undoubled frequencies
  have hsum : Q * P ≤ ∑ h : ZMod Q, Real.exp (-(a * ball w h)) := by
    refine (mass_test_le_ball l hl w).trans_eq ?_
    rw [← Equiv.sum_comp (Units.mulRight h2.unit) (fun h => Real.exp (-(a * ball w h)))]
    refine sum_congr rfl fun h _ => ?_
    simp only [ball, Units.mulRight_apply, IsUnit.unit_spec, mul_assoc]
  suffices Q * (2 * G * P) ≤ Q * lazyProb β w from le_of_mul_le_mul_left this hQ₀
  have hlow : ∑ h : ZMod Q, Real.exp (-(2 * β * ball w h)) ≤ Q * lazyProb β w := by
    rw [lazyProb_eq]
    exact sum_le_sum fun h _ => lazy_term_ge hβ hβ' w h
  refine le_trans ?_ hlow
  let H := univ.filter fun h : ZMod Q => ball w h ≤ R ^ 2
  have hsplit := sum_filter_add_sum_filter_not univ (fun h : ZMod Q => ball w h ≤ R ^ 2)
    (fun h => Real.exp (-(a * ball w h)))
  by_cases hbig : Q * P / 2 ≤
      ∑ h ∈ univ.filter (fun h : ZMod Q => ¬ ball w h ≤ R ^ 2), Real.exp (-(a * ball w h))
  · calc Q * (2 * G * P) = 4 * G * (Q * P / 2) := by ring
      _ ≤ 4 * G * ∑ h ∈ univ.filter (fun h : ZMod Q => ¬ ball w h ≤ R ^ 2),
            Real.exp (-(a * ball w h)) := mul_le_mul_of_nonneg_left hbig (by linarith)
      _ ≤ ∑ h ∈ univ.filter (fun h : ZMod Q => ¬ ball w h ≤ R ^ 2),
            Real.exp (-(2 * β * ball w h)) := by
        rw [mul_sum]
        refine sum_le_sum fun h hh => ?_
        have hR' := not_le.mp (mem_filter.mp hh).2
        have hb := ball_nonneg w h
        have ha : 0 ≤ a := by linarith
        calc 4 * G * Real.exp (-(a * ball w h))
            ≤ Real.exp (a * R ^ 2 / 2) * Real.exp (-(a * ball w h)) :=
              mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
          _ = Real.exp (a * R ^ 2 / 2 + -(a * ball w h)) := (Real.exp_add _ _).symm
          _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => (Real.exp_pos _).le
  · have hH : Q * P / 2 < H.card := by
      have h₆ : ∑ h ∈ H, Real.exp (-(a * ball w h)) ≤ H.card := by
        refine (sum_le_sum fun h _ => ?_).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_one])
        exact Real.exp_le_one_iff.mpr (by
          have := ball_nonneg w h; nlinarith)
      rw [← hsplit] at hsum
      have := not_le.mp hbig
      linarith
    have hk : 1 ≤ k := by
      have : (1 : ℝ) ≤ k := by linarith
      exact_mod_cast this
    have hit : k * (H.card - 1) + 1 ≤
        (univ.filter fun h => ball w h ≤ ((k : ℝ) * R) ^ 2).card := ball_iterate hw hR hk h₅
    have hH1 : 1 ≤ H.card := by
      have : (0 : ℝ) < H.card := by linarith
      exact_mod_cast this
    have hit' : (k : ℝ) * (H.card - 1) ≤
        ((univ.filter fun h => ball w h ≤ ((k : ℝ) * R) ^ 2).card : ℝ) := by
      have : (k * (H.card - 1) : ℕ) ≤
        (univ.filter fun h => ball w h ≤ ((k : ℝ) * R) ^ 2).card := by omega
      calc (k : ℝ) * (H.card - 1) = ((k * (H.card - 1) : ℕ) : ℝ) := by
            push_cast [Nat.cast_sub hH1]; ring
        _ ≤ _ := by exact_mod_cast this
    calc Q * (2 * G * P) ≤ 1/2 * (k * (H.card - 1)) := by
          have h₇ : 8 * G * (H.card - 1) ≤ 1/2 * (k * (H.card - 1)) := by
            have : (0 : ℝ) ≤ H.card - 1 := by linarith
            nlinarith
          nlinarith
      _ ≤ 1/2 * ((univ.filter fun h => ball w h ≤ ((k : ℝ) * R) ^ 2).card : ℝ) := by linarith
      _ = ∑ h ∈ univ.filter (fun h => ball w h ≤ ((k : ℝ) * R) ^ 2), (1/2 : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ h ∈ univ.filter (fun h => ball w h ≤ ((k : ℝ) * R) ^ 2),
            Real.exp (-(2 * β * ball w h)) := by
          refine sum_le_sum fun h hh => ?_
          have hb := (mem_filter.mp hh).2
          have : (1/2 : ℝ) = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
          rw [this]
          apply Real.exp_le_exp.mpr
          nlinarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => (Real.exp_pos _).le

end FiniteMath.SecondTerm
end
