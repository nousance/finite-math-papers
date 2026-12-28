module

public import Review.LostBudgetProof.Groups

@[expose] public section

/-!
# Trials replaced by a uniform slot with probability one half
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit LostSharp

variable {ι : Type*} [Fintype ι]

theorem card_pos_of (p : Simplex ι) : (0:ℝ) < Fintype.card ι := by
  have : Nonempty ι := by
    by_contra k
    rw [not_nonempty_iff] at k
    have := p.2.2
    simp at this
  exact_mod_cast Fintype.card_pos

/-- Half of p and half of the uniform law. -/
def smooth (p : Simplex ι) : Simplex ι :=
  ⟨fun i => p.1 i/2 + 1/(2*Fintype.card ι), fun i => add_nonneg (by linarith [p.2.1 i]) (by positivity), by
    have m0 := card_pos_of p
    rw [Finset.sum_add_distrib, ← Finset.sum_div, p.2.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    norm_num⟩

theorem smooth_ge (p : Simplex ι) (i : ι) : 1/(2*(Fintype.card ι:ℝ)) ≤ (smooth p).1 i :=
  le_add_of_nonneg_left (by linarith [p.2.1 i])

theorem smooth_sub (p q : Simplex ι) (i : ι) : (smooth p).1 i - (smooth q).1 i = (p.1 i - q.1 i)/2 := by
  simp only [smooth]; ring

/-- After the replacement n trials of two types differ in total variation by at most a constant times
√n times their distance. -/
theorem smooth_close (p q : Simplex ι) (n : ℕ) :
    ∑ x : Fin n → ι, |∏ t, (smooth p).1 (x t) - ∏ t, (smooth q).1 (x t)| ≤
      4 * (√n * (Fintype.card ι * dist p.1 q.1)) := by
  have m0 := card_pos_of p
  set P := (smooth p).1 with hP
  set Q := (smooth q).1 with hQ
  have P0 (i) : 0 ≤ P i := (smooth p).2.1 i
  have Q0 (i) : 0 < Q i := (by positivity : (0:ℝ) < 1/(2*(Fintype.card ι:ℝ))).trans_le (smooth_ge q i)
  have P1 : ∑ i, P i = 1 := (smooth p).2.2
  have Q1 : ∑ i, Q i = 1 := (smooth q).2.2
  set ρ := (Fintype.card ι:ℝ) * dist p.1 q.1 with hρ
  have ρ0 : 0 ≤ ρ := by positivity
  rcases ρ0.eq_or_lt with z | pos
  · have : dist p.1 q.1 = 0 := by
      rcases mul_eq_zero.mp z.symm with h | h
      · exact absurd h m0.ne'
      · exact h
    have pq : p = q := Subtype.ext (dist_eq_zero.mp this)
    have e : P = Q := by rw [hP, hQ, pq]
    rw [e, ← z]; simp
  have w0 (x : Fin n → ι) : 0 ≤ ∏ t, Q (x t) := Finset.prod_nonneg fun _ _ => (Q0 _).le
  have tot (R : ι → ℝ) (h : ∑ i, R i = 1) : ∑ x : Fin n → ι, ∏ t, R (x t) = 1 := draws_total h n
  rcases le_or_gt ((n:ℝ)*ρ^2) (1/4) with small | large
  · let f (z : Bool) (i : ι) : ℝ := if z then (P i - Q i)/(Q i * ρ) else 0
    have f1 (z i) : |f z i| ≤ 1 := by
      cases z
      · simp [f]
      · simp only [f, ite_true]
        rw [abs_div, abs_of_pos (mul_pos (Q0 i) pos), div_le_one (mul_pos (Q0 i) pos), hP, hQ, smooth_sub,
          abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have h1 : |p.1 i - q.1 i| ≤ dist p.1 q.1 := by
          rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ i
        have h2 := mul_le_mul_of_nonneg_right (smooth_ge q i) ρ0
        have h3 : 1/(2*(Fintype.card ι:ℝ))*ρ = dist p.1 q.1/2 := by rw [hρ]; field_simp
        rw [h3] at h2
        linarith
    have mean (z) : ∑ i, Q i * f z i = 0 := by
      cases z
      · simp [f]
      · simp only [f, ite_true]
        have e (i) : Q i * ((P i - Q i)/(Q i * ρ)) = (P i - Q i)/ρ := by
          have := (Q0 i).ne'
          field_simp
        simp only [e]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, P1, Q1, sub_self, zero_div]
    have m := LostSharp.second_moment (fun i => (Q0 i).le) Q1 (fun z : Bool => if z then (1:ℝ) else -1) f1 mean (L := 1)
      (fun j hj y => by
        obtain rfl : j = 0 := by omega
        simp) (ρ := ρ) (n := n) small
    have cb (x : Fin n → ι) : (∏ t, Q (x t)) * combo (fun z : Bool => if z then (1:ℝ) else -1) f ρ x =
        ∏ t, P (x t) - ∏ t, Q (x t) := by
      have e (t) : Q (x t) * (1 + ρ * f true (x t)) = P (x t) := by
        simp only [f, ite_true]
        have := (Q0 (x t)).ne'
        field_simp
        ring
      rw [combo, Fintype.sum_bool]
      simp only [ite_true, one_mul, Bool.false_eq_true, ite_false, f, mul_zero, add_zero, Finset.prod_const_one]
      rw [mul_add, ← Finset.prod_mul_distrib]
      simp only [f, ite_true] at e
      simp only [e]
      ring
    set X := fun x : Fin n → ι => combo (fun z : Bool => if z then (1:ℝ) else -1) f ρ x
    have a2 : ∑ z : Bool, |if z then (1:ℝ) else -1| = 2 := by norm_num [Fintype.sum_bool]
    rw [a2, pow_one] at m
    have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun x : Fin n → ι => √(∏ t, Q (x t)))
      (fun x => √(∏ t, Q (x t)) * |X x|)
    have e1 (x : Fin n → ι) : √(∏ t, Q (x t)) * (√(∏ t, Q (x t)) * |X x|) =
        |∏ t, P (x t) - ∏ t, Q (x t)| := by
      rw [← mul_assoc, Real.mul_self_sqrt (w0 x), ← cb x, abs_mul, abs_of_nonneg (w0 x)]
    have e2 (x : Fin n → ι) : (√(∏ t, Q (x t)) * |X x|)^2 = (∏ t, Q (x t)) * X x^2 := by
      rw [mul_pow, Real.sq_sqrt (w0 x), sq_abs]
    simp only [e1, e2, Real.sq_sqrt (w0 _)] at cs
    rw [tot Q Q1, one_mul] at cs
    have k := cs.trans m
    refine le_of_sq_le_sq (k.trans ?_) (by positivity)
    have e3 : (4*(√(n:ℝ)*ρ))^2 = 16*(n*ρ^2) := by
      rw [mul_pow 4, mul_pow √(n:ℝ), Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
    rw [e3]
    have : 0 ≤ (n:ℝ)*ρ^2 := by positivity
    linarith
  · have t : ∑ x : Fin n → ι, |∏ t, P (x t) - ∏ t, Q (x t)| ≤ 2 := by
      calc _ ≤ ∑ x : Fin n → ι, (∏ t, P (x t) + ∏ t, Q (x t)) := Finset.sum_le_sum fun x _ => by
            have h1 : 0 ≤ ∏ t, P (x t) := Finset.prod_nonneg fun _ _ => P0 _
            have h2 := w0 x
            rw [abs_le]; constructor <;> linarith
        _ = 2 := by rw [Finset.sum_add_distrib, tot P P1, tot Q Q1]; norm_num
    refine t.trans ?_
    have : 1/2 ≤ √n * ρ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      linarith
    linarith

end LostBudget
