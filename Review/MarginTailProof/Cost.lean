module

public import Review.MarginTailProof.Admission

@[expose] public section

/-! # Exact weights and the expected number of independent witnesses -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginGain MarginCost
open scoped Classical

variable {n d h k m c J l Q : ℕ} {η p : ℝ}

variable {X : Fin l → Word n} {L Δ : ℝ}

/-- The mass of the exact weight costs a factor at most 4√n. -/
lemma inverse_weight (hn : 0 < n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (hd : (d:ℝ) = p * n) (big : 8 ≤ η * n) :
    1 ≤ MarginLower.rowWeight p n d * (4 * Real.sqrt n * n.choose d) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have a : 2 / η / (n : ℝ) ≤ 1 / 2 := by rw [div_div, div_le_iff₀ (by positivity)]; linarith
  have e : Real.exp (2 / η / n) ≤ 2 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by positivity)
      (by linarith : 2 / η / (n : ℝ) < 1)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have m0 := Sharp.mass_pos hη p1 p2 hd
  have w0 := width_pos hη p1 p2 hn
  have w : width p n ≤ 2 * Real.sqrt n := by
    refine (width_le p n).trans ?_
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt n0.le]⟩
  have a := Sharp.mass_width hn hη p1 p2 hd
  have b := (inv_le_iff_one_le_mul₀ w0).1 a
  have c := b.trans (mul_le_mul (mul_le_mul_of_nonneg_right e m0.le) w (by positivity)
    (by positivity))
  unfold Sharp.mass at c
  linarith

def cost (n d h l Q : ℕ) :=
  (4:ℝ)^n * Q^(l+1) * (4 / Q)^(n-(l+1)) *
    (4 * Real.sqrt n * n.choose d)^l *
    (((2:ℝ)^h)^(n-l) * (n * Real.sqrt n ^(l+1)))

def holders (n d h l : ℕ) (test : (Fin l → Word n) → Prop) :=
  ((drawn n d l test).filter Free).biUnion (admitsAll h d)

lemma cost_bound (hn : 0 < n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (hd : (d:ℝ) = p*n) (big : 8 ≤ η * n) (hl : l+1 ≤ n)
    {test : (Fin l → Word n) → Prop} (cheap : Cheap p Q d test) (h : ℕ) :
    (#(holders n d h l test) : ℝ) ≤ cost n d h l Q := by
  have dn : d ≤ n := degree_le (by linarith : p ≤ 1) hd
  have d0 : 0 < d := Nat.cast_pos.1 (show (0:ℝ) < d by rw [hd]; exact mul_pos (hη.trans_le p1) (Nat.cast_pos.2 hn))
  have row := inverse_weight hn hη p1 p2 hd big
  have rows : (#(drawn n d l test) : ℝ) ≤ (4:ℝ)^n * Q^(l+1) * (4 / Q)^(n-(l+1)) *
      (4 * Real.sqrt n * n.choose d)^l := by
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) row l)
      (Nat.cast_nonneg (α := ℝ) #(drawn n d l test))
    rw [one_pow,mul_one,mul_pow,← mul_assoc] at b
    exact b.trans (mul_le_mul_of_nonneg_right cheap (by positivity))
  let U := (drawn n d l test).filter Free
  let w := ((2:ℝ)^h)^(n-l) * (n * Real.sqrt n ^(l+1))
  have w0 : 0 ≤ w := by unfold w; positivity
  have each (X) (hX : X ∈ U) : (#(admitsAll h d X) : ℝ) ≤ w := by
    refine (admission hn d0 X (mem_filter.1 hX).2 h).trans ?_
    have a : (d:ℝ) ≤ n := by exact_mod_cast dn
    have b : (l:ℝ) + 1 ≤ n := by exact_mod_cast hl
    unfold w
    gcongr
  unfold holders
  refine (Nat.cast_le.2 (card_biUnion_le (s := U) (t := admitsAll h d))).trans ?_
  rw [Nat.cast_sum]
  have a := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at a
  exact a.trans (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (card_filter_le _ _)).trans rows) w0)


lemma length_bounds (n1 : 1000 ≤ n) (L1 : 1000 ≤ L) (lg : 1000*L ≤ Real.log n)
    (g : 16*Real.log n ≤ Δ) (upper : l * Δ ≤ L * n) :
    l+1 ≤ n ∧ l * Real.log n ≤ L*n/16 ∧ 16000*(l:ℝ) ≤ n := by
  have n0 : (1000:ℝ) ≤ n := by exact_mod_cast n1
  have l0 := Nat.cast_nonneg (α := ℝ) l
  have a : (l:ℝ) * Real.log n ≤ L*n/16 := by linarith [mul_le_mul_of_nonneg_left g l0]
  have b : 16000*(l:ℝ) ≤ n := (mul_le_mul_iff_left₀ (by linarith : 0 < L)).1
    (by linarith [mul_le_mul_of_nonneg_left lg l0])
  exact ⟨by exact_mod_cast (show (l:ℝ)+1 ≤ n by linarith),a,b⟩

lemma log_budget (n1 : 1000 ≤ n) (L1 : 1000 ≤ L) (lg : 1000*L ≤ Real.log n)
    (g : 16*Real.log n ≤ Δ) (upper : l * Δ ≤ L * n) (q : Real.log Q = 1.10*L) :
    (2*n-1) * Real.log 4 + (3*l+2-(n:ℝ)) * Real.log Q + l*Δ +
      (l+1.5) * Real.log n ≤ -(0.02*L*n) := by
  obtain ⟨_,a,b⟩ := length_bounds n1 L1 lg g upper
  have n0 : (1000:ℝ) ≤ n := by exact_mod_cast n1
  have l4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have t := Real.log_le_sub_one_of_pos (show (0:ℝ) < n by linarith)
  rw [q]
  linarith only [a,upper,t,n0,mul_le_mul_of_nonneg_left l4 (by linarith : 0 ≤ 2*(n:ℝ)-1),
    mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ L),
    mul_le_mul_of_nonneg_left n0 (by linarith : 0 ≤ L),
    mul_le_mul_of_nonneg_right L1 (Nat.cast_nonneg (α := ℝ) n)]

lemma cost_small (n1 : 1000 ≤ n) (L1 : 1000 ≤ L) (lg : 1000*L ≤ Real.log n)
    (g : 16*Real.log n ≤ Δ) (upper : l * Δ ≤ L * n) (q0 : 0 < Q)
    (q : Real.log Q = 1.10*L) (dn : d ≤ n)
    (e : Δ = Real.log (n.choose d) - Real.log ((2:ℝ)^h) - Real.log Q) :
    cost n d h l Q ≤ Real.exp (-(0.02*L*n)) * ((2:ℝ)^h)^n := by
  have hn : 0 < n := by omega
  have b0 : (0:ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos dn
  have hl := (length_bounds n1 L1 lg g upper).1
  have b := log_budget n1 L1 lg g upper q
  rw [e,Real.log_pow] at b
  unfold cost
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_pow,
    Real.log_sqrt, Real.log_exp]
  rw [Nat.cast_sub hl,Nat.cast_sub (show l ≤ n by omega)]
  push_cast
  linarith only [b]

end MarginPoly.Tail
