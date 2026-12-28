module

public import Review.ExpansionProof.CorrectionFair
public import Review.ExpansionProof.PartitionPolynomial

@[expose] public section

/-! # Limits of counts on a shifted set of labels -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Correction

open Filter Topology Asymptotics

variable {k s : ℕ} {f : ℕ → ℝ} {a : ℝ}

theorem lower_degree (h : Tendsto (fun n => f n / (n:ℝ)^k) atTop (𝓝 a)) (hs : k < s) :
    Tendsto (fun n => f n / (n:ℝ)^s) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => (n:ℝ)^(s-k)) atTop atTop :=
    (tendsto_pow_atTop (by omega : s-k ≠ 0)).comp tendsto_natCast_atTop_atTop
  simpa only [div_div, ← pow_add, Nat.add_sub_of_le hs.le] using h.div_atTop hu

private theorem ratio_sub (j : ℕ) :
    Tendsto (fun n : ℕ => ((n-j : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_natCast_atTop_atTop.const_div_atTop (j:ℝ))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop j] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Nat.cast_sub hn.le, sub_div, div_self hn'.ne']

theorem shifted (h : Tendsto (fun n => f n / (n:ℝ)^k) atTop (𝓝 a)) (j : ℕ) :
    Tendsto (fun n => f (n-j) / (n:ℝ)^k) atTop (𝓝 a) := by
  have ht := (h.comp (tendsto_sub_atTop_nat j)).mul ((ratio_sub j).pow k)
  rw [one_pow, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop j] with n hn
  have hn' : (0:ℝ) < ((n-j : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  simp only [Function.comp_apply, div_pow]
  exact div_mul_div_cancel₀ (by positivity)

theorem term_eq {m d r : ℕ} (hd : d ≤ m) (hr : r ≤ d) (s u : ℕ) :
    Lift.term m d r s u =
      Partition.A (d-r) m * ((m-(d-r)).choose s * u) := by
  rw [Lift.term, Partition.A, ite_eq_left hr, ite_eq_left (by omega : d-r ≤ m),
    show m-(d-r) = m-d+r by omega]

/-- Top power of a single row of the lift count. -/
theorem term_limit {d r : ℕ} (hr : r ≤ d) (s u : ℕ) :
    Tendsto (fun m : ℕ => (Lift.term m d r s u : ℝ) / (m:ℝ)^(2*(d-r)+s)) atTop
      (𝓝 (1 / ((d-r).factorial:ℝ) * (1 / (s.factorial:ℝ) * u))) := by
  have ha := Partition.A_limit (d-r)
  have hb := shifted (Partition.leading_choose s) (d-r)
  refine (ha.mul (hb.mul_const (u:ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop d] with m hm
  rw [term_eq hm hr, Nat.cast_mul, Nat.cast_mul, pow_add, div_mul_eq_mul_div _ _ (u:ℝ), div_mul_div_comm]

end FiniteMath.Boundary.Expansion.Correction
end
