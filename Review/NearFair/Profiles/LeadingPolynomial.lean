module

public import Review.NearFair.General.MainCountFidelity
public import Review.NearFair.Profiles.AnalysisPolynomial

@[expose] public section

namespace NearFair.Profiles
open Filter Topology Finset UniformCorank NearFair.General
noncomputable section

/-- The maximal-block associated-Stirling coefficient, directly from its recurrence. -/
theorem assocStirling_diagonal_factorial (k : ℕ) :
    (assocStirling (2*k) k : ℝ) * (2:ℝ)^k * (k.factorial : ℝ) =
      ((2*k).factorial : ℝ) := by
  induction k with
  | zero => norm_num [assocStirling]
  | succ k ih =>
    have he : assocStirling (2*(k+1)) (k+1) = (2*k+1) * assocStirling (2*k) k := by
      rw [show 2*(k+1) = 2*k+2 by omega, assocStirling_add_two_succ,
        assocStirling_eq_zero_of_lt_twice (2*k+1) (k+1) (by omega)]
      simp
    rw [he, Nat.cast_mul, pow_succ, Nat.factorial_succ,
      show 2*(k+1) = (2*k+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    calc
      _ = ((2*(k:ℝ)+1+1)*(2*(k:ℝ)+1)) *
          ((assocStirling (2*k) k : ℝ) * 2^k * (k.factorial : ℝ)) := by ring
      _ = _ := by rw [ih]; ring

/-- The associated-Stirling polynomial has degree `2k` and leading coefficient
`1/(2^k k!)`, including its zero-defect extension. -/
theorem tendsto_extendedMainCount (k : ℕ) :
    Tendsto (fun n : ℕ => (extendedMainCount k n : ℝ) / (n:ℝ)^(2*k))
      atTop (𝓝 (1 / ((2:ℝ)^k * (k.factorial : ℝ)))) := by
  have hterm (j : ℕ) (hj : j < k) :
      Tendsto (fun n : ℕ => (assocStirling (k+j) j : ℝ) * (n.choose (k+j) : ℝ) /
        (n:ℝ)^(2*k)) atTop (𝓝 0) := by
    have hh := ((tendsto_choose_div_pow (k+j)).mul
      (tendsto_pow_ratio_zero (a:=k+j) (b:=2*k) (by omega))).const_mul
        (assocStirling (k+j) j : ℝ)
    apply (show Tendsto (fun n : ℕ => (assocStirling (k+j) j : ℝ) *
        (((n.choose (k+j) : ℝ)/(n:ℝ)^(k+j)) *
        ((n:ℝ)^(k+j)/(n:ℝ)^(2*k)))) atTop (𝓝 0) by simpa using hh).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hsum := tendsto_finsetSum (range k) (fun j hj => hterm j (mem_range.mp hj))
  have htop := (tendsto_choose_div_pow (2*k)).const_mul (assocStirling (2*k) k : ℝ)
  have hc : (assocStirling (2*k) k : ℝ) * (1 / ((2*k).factorial : ℝ)) =
      1 / ((2:ℝ)^k * (k.factorial : ℝ)) := by
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have h2k : ((2*k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*k)
    field_simp
    exact assocStirling_diagonal_factorial k
  have hh := hsum.add htop
  rw [hc] at hh
  simp only [sum_const_zero, zero_add] at hh
  apply hh.congr'
  filter_upwards [] with n
  simp only [extendedMainCount, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, sum_range_succ, add_div,
    sum_div, show k+k=2*k by omega]
  ring

theorem tendsto_unsignedCopyCount (k : ℕ) :
    Tendsto (fun n : ℕ => (Fintype.card (UnsignedCopyLevelLabel n k) : ℝ) /
      (n:ℝ)^(2*k)) atTop (𝓝 (1 / ((2:ℝ)^k * (k.factorial : ℝ)))) := by
  simpa only [card_unsignedCopyLevel_eq_extendedMainCount] using tendsto_extendedMainCount k

end
end NearFair.Profiles
