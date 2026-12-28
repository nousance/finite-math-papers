module

public import Review.ExpansionProof.CorrectionLimits

@[expose] public section

/-! # Leading power and coefficient at the fair cutoff

For d = 1 the only contributing row is 21111. From d = 2 onward only
the 224 core reaches the highest degree. All copy and incidence terms
are of strictly smaller degree, including the term from the other side.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Correction

open Filter Topology Asymptotics

variable {d j : ℕ}

def exponent (d : ℕ) : ℕ := if d = 1 then 5 else 2*d + 4

def constant (d j : ℕ) : ℝ :=
  2 * c j / (3 * ((d-2).factorial:ℝ))

def leading (d j n : ℕ) : ℝ :=
  constant d j * (n:ℝ)^exponent d * cutoff d ^ n

theorem exponent_gt (d : ℕ) : 2*(d+1) < exponent d := by
  unfold exponent
  split <;> omega

theorem constant_pos (d j : ℕ) : 0 < constant d j := by
  unfold constant c
  split <;> positivity

private theorem smaller_row (d r s u : ℕ) (h : r ≤ d → 2*(d-r) + s < exponent d) :
    Tendsto (fun m : ℕ => (Lift.term m d r s u : ℝ) / (m:ℝ)^exponent d)
      atTop (𝓝 0) := by
  by_cases hr : r ≤ d
  · exact lower_degree (term_limit hr s u) (h hr)
  · simp [Lift.term, hr]

theorem sixRows_limit (hd : 0 < d) :
    Tendsto (fun m : ℕ => (Lift.sixRows m d : ℝ) / (m:ℝ)^exponent d)
      atTop (𝓝 (2 / (3 * ((d-2).factorial:ℝ)))) := by
  by_cases hd' : d = 1
  · subst d
    have h := term_limit (d := 1) (r := 1) le_rfl 5 80
    norm_num [Lift.sixRows, Lift.term, exponent, Nat.factorial] at h ⊢
    exact h
  have he : exponent d = 2*d + 4 := ite_eq_right hd'
  have h1 := smaller_row d 1 5 80 (by omega)
  have h2 := smaller_row d 2 6 1440 (by omega)
  have h3 := smaller_row d 3 7 13440 (by omega)
  have h4 := smaller_row d 4 8 26880 (by omega)
  have h5 := term_limit (d := d) (r := 2) (by omega) 8 26880
  have h6 := smaller_row d 3 8 161280 (by omega)
  have hcoef : 1 / ((d-2).factorial:ℝ) * (1 / (Nat.factorial 8:ℝ) * (26880:ℕ)) =
      2 / (3 * ((d-2).factorial:ℝ)) := by
    norm_num [Nat.factorial]
    ring
  rw [show 2*(d-2) + 8 = exponent d by omega, hcoef] at h5
  have ht := ((((h1.add h2).add h3).add h4).add h5).add h6
  simpa only [Lift.sixRows, Nat.cast_add, add_div, add_zero, zero_add] using ht

private theorem smaller_copy (d : ℕ) :
    Tendsto (fun m : ℕ => (Partition.A (d+1) m : ℝ) / (m:ℝ)^exponent d) atTop (𝓝 0) :=
  lower_degree (Partition.A_limit (d+1)) (exponent_gt d)

private theorem opposite_limit (d j : ℕ) :
    Tendsto (fun n : ℕ =>
      (if j = 1 then (2:ℝ)^(d+1) * Partition.A (d+1) (n-j+1) else 0) / (n:ℝ)^exponent d)
      atTop (𝓝 0) := by
  by_cases hj : j = 1
  · have ht := (smaller_copy d).const_mul ((2:ℝ)^(d+1))
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [ite_eq_left hj, hj, Nat.sub_add_cancel hn, mul_div_assoc]
  · simp [hj]

/-- The difference between m and n does not change the leading term. -/
theorem polynomial_limit (hd : 0 < d) (j : ℕ) (e : ℝ) :
    Tendsto (fun n : ℕ => polynomial d j (n-j) e / (n:ℝ)^exponent d)
      atTop (𝓝 (constant d j)) := by
  have hB := shifted (sixRows_limit hd) j
  have hI := shifted (Partition.I_limit (exponent_gt d)) j
  have hA := (shifted (smaller_copy d) j).const_mul e
  have ht := (((hB.sub hI).add hA).const_mul (c j)).add (opposite_limit d j)
  have he : c j * (2 / (3 * ((d-2).factorial:ℝ))) = constant d j := by
    rw [constant, ← mul_div_assoc, mul_comm (c j)]
  simpa only [polynomial, coeff, add_div, sub_div, mul_div_assoc, mul_zero, sub_zero,
    add_zero, he] using ht

end FiniteMath.Boundary.Expansion.Correction
end
