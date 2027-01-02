module

public import Review.DiagonalLogProof.Spectral

@[expose] public section

/-! # The logarithm of the normalized permanent for a two-valued matrix -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalLog
open Finset DiagonalExpansion
open scoped Classical

variable {n : ℕ}

/-- The trace τ_4. -/
def tr4 (T : Matrix (Fin n) (Fin n) ℝ) : ℝ := ((T.transpose * T) ^ 2).trace

/-- 𝒫(1)/G(1) = 1 - v (2 + α + 3 v) / (12 n) + O(m/n^3 + τ_4/n). -/
theorem ratio {A r : ℝ} (A0 : 0 < A) (r0 : 0 < r) (r1 : r < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (T : Matrix (Fin n) (Fin n) ℝ) (α : ℝ),
    1 ≤ m → Good T m A r → Bin T m α → 0 ≤ α → α ≤ A → |α - 1| ≤ A →
      0 < Gf T 1 ∧ 0 ≤ tr4 T ∧ tr4 T ≤ α * m / n ∧
      |pf T / Gf T 1 - 1 + α * m / n * (2 + α + 3 * (α * m / n)) / (12 * n)| ≤ C * (m / n ^ 3 + tr4 T / n) := by
  obtain ⟨c, c0, hc⟩ := main_pos A0 r0 r1
  set k := 1 / (1 - r ^ 2) with hk
  have r2 : r ^ 2 < 1 := by nlinarith
  have k0 : 0 < k := by have : 0 < 1 - r ^ 2 := by linarith
                        positivity
  set K := 20 * (|cst A r ((1 + r) / (2 * r))| + A) * (1 + (1 / (1 - r)) ^ 2) * (1 + 2 * A) * 2 with hK
  have K0 : 0 < K := by positivity
  refine ⟨c + K + (k * (2 * A + k * A) + 3 * k ^ 2), by positivity, ?_⟩
  intro n m T α hm H Hb α0 αA α1
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast H.mn
  obtain ⟨μ, hμ, tr, G0, -, dd⟩ := spectrum r0 r1 H.op
  obtain ⟨b1, G1⟩ := hc n m T hm H
  have t2 : ∑ l, μ l = α * m / n := by
    have h := tr 1
    simp only [pow_one] at h
    rw [← h, ← T_sum_sq H Hb, Matrix.trace, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun i _ => by rw [Matrix.transpose_apply]; ring
  have t4e : ∑ l, μ l ^ 2 = tr4 T := (tr 2).symm
  set v := α * m / n with hv
  have v0 : 0 ≤ v := by positivity
  have vA : v ≤ A := by
    have : v ≤ α := by rw [hv, div_le_iff₀ hn]; gcongr
    linarith
  have τ0 : 0 ≤ tr4 T := by rw [← t4e]; positivity
  have τv : tr4 T ≤ v := by
    rw [← t4e, ← t2]; refine sum_le_sum fun l _ => ?_
    have := (hμ l).1; have := (hμ l).2; nlinarith
  refine ⟨G0, τ0, τv, ?_⟩
  set τ := tr4 T with hτ
  -- the determinant
  have s1 : v ≤ ∑ l, μ l / (1 - μ l) ∧ ∑ l, μ l / (1 - μ l) ≤ v + k * τ := by
    rw [← t2, ← t4e, mul_sum, ← sum_add_distrib]
    exact ⟨sum_le_sum fun l _ => (scalar (hμ l).1 (hμ l).2 r2).1.1, sum_le_sum fun l _ => (scalar (hμ l).1 (hμ l).2 r2).1.2⟩
  have s2 : v ≤ ∑ l, μ l * (1 + μ l) / (1 - μ l) ^ 2 ∧ ∑ l, μ l * (1 + μ l) / (1 - μ l) ^ 2 ≤ v + 3 * k ^ 2 * τ := by
    rw [← t2, ← t4e, mul_sum, ← sum_add_distrib]
    exact ⟨sum_le_sum fun l _ => (scalar (hμ l).1 (hμ l).2 r2).2.1, sum_le_sum fun l _ => (scalar (hμ l).1 (hμ l).2 r2).2.2⟩
  set P1 := ∑ l, μ l / (1 - μ l) with hP1
  set P2 := ∑ l, μ l * (1 + μ l) / (1 - μ l) ^ 2 with hP2
  have s3 : v ^ 2 ≤ P1 ^ 2 := by gcongr; exact s1.1
  have s4 : P1 ^ 2 ≤ v ^ 2 + k * (2 * A + k * A) * τ := by
    calc P1 ^ 2 ≤ (v + k * τ) ^ 2 := by gcongr; exact v0.trans s1.1; exact s1.2
      _ = v ^ 2 + k * (2 * v + k * τ) * τ := by ring
      _ ≤ _ := by gcongr; linarith
  -- the correction
  have cr := correction H Hb α0 αA α1
  have cr' : 20 * (cst A r ((1 + r) / (2 * r)) + A) * (1 + (1 / (1 - r)) ^ 2) * (1 + t4 T) * t4 T / n ≤ K * (τ / n) := by
    rw [t4_eq]
    change _ * (1 + 2 * tr4 T) * (2 * tr4 T) / n ≤ _
    have h1 := le_abs_self (cst A r ((1 + r) / (2 * r)))
    have h2 : τ ≤ A := by linarith
    calc _ ≤ 20 * (|cst A r ((1 + r) / (2 * r))| + A) * (1 + (1 / (1 - r)) ^ 2) * (1 + 2 * A) * (2 * τ) / n := by gcongr
      _ = _ := by rw [hK]; ring
  have cr2 := cr.trans cr'
  set X := Rf (Bf T) with hX
  set E := pf T - Gf T 1 * (1 + X) - deriv (deriv (Gf T)) 1 / (2 * n) with hE
  have e : pf T / Gf T 1 - 1 + v * (2 + α + 3 * v) / (12 * n) =
      E / Gf T 1 + (X - (-(3 / 4) * (α * v + v ^ 2) / n + 2 / 3 * (α - 1) * v / n)) + ((P1 ^ 2 - v ^ 2) + (P2 - v)) / (2 * n) := by
    rw [hE, dd]; field_simp; ring
  rw [e]
  have f1 : |E / Gf T 1| ≤ c * m / n ^ 3 := by
    rw [abs_div, abs_of_pos G0]; exact (div_le_self (abs_nonneg _) G1).trans b1
  have f2 : |((P1 ^ 2 - v ^ 2) + (P2 - v)) / (2 * n)| ≤ (k * (2 * A + k * A) + 3 * k ^ 2) * (τ / n) := by
    rw [abs_of_nonneg (div_nonneg (by linarith [s2.1]) (by positivity))]
    calc _ ≤ (k * (2 * A + k * A) * τ + 3 * k ^ 2 * τ) / (1 * n) := by
          gcongr
          · linarith
          · linarith [s2.2]
          · norm_num
      _ = _ := by ring
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add f1 cr2) f2).trans ?_)
  have g1 : 0 ≤ (m : ℝ) / n ^ 3 := by positivity
  have g2 : 0 ≤ τ / n := by positivity
  have g3 : 0 ≤ k * (2 * A + k * A) + 3 * k ^ 2 := by positivity
  rw [mul_div_assoc]
  nlinarith [mul_nonneg c0.le g2, mul_nonneg K0.le g1, mul_nonneg g3 g1]

theorem log_near {x : ℝ} (h : |x| ≤ 1 / 2) : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have p : 0 < 1 + x := by linarith
  have a := Real.log_le_sub_one_of_pos p
  have b := Real.one_sub_inv_le_log_of_pos p
  have c : 1 - (1 + x)⁻¹ = x - x ^ 2 / (1 + x) := by field_simp; ring
  have d : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ p]; nlinarith [sq_nonneg x]
  rw [abs_le]; constructor
  · linarith
  · nlinarith [sq_nonneg x]

/-- The logarithm for large n. -/
theorem log_ratio {A r : ℝ} (A0 : 0 < A) (r0 : 0 < r) (r1 : r < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (T : Matrix (Fin n) (Fin n) ℝ) (α : ℝ),
    1 ≤ m → Good T m A r → Bin T m α → 0 ≤ α → α ≤ A → |α - 1| ≤ A → C ≤ n →
      0 < pf T ∧ |Real.log (pf T) - Real.log (Gf T 1) + α * m / n * (2 + α + 3 * (α * m / n)) / (12 * n)| ≤ C * (m / n ^ 3 + tr4 T / n) := by
  obtain ⟨c, c0, hc⟩ := ratio A0 r0 r1
  set K := A * (2 + 4 * A) + c * (1 + A) with hK
  have K0 : 0 < K := by positivity
  refine ⟨c + 2 * K ^ 2 + 2 * K, by positivity, ?_⟩
  intro n m T α hm H Hb α0 αA α1 hN
  obtain ⟨G0, τ0, τv, h⟩ := hc n m T α hm H Hb α0 αA α1
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast H.n1
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast H.mn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have vA : α * m / n ≤ A * m / n := by gcongr
  have vA' : α * m / n ≤ A := by
    refine vA.trans ?_; rw [div_le_iff₀ hn]; gcongr
  set v := α * m / n with hv
  have v0 : 0 ≤ v := by positivity
  set τ := tr4 T with hτ
  set x := pf T / Gf T 1 - 1 with hx
  set y := v * (2 + α + 3 * v) / (12 * n) with hy
  have hB : c * (m / n ^ 3 + τ / n) ≤ c * (1 + A) * (m / n ^ 2) := by
    have h1 : (m : ℝ) / n ^ 3 ≤ m / n ^ 2 := by gcongr; norm_num
    have h2 : τ / n ≤ A * (m / n ^ 2) := by
      calc τ / n ≤ (A * m / n) / n := by gcongr; linarith
        _ = _ := by field_simp
    calc _ ≤ c * (m / n ^ 2 + A * (m / n ^ 2)) := by gcongr
      _ = _ := by ring
  have hy1 : |y| ≤ A * (2 + 4 * A) * (m / n ^ 2) := by
    rw [abs_of_nonneg (by positivity), hy]
    calc _ ≤ (A * m / n) * (2 + A + 3 * A) / (1 * n) := by gcongr; norm_num
      _ = _ := by field_simp; ring
  have hx1 : |x| ≤ K * (m / n ^ 2) := by
    have : x = (x + y) - y := by ring
    rw [this]
    refine (abs_sub _ _).trans ((add_le_add (h.trans hB) hy1).trans (le_of_eq (by rw [hK]; ring)))
  have hx2 : |x| ≤ 1 / 2 := by
    refine hx1.trans ?_
    have h1 : K * (m / (n : ℝ) ^ 2) ≤ K * (n / n ^ 2) := by gcongr
    have h2 : K * ((n : ℝ) / n ^ 2) = K / n := by field_simp
    have h3 : K / n ≤ 1 / 2 := by rw [div_le_iff₀ hn]; nlinarith [sq_nonneg K]
    linarith
  have ex : pf T / Gf T 1 = 1 + x := by rw [hx]; ring
  have px : 0 < pf T / Gf T 1 := by rw [ex]; have := (abs_le.mp hx2).1; linarith
  have pp : 0 < pf T := by have := mul_pos px G0; rwa [div_mul_cancel₀ _ G0.ne'] at this
  refine ⟨pp, ?_⟩
  rw [← Real.log_div pp.ne' G0.ne', ex]
  have h1 := log_near hx2
  have h2 : 2 * x ^ 2 ≤ 2 * K ^ 2 * (m / n ^ 3) := by
    calc 2 * x ^ 2 = 2 * |x| ^ 2 := by rw [sq_abs]
      _ ≤ 2 * (K * (m / n ^ 2)) ^ 2 := by gcongr
      _ = 2 * K ^ 2 * (m / n ^ 3 * (m / n)) := by field_simp
      _ ≤ 2 * K ^ 2 * (m / n ^ 3 * 1) := by gcongr; rw [div_le_one hn]; exact hmn
      _ = _ := by ring
  have e : Real.log (1 + x) + y = (Real.log (1 + x) - x) + (x + y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (h1.trans h2) h).trans ?_)
  have g1 : 0 ≤ (m : ℝ) / n ^ 3 := by positivity
  have g2 : 0 ≤ τ / n := by positivity
  nlinarith [mul_nonneg (sq_nonneg K) g2, mul_nonneg K0.le g1, mul_nonneg K0.le g2]

end DiagonalLog
