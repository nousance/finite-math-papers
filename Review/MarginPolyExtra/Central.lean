module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Review.MarginPolyExtra.Radial

@[expose] public section

/-! # The binomial mass and the normalization from dense enumeration -/

noncomputable section
namespace MarginPoly.Sharp
open Finset MarginCost MarginGood MeasureTheory Filter
open scoped Real Classical Topology

variable {p η : ℝ} {n d : ℕ}

/-- A telescoping consequence of Robbins' estimate. -/
lemma robbins (hn : 0 < n) :
    Real.log (Stirling.stirlingSeq n) ≤ Real.log (√π) + 1 / n := by
  have conv := (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have lim : Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq m) - 1 / m)
      atTop (𝓝 (Real.log (√π))) := by
    simpa [Function.comp_def] using conv.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply sub_le_iff_le_add.1
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop n] with m nm
  induction m, nm using Nat.le_induction with
  | base => exact le_rfl
  | succ m nm ih =>
    have m0 : (0 : ℝ) < m := by exact_mod_cast hn.trans_le nm
    have a : 1 / (12 * (m : ℝ) * (m + 1)) ≤ 1 / (m : ℝ) - 1 / (m + 1 : ℕ) := by
      push_cast
      have : 1 / (m : ℝ) - 1 / (m + 1 : ℝ) = 1 / (m * (m + 1)) := by field_simp; ring
      rw [this]; exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    linarith [Stirling.log_stirlingSeq_sdiff_le m]

def mass (p : ℝ) (n d : ℕ) := (n.choose d : ℝ) * MarginLower.rowWeight p n d

lemma mass_pos (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (hd : (d : ℝ) = p * n) :
    0 < mass p n d := by
  have b : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos (degree_le (by linarith : p ≤ 1) hd)
  unfold mass
  rw [weight_exp (by linarith : 0 < p) (by linarith) hd]
  positivity

/-- Uniform O(1/n) relative precision for the central binomial mass. -/
theorem mass_width (hn : 0 < n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (hd : (d : ℝ) = p * n) :
    (width p n)⁻¹ ≤ Real.exp ((2 / η) / n) * mass p n d := by
  have nr : (0 : ℝ) < n := by exact_mod_cast hn
  have p0 := hη.trans_le p1
  have p3 : p < 1 := by linarith
  have a : η * n ≤ (d : ℝ) := by rw [hd]; gcongr
  have b : η * n ≤ ((n - d : ℕ) : ℝ) := by
    rw [Nat.cast_sub (degree_le p3.le hd), hd]
    nlinarith
  have d0 : 0 < d := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) a)
  have nd0 : 0 < n - d := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) b)
  have cen := central_width d0 nd0
  rw [Nat.add_sub_of_le (degree_le p3.le hd), show (d : ℝ) / n = p by rw [hd]; field_simp] at cen
  have eq : central n d = mass p n d := by
    rw [MarginEntropy.central_eq p0 p3 hn (degree_le p3.le hd) hd, mass, weight_exp p0 p3 hd]
  rw [eq] at cen
  have m0 := mass_pos hη p1 p2 hd
  have w0 := width_pos hη p1 p2 hn
  have s0 := stirling_pos hn
  have a0 := stirling_pos d0
  have b0 := stirling_pos nd0
  have pi0 := Real.pi_pos
  have e := congrArg Real.log cen
  rw [Real.log_mul m0.ne' w0.ne', Real.log_div (by positivity) (by positivity),
      Real.log_mul s0.ne' (by positivity), Real.log_mul a0.ne' b0.ne'] at e
  have d1 := robbins d0
  have d2 := robbins nd0
  have u1 := one_div_le_one_div_of_le (by positivity : 0 < η * n) a
  have u2 := one_div_le_one_div_of_le (by positivity : 0 < η * n) b
  have eq' : 2 / η / (n : ℝ) = 2 * (1 / (η * n)) := by field_simp
  have l0 := Real.log_le_log (Real.sqrt_pos.2 pi0) (Stirling.sqrt_pi_le_stirlingSeq hn.ne')
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_inv,
    Real.log_mul (by positivity) m0.ne', Real.log_exp]
  linarith

lemma tables_eq (n d : ℕ) :
    total n d = MarginPairs.tables (fun _ : Fin n => d) (fun _ : Fin n => d) := by
  rw [← MarginPairs.tables_reg]
  simp only [MarginLowRank.Answer.reg_same, total]

lemma square_width (hn : 0 < n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) :
    η * n ≤ width p (n * n) := by
  have v := variance_lower hη p1 p2
  have c : η ^ 2 ≤ 2 * π * (p * (1 - p)) := by
    have a := mul_le_mul_of_nonneg_left v Real.pi_pos.le
    nlinarith [Real.pi_gt_three]
  unfold width
  rw [Real.le_sqrt (by positivity) (by
    have : 0 < p * (1 - p) := lt_of_lt_of_le (by positivity) v
    positivity)]
  push_cast
  rw [mul_pow, ← sq]
  gcongr

/-- The normalization for squares with unrestricted diagonal, on the lower side. -/
theorem denom_mass (cgm : MarginPairs.DenseEnumeration) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → (d : ℝ) = p * n →
      (Real.exp (-3) * η) * n * mass p n d ^ n ≤ denom n d := by
  obtain ⟨N₁, H⟩ := MarginPairs.enum_log cgm one_pos hη one_pos 0
  obtain ⟨N₂, G⟩ := MarginPairs.central_log hη one_pos
  refine ⟨max N₁ (max N₂ 1), fun n d hn p p1 p2 hd => ?_⟩
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have p0 := hη.trans_le p1
  have p3 : p < 1 := by linarith
  have b0 : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos (degree_le p3.le hd)
  have m0 := mass_pos hη p1 p2 hd
  obtain ⟨a, b⟩ := H n n (by omega) (one_mul _).le (one_mul _).le p p1 p2 d (fun _ => d) hd
    (by simp) (fun _ => by simp [hd])
  have T0 : 0 < total n d := by rw [tables_eq]; exact_mod_cast a
  rw [← tables_eq, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at b
  have hN : N₂ ≤ n * n := by nlinarith [show N₂ ≤ n by omega]
  have W := Real.log_le_log (by positivity) (square_width n0 hη p1 p2)
  rw [Real.log_mul hη.ne' nr.ne'] at W
  obtain ⟨-, g⟩ := G (n * n) (n * d) hN p p1 p2 (by push_cast; rw [hd]; ring)
  have eq : Real.log (mass p n d) = Real.log (n.choose d) - n * Real.binEntropy p := by
    rw [mass, weight_exp p0 p3 hd, Real.log_mul b0.ne' (by positivity), Real.log_exp, sub_eq_add_neg]
  have e : (n * d : ℕ) * Real.log p + (((n * n : ℕ) : ℝ) - (n * d : ℕ)) * Real.log (1 - p) =
      -(n * (n * Real.binEntropy p)) := by
    rw [MarginEntropy.entropy_eq]
    push_cast
    rw [hd]; ring
  rw [add_assoc (Real.log _), e] at g
  unfold denom
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_div T0.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) nr.ne',
    Real.log_mul (by positivity) hη.ne', Real.log_exp, Real.log_pow, Real.log_pow, eq]
  linarith [(abs_le.1 b).1, (abs_le.1 g).2]

end MarginPoly.Sharp
