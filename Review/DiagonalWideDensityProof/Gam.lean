module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Review.DiagonalWideRareProof.Size

@[expose] public section

/-! # Stirling's bounds for the Gamma function at half-integers, and the chi-square density -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalRare

/-- log Γ(x) - (x - 1/2) log x + x. -/
def hh (x : ℝ) : ℝ := Real.log (Real.Gamma x) - (x - 1 / 2) * Real.log x + x

theorem step {x : ℝ} (hx : 0 < x) : hh (x + 1) ≤ hh x ∧ hh x - 1 / (4 * x) ≤ hh (x + 1) - 1 / (4 * (x + 1)) := by
  have y0 : 0 < (x + 1) / x := by positivity
  have l1 : Real.log ((x + 1) / x) = Real.log (x + 1) - Real.log x := Real.log_div (by positivity) hx.ne'
  have g : Real.log (Real.Gamma (x + 1)) = Real.log x + Real.log (Real.Gamma x) := by
    rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
  have e : hh (x + 1) = hh x + (1 - (x + 1 / 2) * Real.log ((x + 1) / x)) := by unfold hh; rw [g, l1]; ring
  have lo := Real.le_log_one_add_of_nonneg (x := 1 / x) (by positivity)
  have up : Real.log ((x + 1) / x) ≤ ((x + 1) / x - ((x + 1) / x)⁻¹) / 2 := by
    have := Real.self_le_sinh_iff.2 (Real.log_nonneg (show 1 ≤ (x + 1) / x by rw [le_div_iff₀ hx]; linarith))
    rwa [Real.sinh_log y0] at this
  have h1 : (0 : ℝ) < x + 1 / 2 := by positivity
  have a := mul_le_mul_of_nonneg_left lo h1.le
  have b := mul_le_mul_of_nonneg_left up h1.le
  have e1 : (x + 1 / 2) * (2 * (1 / x) / (1 / x + 2)) = 1 := by field_simp; ring
  have e2 : (x + 1 / 2) * (((x + 1) / x - ((x + 1) / x)⁻¹) / 2) = 1 + (1 / (4 * x) - 1 / (4 * (x + 1))) := by field_simp; ring
  have e3 : 1 + 1 / x = (x + 1) / x := by field_simp
  rw [e1, e3] at a; rw [e2] at b
  rw [e]; constructor <;> linarith

theorem steps {x : ℝ} (hx : 0 < x) (j : ℕ) : hh (x + j) ≤ hh x ∧ hh x - 1 / (4 * x) ≤ hh (x + j) - 1 / (4 * (x + j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := step (x := x + j) (by positivity)
    rw [show x + ((j + 1 : ℕ) : ℝ) = x + j + 1 by push_cast; ring]
    exact ⟨h.1.trans ih.1, ih.2.trans h.2⟩

theorem hh_bounds : ∃ A B : ℝ, ∀ k : ℕ, 1 ≤ k → A ≤ hh (k / 2) ∧ hh (k / 2) ≤ B := by
  refine ⟨min (hh 1 - 1 / (4 * 1)) (hh (1 / 2) - 1 / (4 * (1 / 2))), max (hh 1) (hh (1 / 2)), fun k hk => ?_⟩
  rcases Nat.even_or_odd k with ⟨q, h⟩ | ⟨q, h⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q by omega)
    have := steps (x := 1) one_pos j
    have p : (0 : ℝ) < 1 / (4 * (1 + j)) := by positivity
    rw [show (k : ℝ) / 2 = 1 + j by rw [h]; push_cast; ring]
    exact ⟨(min_le_left _ _).trans (by linarith [this.2]), this.1.trans (le_max_left _ _)⟩
  · have := steps (x := 1 / 2) (by norm_num) q
    have p : (0 : ℝ) < 1 / (4 * (1 / 2 + q)) := by positivity
    rw [show (k : ℝ) / 2 = 1 / 2 + q by rw [h]; push_cast; ring]
    exact ⟨(min_le_right _ _).trans (by linarith [this.2]), this.1.trans (le_max_right _ _)⟩

/-- The density of the chi-square law with k degrees of freedom at y > 0. -/
def dens (k : ℕ) (y : ℝ) : ℝ := y ^ ((k : ℝ) / 2 - 1) * Real.exp (-(y / 2)) / (2 ^ ((k : ℝ) / 2) * Real.Gamma (k / 2))

theorem dens_eq {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    dens k y = Real.exp (-(hh (k / 2) + Real.log 2 / 2)) * (√k * Real.exp (-Ch k y) / y) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have G := Real.Gamma_pos_of_pos (half_pos k0)
  have eG : Real.Gamma (k / 2) = Real.exp (Real.log (Real.Gamma (k / 2))) := (Real.exp_log G).symm
  have es : √(k : ℝ) = Real.exp (Real.log k / 2) := by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos k0]; congr 1; ring
  have ey : y⁻¹ = Real.exp (-Real.log y) := by rw [Real.exp_neg, Real.exp_log hy]
  unfold dens
  rw [eG, es, Real.rpow_def_of_pos hy, Real.rpow_def_of_pos two_pos, div_eq_mul_inv, div_eq_mul_inv _ y, ey, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold hh Ch
  rw [Real.log_div hy.ne' k0.ne', Real.log_div k0.ne' two_ne_zero]
  ring

theorem dens_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (k : ℕ) (y : ℝ), 1 ≤ k → 0 < y →
    c * (√k * Real.exp (-Ch k y) / y) ≤ dens k y ∧ dens k y ≤ C * (√k * Real.exp (-Ch k y) / y) := by
  obtain ⟨A, B, h⟩ := hh_bounds
  refine ⟨Real.exp (-(B + Real.log 2 / 2)), Real.exp (-(A + Real.log 2 / 2)), Real.exp_pos _, Real.exp_pos _, fun k y hk hy => ?_⟩
  obtain ⟨a, b⟩ := h k hk
  have p : 0 ≤ √(k : ℝ) * Real.exp (-Ch k y) / y := by positivity
  rw [dens_eq hk hy]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) p, mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) p⟩

/-- The interval of integration: x + x / √D₀ ≤ D₀ + 2u, and I(y) = O(l) on it. -/
theorem window {m l : ℕ} (hm : 200 ≤ m) (hl : m ≤ l) :
    (D0 m + uu m l) + (D0 m + uu m l) / √(D0 m) ≤ D0 m + 2 * uu m l ∧
    ∀ y, D0 m + uu m l ≤ y → y ≤ (D0 m + uu m l) + (D0 m + uu m l) / √(D0 m) → Ch (D0 m) y ≤ 32 * l := by
  have h4 : 4 ≤ m := by omega
  have hl1 : 1 ≤ l := by omega
  have u0 := uu_pos (m := m) hl1
  have mR : (200 : ℝ) ≤ m := by exact_mod_cast hm
  have mlR : (m : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨b1, b2⟩ := D0_bounds h4
  have d0 : 0 < D0 m := lt_of_lt_of_le (by positivity) b1
  have r2 := Real.sq_sqrt d0.le
  have r1 : (50 : ℝ) ≤ √(D0 m) := Real.le_sqrt_of_sq_le (by nlinarith)
  have rm : √(D0 m) ≤ m := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  set r := √(D0 m) with hr
  have mu : 2 * (m : ℝ) ≤ uu m l := by
    have : (2 : ℝ) ≤ √(l : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    unfold uu; nlinarith
  have w : (D0 m + uu m l) / r ≤ uu m l := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  refine ⟨by linarith, fun y y1 y2 => ?_⟩
  have y0 : 0 < y := by linarith
  refine (Ch_upper d0 y0).trans ?_
  have o := (order h4 hl1).2.2
  calc (y - D0 m) ^ 2 / (2 * y) ≤ (2 * uu m l) ^ 2 / (2 * (D0 m + uu m l)) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith)
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ = 2 * (uu m l ^ 2 / (D0 m + uu m l)) := by field_simp
    _ ≤ _ := by linarith

end DiagonalRare
