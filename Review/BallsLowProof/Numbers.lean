module

public import Review.BallsLowProof.Upper
public import Review.BallsGumbelProof.Rates

@[expose] public section

/-! # The sizes in the one-sided upper bound -/

set_option linter.unusedSectionVars false
noncomputable section
namespace BallsLow
open Finset MeasureTheory Filter Topology
open BallsNormal (Nonaffine res)
open BallsGumbel (Q phi mills phi_pos)
open BallsGroup (Table Grouped W M Frequent places width log_top)
open BallsRows (tables env given Only Admissible level rate)
open scoped Classical

/-- The least shifted level. -/
def low (u : ℝ) : ℝ := u - Real.log (1 + u ^ 2) / u

lemma cap_low (u : ℝ) : cap u (u ^ 2) = Real.log (1 + u ^ 2) := by
  unfold cap; refine min_eq_right ?_
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + u ^ 2 by positivity); linarith

lemma low_le {u : ℝ} (hu : 0 < u) (z : ℝ) : low u ≤ u - cap u z / u := by
  unfold low; gcongr; exact min_le_right _ _

lemma Q_exp {t : ℝ} (ht : 1 ≤ t) : Q t ≤ Real.exp (-(t ^ 2 / 2)) := by
  have m := (mills (by linarith : 0 < t)).1
  refine m.trans ?_
  have p := phi_pos t
  refine (div_le_self p.le ht).trans ?_
  unfold phi
  refine mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ ?_)
  refine Real.one_le_sqrt.2 ?_
  linarith [Real.two_le_pi]

theorem numbers {h : ℕ} (hh : 1 ≤ h) (x₁ : ℝ) {s : ℝ} (hs : 0 < s) (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, -(⌈2 * Real.log (Real.log n)⌉ : ℝ) ≤ x → x ≤ x₁ →
    C ≤ level h n x ∧ 1 ≤ low (level h n x) ∧ low (level h n x) ≤ 4 * h * √(Real.log n) ∧ Q (low (level h n x)) ≤ (n : ℝ) ^ (-(h - 1 / 2) + s : ℝ) ∧
      (∀ c : ℝ, 1 ≤ c → Real.exp (-(low (level h n x) ^ 2 / c)) ≤ (n : ℝ) ^ (-((2 * h - 1) / c) + s : ℝ)) ∧ (n : ℝ) ^ (1 / 2 - s : ℝ) ≤ rate h n x := by
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨U, U1, hU⟩ := log_small (δ := s / (16 * h)) (by positivity)
  obtain ⟨U', U1', hU'⟩ := shifted (ε := 1) one_pos le_rfl
  have sq : Tendsto (fun n : ℕ => 1 / 2 * √(Real.log n)) atTop atTop := (Real.tendsto_sqrt_atTop.comp log_top).const_mul_atTop (by norm_num)
  have num := BallsGumbel.number_ge (sides := {true}) (h := h) (by simp)
  filter_upwards [level_range hh x₁ (ε := min (s / 2) 1) (by positivity), sq.eventually_ge_atTop (max C (max U (max U' 2))), log_top.eventually_ge_atTop 1, eventually_ge_atTop 1, num,
    BallsTilt.ev_log ((BallsGumbel.cst h)⁻¹ * √(2 * Real.pi) * (4 * h)) 1 (s := s / 2) (by positivity)] with n hl hq l1 n1 hc hL x x1 x2
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  obtain ⟨a1, a2, a3, a4⟩ := hl x x1 x2
  set u := level h n x with hu
  set L := Real.log n with hLd
  have uu := hq.trans a1
  have uC : C ≤ u := (le_max_left _ _).trans uu
  have uU : U ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans uu
  have uU' : U' ≤ u := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans uu
  have u2 : 2 ≤ u := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans uu
  have lo := hU' u (u ^ 2) uU' (by nlinarith)
  rw [cap_low] at lo
  change u / 2 ≤ low u ∧ low u ≤ 2 * u ∧ _ ≤ low u ^ 2 ∧ _ at lo
  obtain ⟨b1, b2, b3, -⟩ := lo
  have lg : Real.log (1 + u ^ 2) ≤ s / 8 * L := by
    have g := hU u uU
    have l0 : 0 ≤ Real.log (1 + u ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg u])
    have : s / (16 * h) * u ^ 2 ≤ s / (16 * h) * (2 * h * L) := by
      gcongr
      refine a4.trans ?_; gcongr; linarith [min_le_right (s / 2) 1]
    have e : s / (16 * h) * (2 * h * L) = s / 8 * L := by field_simp; ring
    nlinarith
  have a3' : (2 * h - 1 - s / 2) * L ≤ u ^ 2 := le_trans (by gcongr; exact min_le_left _ _) a3
  have a4' : u ^ 2 ≤ (2 * h - 1 + s / 2) * L := a4.trans (by gcongr; exact min_le_left _ _)
  have b4 : (2 * h - 1 - 3 / 4 * s) * L ≤ low u ^ 2 := by linarith
  have pw : ∀ r : ℝ, (n : ℝ) ^ r = Real.exp (r * L) := fun r => by rw [Real.rpow_def_of_pos n0, mul_comm]
  have L0 : 0 < L := by linarith
  have sL := mul_pos hs L0
  refine ⟨uC, by linarith, by linarith, ?_, fun c hc1 => ?_, ?_⟩
  · refine (Q_exp (by linarith)).trans ?_
    rw [pw, Real.exp_le_exp]; nlinarith
  · rw [pw, Real.exp_le_exp]
    have c0 : 0 < c := by linarith
    have : (2 * h - 1 - 3 / 4 * s) * L / c ≤ low u ^ 2 / c := by gcongr
    have e : (2 * h - 1 - 3 / 4 * s) * L / c = (2 * h - 1) / c * L - 3 / 4 * (s * L) / c := by ring
    have : 3 / 4 * (s * L) / c ≤ s * L := (div_le_self (by positivity) hc1).trans (by linarith)
    linarith
  · have u0 : 0 < u := by linarith
    have m := (mills u0).2
    have q0 := (Q_pos u0).le
    have q1 : phi u / u ≤ 2 * Q u := by
      refine m.trans ?_
      gcongr
      have : 1 / u ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    have q2 : (√(2 * Real.pi))⁻¹ * (n : ℝ) ^ (-(h - 1 / 2) - s / 4 : ℝ) ≤ phi u := by
      unfold phi; gcongr; rw [pw, Real.exp_le_exp]; linarith
    have ul : u ≤ 2 * h * L := by
      refine a2.trans ?_; gcongr
      exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    rw [pow_one] at hL
    have c0 := BallsGumbel.cst_pos (h := h)
    have hc' : BallsGumbel.cst h * (n : ℝ) ^ h ≤ n.choose h := by simpa [BallsGumbel.number] using hc
    have pi0 : 0 < √(2 * Real.pi) := by positivity
    have key : (√(2 * Real.pi))⁻¹ * (n : ℝ) ^ (-(h - 1 / 2) - s / 4 : ℝ) ≤ 4 * h * L * Q u := by
      refine q2.trans ?_
      rw [div_le_iff₀ u0] at q1
      calc _ ≤ 2 * Q u * u := q1
        _ ≤ 2 * Q u * (2 * h * L) := by gcongr
        _ = _ := by ring
    have p1 : (n : ℝ) ^ (1 / 2 - s : ℝ) * (n : ℝ) ^ (s / 2) ≤ (n : ℝ) ^ h * (n : ℝ) ^ (-(h - 1 / 2) - s / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add n0, ← Real.rpow_add n0]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n1) ?_
      linarith
    unfold rate
    have hp : 0 < 4 * h * L := by positivity
    have : (n : ℝ) ^ (1 / 2 - s : ℝ) * ((BallsGumbel.cst h)⁻¹ * √(2 * Real.pi) * (4 * h) * L) ≤ ((BallsGumbel.cst h)⁻¹ * √(2 * Real.pi) * (4 * h) * L) * (n.choose h * Q u) := by
      calc _ ≤ (n : ℝ) ^ (1 / 2 - s : ℝ) * (n : ℝ) ^ (s / 2) := by gcongr
        _ ≤ (n : ℝ) ^ h * (n : ℝ) ^ (-(h - 1 / 2) - s / 4 : ℝ) := p1
        _ = ((BallsGumbel.cst h)⁻¹ * √(2 * Real.pi)) * ((BallsGumbel.cst h * (n : ℝ) ^ h) * ((√(2 * Real.pi))⁻¹ * (n : ℝ) ^ (-(h - 1 / 2) - s / 4 : ℝ))) := by field_simp
        _ ≤ ((BallsGumbel.cst h)⁻¹ * √(2 * Real.pi)) * (n.choose h * (4 * h * L * Q u)) := by gcongr
        _ = _ := by ring
    rw [mul_comm] at this
    exact le_of_mul_le_mul_left this (by positivity)

end BallsLow
