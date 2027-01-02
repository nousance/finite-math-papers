module

public import Review.LawMoreProof.Transport
public import FiniteMath.FiniteLaw.JSSChords
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! The bound for the mean of the characters, and the step to a lower precision. -/

noncomputable section
namespace FiniteMath.LawSteps
open Finset
open scoped Classical

variable {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {t : ℕ}

def dist (v : ℤ_[q]) (y : ZMod (q ^ t)) : ℝ :=
  |((PadicInt.toZModPow t v * y).val : ℝ) / (q : ℝ) ^ t - round (((PadicInt.toZModPow t v * y).val : ℝ) / (q : ℝ) ^ t)|

theorem chord (α : ℝ) : 4 * |α - round α| ≤ ‖Complex.exp (2 * Real.pi * Complex.I * α) - 1‖ := by
  set β := α - round α with hβ
  have h1 : Complex.exp (2 * Real.pi * Complex.I * α) = Complex.exp (Complex.I * (2 * Real.pi * β : ℝ)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨round α, ?_⟩
    rw [hβ]
    push_cast
    ring
  have h2 : |β| ≤ 1 / 2 := abs_sub_round α
  have h3 := Real.mul_le_sin (x := Real.pi * |β|) (by positivity) (by nlinarith [Real.pi_pos])
  have h4 : 2 / Real.pi * (Real.pi * |β|) = 2 * |β| := by field_simp
  have h5 : Real.sin (Real.pi * |β|) ≤ |Real.sin (Real.pi * β)| := by
    rcases abs_choice β with h | h <;> rw [h]
    · exact le_abs_self _
    · rw [mul_neg, Real.sin_neg]
      exact neg_le_abs _
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    show 2 * Real.pi * β / 2 = Real.pi * β by ring]
  linarith

omit [Fact q.Prime] in
theorem e_eq (y : ZMod (q ^ t)) :
    e y = Complex.exp (2 * Real.pi * Complex.I * ((y.val : ℝ) / (q : ℝ) ^ t : ℝ)) := by
  unfold e
  congr 1
  push_cast
  ring

omit [Fact q.Prime] in
theorem e_std [NeZero (q ^ t)] (y : ZMod (q ^ t)) : e y = ZMod.stdAddChar y := by
  rw [e, ZMod.stdAddChar_apply, ZMod.toCircle_apply, Nat.cast_pow]

theorem phase_bounds (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (x : ι → ℤ_[q]) (s s' : ι) (h : s ≠ s') :
    (∃ c : ℝ, 0 < c ∧ ∀ (t : ℕ) (y : ZMod (q ^ t)),
      ‖φ w x y‖ ≤ Real.exp (-(c * dist (x s - x s') y ^ 2))) ∧
    ∀ (v : ℤ_[q]) (t : ℕ) (y : ZMod (q ^ (t + 1))),
      dist v (ZMod.castHom (pow_dvd_pow q t.le_succ) (ZMod (q ^ t)) y) ≤ q * dist v y := by
  have hq0 : 0 < q := (Fact.out : q.Prime).pos
  constructor
  · refine ⟨4 * min (w s) (w s'), mul_pos (by norm_num) (lt_min (hw s) (hw s')), fun t y => ?_⟩
    have : NeZero (q ^ t) := ⟨(pow_pos hq0 t).ne'⟩
    have hz (i : ι) : ‖e (PadicInt.toZModPow t (x i) * y)‖ = 1 := by
      rw [e_std, ZMod.stdAddChar_apply]
      exact Circle.norm_coe _
    have hR : 4 * dist (x s - x s') y ≤
        ‖e (PadicInt.toZModPow t (x s) * y) - e (PadicInt.toZModPow t (x s') * y)‖ := by
      have h1 := chord (((PadicInt.toZModPow t (x s - x s') * y).val : ℝ) / (q : ℝ) ^ t)
      rw [← e_eq] at h1
      refine h1.trans (le_of_eq ?_)
      have h2 : e (PadicInt.toZModPow t (x s) * y) =
          e (PadicInt.toZModPow t (x s - x s') * y) * e (PadicInt.toZModPow t (x s') * y) := by
        rw [e_std, e_std, e_std, ← AddChar.map_add_eq_mul, map_sub]
        congr 1
        ring
      have h3 : e (PadicInt.toZModPow t (x s) * y) - e (PadicInt.toZModPow t (x s') * y) =
          (e (PadicInt.toZModPow t (x s - x s') * y) - 1) * e (PadicInt.toZModPow t (x s') * y) := by
        rw [h2]
        ring
      rw [h3, norm_mul, hz, mul_one]
    have hgap := JSS.weighted_chord_gap w (fun i => e (PadicInt.toZModPow t (x i) * y)) hw hs hz h
      (show 0 ≤ 4 * dist (x s - x s') y from mul_nonneg (by norm_num) (abs_nonneg _)) hR
    refine hgap.trans (le_trans (le_of_eq ?_) (Real.add_one_le_exp _))
    ring
  · intro v t y
    set N := PadicInt.toZModPow (t + 1) v * y with hN
    have : NeZero (q ^ t) := ⟨(pow_pos hq0 t).ne'⟩
    have : NeZero (q ^ (t + 1)) := ⟨(pow_pos hq0 _).ne'⟩
    have hval : (PadicInt.toZModPow t v * ZMod.castHom (pow_dvd_pow q t.le_succ) (ZMod (q ^ t)) y).val =
        N.val % q ^ t := by
      have h1 : PadicInt.toZModPow t v * ZMod.castHom (pow_dvd_pow q t.le_succ) (ZMod (q ^ t)) y =
          ZMod.castHom (pow_dvd_pow q t.le_succ) (ZMod (q ^ t)) N := by
        rw [hN, map_mul]
        congr 1
        exact (congrArg (fun f => f v) (PadicInt.zmod_cast_comp_toZModPow t (t + 1) t.le_succ)).symm
      rw [h1, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
    have hqt : (0 : ℝ) < (q : ℝ) ^ t := by positivity
    unfold dist
    rw [hval, ← hN]
    generalize N.val = k
    set α := (k : ℝ) / (q : ℝ) ^ (t + 1) with hα
    have h2 : ((k % q ^ t : ℕ) : ℝ) / (q : ℝ) ^ t = q * α - (k / q ^ t : ℕ) := by
      have h3 : (k : ℝ) = (q : ℝ) ^ t * (k / q ^ t : ℕ) + (k % q ^ t : ℕ) := by
        exact_mod_cast (Nat.div_add_mod k (q ^ t)).symm
      rw [hα, pow_succ, div_eq_iff hqt.ne', sub_mul]
      field_simp
      linarith
    refine (round_le _ ((q : ℤ) * round α - (k / q ^ t : ℕ))).trans (le_of_eq ?_)
    rw [h2]
    generalize k / q ^ t = c
    push_cast
    rw [show (q : ℝ) * α - c - (q * round α - c) =
      q * (α - round α) by ring, abs_mul, abs_of_pos hqR]

end FiniteMath.LawSteps
