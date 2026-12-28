module

public import Review.SymmWeightProof.Dense
public import Review.SymmCountLevelsProof.Upper

@[expose] public section

/-! # The choice of the density and the size of the losses -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmWeight
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

theorem rectangle_mono {β β' A B : ℝ} {s : ℕ} (hs : 1 ≤ s) (hβ : β' ≤ β) (hB : 0 ≤ B)
    (h : RectangleAt β A B s) : RectangleAt β' A B s := by
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  intro X Y _ _ _ _ C h1 h2 E h3 δ h4 h5
  obtain ⟨X', Y', a1, a2, a3, a4, a5, a6⟩ := h X Y C h1 h2 E h3 δ
    ((Real.rpow_le_rpow_of_exponent_le s1 (by linarith)).trans h4) h5
  have : B * (s:ℝ)^(1-β) ≤ B * (s:ℝ)^(1-β') :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le s1 (by linarith)) hB
  exact ⟨X', Y', a1, a2, a3, a4, a5.trans this, a6.trans this⟩

/-- What is used of large `s`. -/
structure Regime (β B : ℝ) (s : ℕ) : Prop where
  β0 : 0 < β
  β1 : β ≤ 1
  B0 : 0 ≤ B
  hs : 1 ≤ s
  rect : RectangleAt β 869 B s
  large : 4096 ≤ (s:ℝ)^β
  sq : scaleT s ^ 2 ≤ (s:ℝ)^β

theorem exists_regime {c p : ℕ} [Fact p.Prime] (hc : CharBound p c) :
    ∃ (β B : ℝ) (s₀ : ℕ), 0 < β ∧ 0 ≤ B ∧ 1 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s → Regime β B s := by
  obtain ⟨β, β0, hrect⟩ := rectangle_of_charBound hc
  obtain ⟨B₁, s₁, hR₁⟩ := hrect 869 (by norm_num)
  have m0 : 0 < min β 1 := lt_min β0 one_pos
  obtain ⟨s₂, h₂1, hs₂⟩ := eventually_scale (min β 1) 4096 m0
  refine ⟨min β 1, max B₁ 0, max s₁ s₂, m0, le_max_right _ _, le_max_of_le_right h₂1, fun s hs => ?_⟩
  have s1 : 1 ≤ s := h₂1.trans ((le_max_right _ _).trans hs)
  obtain ⟨a, b⟩ := hs₂ s ((le_max_right _ _).trans hs)
  refine ⟨m0, min_le_right _ _, le_max_right _ _, s1, ?_, a, b⟩
  refine rectangle_mono s1 (min_le_left β 1) (le_max_right _ _) ?_
  intro X Y _ _ _ _ C h1 h2 E h3 δ h4 h5
  obtain ⟨X', Y', a1, a2, a3, a4, a5, a6⟩ := hR₁ s ((le_max_left _ _).trans hs) X Y C h1 h2 E h3 δ h4 h5
  have : B₁ * (s:ℝ)^(1-β) ≤ max B₁ 0 * (s:ℝ)^(1-β) := by gcongr; exact le_max_left _ _
  exact ⟨X', Y', a1, a2, a3, a4, a5.trans this, a6.trans this⟩

/-- The density below which a choice is light. -/
def dens (β : ℝ) (s : ℕ) : ℝ := 64/(s:ℝ)^β

/-- The number of light steps for base `2^κ`. -/
def lights (β κ : ℝ) (s : ℕ) : ℕ := ⌈(κ+1)*s/Real.logb 2 (1/dens β s)⌉₊

namespace Regime
variable {β B : ℝ} {s : ℕ} (h : Regime β B s)
include h

theorem sR : (1:ℝ) ≤ s := by exact_mod_cast h.hs

theorem dens_pos : 0 < dens β s := by have := h.large; unfold dens; positivity

theorem dens_le : dens β s ≤ 1 := by
  have := h.large
  unfold dens; rw [div_le_one (by linarith)]; linarith

theorem xs : (s:ℝ)^β ≤ s := by
  calc (s:ℝ)^β ≤ (s:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h.sR h.β1
    _ = s := Real.rpow_one _

theorem rpow_neg : (s:ℝ)^(-β) = dens β s/64 := by
  unfold dens; rw [Real.rpow_neg (by linarith [h.sR])]
  have := h.large
  field_simp

theorem scale_le_quot : scaleT s ≤ s/scaleT s := by
  have := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  rw [le_div_iff₀ (by linarith), ← _root_.sq]
  exact h.sq.trans h.xs

theorem one_le_quot : 1 ≤ (s:ℝ)/scaleT s :=
  (one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)).trans h.scale_le_quot

theorem tiny : (4:ℝ)⁻¹^s ≤ dens β s^2/(32*s) := by
  have s1 := h.sR
  have x1 := h.large
  have hx := h.xs
  have k : ∀ n : ℕ, (n:ℝ)^3 ≤ 128*4^n := by
    intro n
    have : ∀ n : ℕ, n^3 ≤ 8*4^n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rcases Nat.lt_or_ge n 3 with hn | hn
        · interval_cases n <;> norm_num
        · rw [pow_succ 4 n]
          have h1 : (n+1)^3 ≤ 4*n^3 := by nlinarith [Nat.mul_le_mul hn hn, Nat.mul_le_mul (Nat.mul_le_mul hn hn) hn]
          omega
    have h2 : ((n^3 : ℕ):ℝ) ≤ ((8*4^n : ℕ):ℝ) := Nat.cast_le.2 (this n)
    push_cast at h2
    have : (0:ℝ) ≤ 4^n := by positivity
    linarith
  unfold dens
  rw [div_pow, div_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity), inv_div]
  rw [div_le_iff₀ (by norm_num)]
  calc ((s:ℝ)^β)^2*(32*s) ≤ (s:ℝ)^2*(32*s) := by gcongr
    _ = 32*(s:ℝ)^3 := by ring
    _ ≤ 32*(128*4^s) := by gcongr; exact k s
    _ = _ := by ring

theorem log_dens : β/4*scaleT s ≤ Real.logb 2 (1/dens β s) := by
  have s1 := h.sR
  have x1 := h.large
  have s0 : (0:ℝ) < s := by linarith
  have x0 : 0 < (s:ℝ)^β := by linarith
  have s2 : (2:ℝ) ≤ s := by linarith [h.xs]
  have τls : scaleT s ≤ 2*Real.logb 2 s := by
    have : Real.logb 2 ((s:ℝ)^2) = 2*Real.logb 2 s := by rw [Real.logb_pow]; norm_num
    rw [← this]; exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by nlinarith)
  have lx : Real.logb 2 ((s:ℝ)^β) = β * Real.logb 2 s := Real.logb_rpow_eq_mul_logb_of_pos s0
  have l64 : Real.logb 2 64 = 6 := by
    rw [show (64:ℝ) = 2^(6:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  have lx12 : 12 ≤ Real.logb 2 ((s:ℝ)^β) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two x0]
    calc (2:ℝ)^(12:ℝ) = 4096 := by
          rw [show (12:ℝ) = ((12:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
      _ ≤ _ := x1
  unfold dens
  rw [one_div_div, Real.logb_div x0.ne' (by norm_num), l64]
  have : β*scaleT s ≤ β*(2*Real.logb 2 s) := mul_le_mul_of_nonneg_left τls h.β0.le
  rw [lx] at lx12 ⊢; linarith

theorem lights_le {κ : ℝ} (κ0 : 0 ≤ κ) :
    (lights β κ s : ℝ) ≤ (4*(κ+1)/β+1)*(s/scaleT s) := by
  have s1 := h.sR
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have L := h.log_dens
  have b0 := h.β0
  have L0 : 0 < β/4*scaleT s := by positivity
  have := (Nat.ceil_lt_add_one (a := (κ+1)*s/Real.logb 2 (1/dens β s))
    (div_nonneg (by positivity) (by linarith))).le
  calc (lights β κ s : ℝ) ≤ (κ+1)*s/Real.logb 2 (1/dens β s) + 1 := this
    _ ≤ (κ+1)*s/(β/4*scaleT s) + s/scaleT s := add_le_add (by gcongr) h.one_le_quot
    _ = _ := by field_simp

theorem lights_small {κ : ℝ} (κ0 : 0 ≤ κ) {g : ℕ} (hg : g ≤ s) :
    (s:ℝ) * ((2:ℝ)^κ)^g * dens β s ^ lights β κ s ≤ 1 := by
  have s1 := h.sR
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have b0 := h.β0
  have L := h.log_dens
  set L' := Real.logb 2 (1/dens β s) with hL
  have L0 : 0 < L' := lt_of_lt_of_le (by positivity) L
  have l2 : (κ+1)*s ≤ L' * lights β κ s := by
    have := Nat.le_ceil ((κ+1)*s/L')
    rw [div_le_iff₀ L0] at this
    calc _ ≤ _ := this
      _ = _ := mul_comm _ _
  have e0 : dens β s = (2:ℝ)^(-L') := by
    rw [hL, one_div, Real.logb_inv, neg_neg, Real.rpow_logb two_pos (by norm_num) h.dens_pos]
  have e1 : (s:ℝ) ≤ (2:ℝ)^(s:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le
  have e2 : ((2:ℝ)^κ)^g ≤ (2:ℝ)^(κ*s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)
  have e3 : dens β s ^ lights β κ s = (2:ℝ)^(-L' * lights β κ s) := by
    rw [e0, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  calc _ ≤ (2:ℝ)^(s:ℝ) * (2:ℝ)^(κ*s) * (2:ℝ)^(-L' * lights β κ s) := by
        rw [e3]; gcongr
    _ = (2:ℝ)^((s:ℝ)+κ*s+(-L' * lights β κ s)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)

theorem log_loss : loss β B (dens β s/2) s ≤ (2:ℝ)^((5+B)*(s/scaleT s)) := by
  have s1 := h.sR
  have s0 : (0:ℝ) < s := by linarith
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have x1 := h.large
  have x0 : 0 < (s:ℝ)^β := by linarith
  have hB := h.B0
  have p1 : (s:ℝ)+2 = (2:ℝ)^(scaleT s) := (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
  have e1 : 72*(s:ℝ)^2/(dens β s/2) ≤ (2:ℝ)^(5*(s/scaleT s)) := by
    have : 72*(s:ℝ)^2/(dens β s/2) = (9/4)*((s:ℝ)^2*(s:ℝ)^β) := by unfold dens; field_simp; ring
    rw [this]
    calc (9/4)*((s:ℝ)^2*(s:ℝ)^β) ≤ (9/4)*((s:ℝ)^2*s) := by gcongr; exact h.xs
      _ ≤ ((s:ℝ)+2)^5 := by nlinarith [pow_pos s0 3, pow_pos s0 4, pow_pos s0 5, pow_pos s0 2]
      _ = (2:ℝ)^(5*scaleT s) := by
          rw [p1, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by have := h.scale_le_quot; linarith)
  have e2 : (s:ℝ)^(1-β) ≤ s/scaleT s := by
    rw [Real.rpow_sub s0, Real.rpow_one]
    have : scaleT s ≤ (s:ℝ)^β := by nlinarith [h.sq]
    gcongr
  unfold loss
  rw [add_mul, Real.rpow_add two_pos]
  exact mul_le_mul e1 (Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)) (by positivity) (by positivity)

/-- One heavy choice costs `b/2` positions, up to `O(s/T_s)` bits. -/
theorem heavy_cost {κ : ℝ} (b : ℕ) :
    Real.sqrt (2*s/dens β s * (loss β B (dens β s/2) s ^ 2 * ((2:ℝ)^κ)^b)) ≤
      (2:ℝ)^(κ*b/2 + (6+B)*(s/scaleT s)) := by
  have s1 := h.sR
  have s0 : (0:ℝ) < s := by linarith
  have x0 : 0 < (s:ℝ)^β := by linarith [h.large]
  have p1 : (s:ℝ)+2 = (2:ℝ)^(scaleT s) := (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
  have e1 : 2*(s:ℝ)/dens β s ≤ (2:ℝ)^(2*(s/scaleT s)) := by
    have : 2*(s:ℝ)/dens β s = (1/32)*(s*(s:ℝ)^β) := by unfold dens; field_simp; ring
    rw [this]
    calc (1/32)*(s*(s:ℝ)^β) ≤ (1/32)*(s*s) := by gcongr; exact h.xs
      _ ≤ ((s:ℝ)+2)^2 := by nlinarith
      _ = (2:ℝ)^(2*scaleT s) := by
          rw [p1, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by have := h.scale_le_quot; linarith)
  have l0 := loss_nonneg (β := β) (B := B) (s := s) (half_pos h.dens_pos)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ ≤ (2:ℝ)^(2*(s/scaleT s)) * (((2:ℝ)^((5+B)*(s/scaleT s)))^2 * ((2:ℝ)^κ)^b) := by
        have := h.dens_pos
        gcongr; exact h.log_loss
    _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
          ← Real.rpow_add two_pos]
        congr 1; push_cast; ring

end Regime
end FiniteMath.SymmWeight
