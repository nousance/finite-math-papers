module

public import Review.Tikhomirov.Levy

@[expose] public section

/-!
# The actual three-point law with a zero atom

An outcome is `none` for zero, `some false` for minus one, and `some true`
for plus one. The definitions use the same finite real weights as the
existing Tikhomirov development. They do not encode a mask coupling as an
assumption. The coupling to deleted fair signs is proved in `Decomposition`.
-/

namespace RareZero

open Finset Tikhomirov

noncomputable section

/-- One entry of the symmetric ternary law. -/
def ternary (ρ : ℝ) : Option Bool → ℝ
  | none => ρ
  | some _ => (1 - ρ) / 2

/-- The real value of the three-point outcome. -/
def ternaryValue : Option Bool → ℝ
  | none => 0
  | some b => 2 * bit b - 1

@[simp] theorem ternary_none (ρ : ℝ) : ternary ρ none = ρ := rfl

@[simp] theorem ternary_some (ρ : ℝ) (b : Bool) :
    ternary ρ (some b) = (1 - ρ) / 2 := rfl

@[simp] theorem ternaryValue_none : ternaryValue none = 0 := rfl

@[simp] theorem ternaryValue_false : ternaryValue (some false) = -1 := by
  norm_num [ternaryValue, bit]

@[simp] theorem ternaryValue_true : ternaryValue (some true) = 1 := by
  norm_num [ternaryValue, bit]

theorem abs_ternaryValue_le_one (z : Option Bool) : |ternaryValue z| ≤ 1 := by
  cases z with
  | none => norm_num
  | some b => cases b <;> norm_num

@[simp] theorem ternaryValue_eq_zero_iff (z : Option Bool) :
    ternaryValue z = 0 ↔ z = none := by
  cases z with
  | none => simp
  | some b => cases b <;> norm_num

theorem ternary_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (z : Option Bool) : 0 ≤ ternary ρ z := by
  cases z with
  | none => exact hρ0
  | some b => exact div_nonneg (sub_nonneg.mpr hρ1) (by norm_num)

theorem sum_ternary (ρ : ℝ) : ∑ z, ternary ρ z = 1 := by
  simp [Fintype.sum_option, ternary]
  ring

theorem isLaw_ternary {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsLaw (ternary ρ) :=
  ⟨ternary_nonneg hρ0 hρ1, sum_ternary ρ⟩

/-- Independent ternary entries on any finite coordinate set. -/
def ternaryVec (ρ : ℝ) (ι : Type*) [Fintype ι] : (ι → Option Bool) → ℝ :=
  piW fun _ => ternary ρ

theorem isLaw_ternaryVec {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (ι : Type*) [Fintype ι] [DecidableEq ι] : IsLaw (ternaryVec ρ ι) := by
  classical
  exact IsLaw.pi fun _ => isLaw_ternary hρ0 hρ1

/-- A linear form in independent ternary entries. -/
def ternarySum {ι : Type*} [Fintype ι] (x : ι → ℝ) (v : ι → Option Bool) : ℝ :=
  ∑ i, ternaryValue (v i) * x i

/-- The concentration function of that actual ternary linear form. -/
def ternaryLevy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (x : ι → ℝ) (t : ℝ) : ℝ :=
  levy (ternaryVec ρ ι) (ternarySum x) t

theorem ternary_le_half {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 3)
    (z : Option Bool) : ternary ρ z ≤ 1 / 2 := by
  cases z <;> simp only [ternary]
  · linarith
  · linarith

/-- In the rare-zero range the largest coordinate atom is `(1-ρ)/2`. -/
theorem ternary_le_sign_atom {ρ : ℝ} (hρ : ρ ≤ 1 / 3)
    (z : Option Bool) : ternary ρ z ≤ (1 - ρ) / 2 := by
  cases z <;> simp only [ternary]
  · linarith
  · rfl

theorem expect_ternaryValue (ρ : ℝ) : expect (ternary ρ) ternaryValue = 0 := by
  norm_num [Tikhomirov.expect, Fintype.sum_option, ternary, ternaryValue, bit]

theorem expect_ternaryValue_sq (ρ : ℝ) :
    expect (ternary ρ) (fun z => ternaryValue z ^ 2) = 1 - ρ := by
  norm_num [Tikhomirov.expect, Fintype.sum_option, ternary, ternaryValue, bit]

theorem expect_abs_ternaryValue_cube (ρ : ℝ) :
    expect (ternary ρ) (fun z => |ternaryValue z| ^ 3) = 1 - ρ := by
  norm_num [Tikhomirov.expect, Fintype.sum_option, ternary, ternaryValue, bit]

end

end RareZero
