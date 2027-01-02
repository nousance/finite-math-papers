module

public import Review.NearFair.CircuitMass
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Unequal coefficients give a quarter-cube bound

This is the counting mechanism of third-scale.md Lemma 1.5(a). After fixing
all but two coordinates, two nonzero coefficients of unequal magnitude give
four distinct possible sums. Thus at most one of the four completions can
annihilate any prescribed shift. The bound is uniform in that shift.
-/

namespace NearFair

open Finset Tikhomirov
open scoped Classical

noncomputable section

def signReal (b : Bool) : ℝ := if b then 1 else -1

theorem weighted_sign_pair_injective {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hminus : a ≠ b) (hplus : a ≠ -b) :
    Function.Injective (fun x : Bool × Bool => a * signReal x.1 + b * signReal x.2) := by
  rintro ⟨x, y⟩ ⟨u, v⟩ h
  cases x <;> cases y <;> cases u <;> cases v
  all_goals norm_num [signReal] at h
  all_goals first
    | rfl
    | exact False.elim (ha (by linarith))
    | exact False.elim (hb (by linarith))
    | exact False.elim (hminus (by linarith))
    | exact False.elim (hplus (by linarith))

theorem weighted_sign_pair_injective_of_abs_ne {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : |a| ≠ |b|) :
    Function.Injective (fun x : Bool × Bool => a * signReal x.1 + b * signReal x.2) := by
  apply weighted_sign_pair_injective ha hb
  · intro h
    exact hab (congrArg abs h)
  · intro h
    exact hab (by rw [h, abs_neg])

/-- The last `m` coordinates after the two selected coefficients. -/
def afterTwo {m : ℕ} (x : Fin (m + 2) → Bool) : Fin m → Bool :=
  fun i => x i.succ.succ

/-- Any shift depending on the remaining coordinates is allowed. -/
def twoCoefficientZero {m : ℕ} (a b : ℝ) (shift : (Fin m → Bool) → ℝ)
    (x : Fin (m + 2) → Bool) : Prop :=
  a * signReal (x 0) + b * signReal (x ((0 : Fin (m + 1)).succ)) + shift (afterTwo x) = 0

theorem zeroPatterns_restriction_injective {m : ℕ} {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : |a| ≠ |b|)
    (shift : (Fin m → Bool) → ℝ) :
    Function.Injective (fun x : {x : Fin (m + 2) → Bool // twoCoefficientZero a b shift x} =>
      afterTwo x.val) := by
  intro x y htail
  have htail' : afterTwo x.val = afterTwo y.val := htail
  have hx : a * signReal (x.val 0) + b * signReal (x.val ((0 : Fin (m + 1)).succ)) +
      shift (afterTwo x.val) = 0 := x.property
  have hy : a * signReal (y.val 0) + b * signReal (y.val ((0 : Fin (m + 1)).succ)) +
      shift (afterTwo y.val) = 0 := y.property
  rw [htail'] at hx
  have hp : (x.val 0, x.val ((0 : Fin (m + 1)).succ)) =
      (y.val 0, y.val ((0 : Fin (m + 1)).succ)) :=
    weighted_sign_pair_injective_of_abs_ne ha hb hab (by linarith)
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero => exact congrArg Prod.fst hp
  | succ i =>
    cases i using Fin.cases with
    | zero => exact congrArg Prod.snd hp
    | succ i => exact congrFun htail i

/-- Uniform quarter-cube bound, with an arbitrary tail-dependent shift. -/
theorem twoCoefficientZero_card_le {m : ℕ} {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : |a| ≠ |b|)
    (shift : (Fin m → Bool) → ℝ) :
    ((univ : Finset (Fin (m + 2) → Bool)).filter (twoCoefficientZero a b shift)).card ≤ 2 ^ m := by
  have h := Fintype.card_le_of_injective _ (zeroPatterns_restriction_injective ha hb hab shift)
  simpa [Fintype.card_subtype] using h

/-- The counting lemma transferred to any Bernoulli bias. -/
theorem twoCoefficientZero_mass_le {m : ℕ} {a b p h : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : |a| ≠ |b|)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h)
    (shift : (Fin m → Bool) → ℝ) :
    columnMass p (twoCoefficientZero a b shift) ≤ (2 : ℝ) ^ m * h ^ (m + 2) := by
  have hh : 0 ≤ h := hp0.trans hph
  have hcount := twoCoefficientZero_card_le ha hb hab shift
  have hcast : (((univ : Finset (Fin (m + 2) → Bool)).filter
      (twoCoefficientZero a b shift)).card : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast hcount
  calc
    columnMass p (twoCoefficientZero a b shift) ≤
        (((univ : Finset (Fin (m + 2) → Bool)).filter
          (twoCoefficientZero a b shift)).card : ℝ) * h ^ (m + 2) := by
      simpa using columnMass_le_card_mul_pow hp0 hp1 hph hqh (twoCoefficientZero a b shift)
    _ ≤ (2 : ℝ) ^ m * h ^ (m + 2) := mul_le_mul_of_nonneg_right hcast (pow_nonneg hh _)

end

end NearFair
