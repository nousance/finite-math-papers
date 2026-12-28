module

public import Review.RareZero.Rounding.Scaled
public import Review.RareZero.Mask.Basic

@[expose] public section

/-!
# Rounding for the actual ternary entry law

The coefficient outcomes have masses `rho`, `(1-rho)/2`, `(1-rho)/2`
and values `0`, `-1`, `1`. These statements cover the whole interval
`0 <= rho <= 1`; rare-zero restrictions enter later anti-concentration work.
-/

namespace RareZero
open Finset Tikhomirov
noncomputable section

variable {n : ℕ}

def ternaryThreshold (ρ : ℝ) (x : Fin n → ℝ) (L : ℝ) : ℝ :=
  Rounding.threshold (ternaryVec ρ (Fin n)) (fun v i => ternaryValue (v i)) x L

theorem ternaryThreshold_eq_sSup (ρ : ℝ) (x : Fin n → ℝ) (L : ℝ) :
    ternaryThreshold ρ x L =
      sSup {t : ℝ | 0 < t ∧ t ≤ 1 ∧ L * t < ternaryLevy ρ x t} := rfl

theorem ternaryThreshold_pos {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hL : 0 < L) (x : Fin n → ℝ) : 0 < ternaryThreshold ρ x L :=
  Rounding.threshold_pos (isLaw_ternaryVec hρ0 hρ1 (Fin n)) hL x

theorem ternaryThreshold_le_one (ρ : ℝ) (x : Fin n → ℝ) (L : ℝ) :
    ternaryThreshold ρ x L ≤ 1 := Rounding.threshold_le_one _ _ x L

theorem ternaryThreshold_le_of_upper (ρ : ℝ) (x : Fin n → ℝ) (L : ℝ)
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, a < t → t ≤ 1 → ternaryLevy ρ x t ≤ L * t) :
    ternaryThreshold ρ x L ≤ a := Rounding.threshold_le_of_upper x L ha h

theorem ternary_atom_le_of_threshold_le {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hL : 1 ≤ L) (x : Fin n → ℝ) {t : ℝ} (ht : ternaryThreshold ρ x L ≤ t) (z : ℝ) :
    prob (ternaryVec ρ (Fin n)) (fun v => ternarySum x v = z) ≤ L * t :=
  Rounding.atom_le_of_threshold_le (isLaw_ternaryVec hρ0 hρ1 (Fin n)) hL x ht z

/-- The positive nonzero-entry configuration gives the lower bound used in
the paper's threshold discussion. At `rho=1` the bound is still valid. -/
theorem min_nonzero_atom_div_le_ternaryThreshold {ρ L : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL : 0 < L) (x : Fin n → ℝ) :
    min 1 (((1 - ρ) / 2) ^ n / L) ≤ ternaryThreshold ρ x L := by
  have h := Rounding.min_weight_div_le_threshold
    (coeff := fun v i => ternaryValue (v i))
    (isLaw_ternaryVec hρ0 hρ1 (Fin n)) hL x (fun _ => some true)
  simpa only [ternaryThreshold, ternaryVec, piW, ternary_some,
    prod_const, card_univ, Fintype.card_fin] using h

/-- Full randomized rounding for the actual ternary law, with all four
properties and the same numerical constants as the Bernoulli result. -/
theorem ternary_magicVector_explicit {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (y : Fin n → ℝ) {L : ℝ} (lam : ℝ) (hL : 0 < L)
    (hyp : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob (ternaryVec ρ (Fin n)) (fun v => |ternarySum y v - lam| ≤ t) ≤ L * t) :
    ∃ Y : Fin n → ℤ,
      (∀ i, |y i - (Y i : ℝ)| ≤ 1) ∧
      (∀ t : ℝ, Real.sqrt n ≤ t →
        prob (ternaryVec ρ (Fin n))
          (fun v => |ternarySum (fun i => (Y i : ℝ)) v - lam| ≤ t) ≤ 20 * L * t) ∧
      (1 / 8 : ℝ) * ternaryLevy ρ y (Real.sqrt n) ≤
        ternaryLevy ρ (fun i => (Y i : ℝ)) (Real.sqrt n) ∧
      |∑ i, y i - ∑ i, (Y i : ℝ)| ≤ Real.sqrt (12 * n / 11) := by
  exact Rounding.magicVector_explicit (isLaw_ternaryVec hρ0 hρ1 (Fin n))
    (fun v i => abs_ternaryValue_le_one (v i)) y lam hL hyp

/-- The actual ternary version of the threshold-scaled rounding input T2_Z.
Every small-ball premise is supplied by the threshold itself. -/
theorem ternary_scaledVector_exists {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hn : 0 < n) (hL : 1 ≤ L) (x : Fin n → ℝ) :
    ∃ Y : Fin n → ℤ,
      (∀ i, |Real.sqrt n / ternaryThreshold ρ x L * x i - (Y i : ℝ)| ≤ 1) ∧
      (∀ t : ℝ, Real.sqrt n ≤ t →
        prob (ternaryVec ρ (Fin n)) (fun v => |ternarySum (fun i => (Y i : ℝ)) v| ≤ t) ≤
          20 * L * ternaryThreshold ρ x L * t / Real.sqrt n) ∧
      (1 / 8 : ℝ) * L * ternaryThreshold ρ x L ≤
        ternaryLevy ρ (fun i => (Y i : ℝ)) (Real.sqrt n) := by
  exact Rounding.zero_centered_scaledVector_exists
    (isLaw_ternaryVec hρ0 hρ1 (Fin n)) (fun v i => abs_ternaryValue_le_one (v i)) hn hL x

#print axioms ternary_magicVector_explicit
#print axioms ternary_scaledVector_exists

end
end RareZero
