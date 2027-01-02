module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

/-! Paper 2, Lemma 17.1 with the constants of its proof: the numbers `g`, `β`, `c`, `r` and `s₀`, the four conditions
on `l`, and the inequality (41) for every `l` that meets them. The intentional placeholders are confined to this
statement file. The statements were prepared by the same project as the proofs. -/

noncomputable section
namespace FiniteMath.Verification.LawScalar
open Finset Filter

/-- An alphabet of residues modulo the prime `q` with its law `w`, and the exponent `α`. -/
structure Data (ι : Type) [Fintype ι] where
  q : ℕ
  letter : ι → ZMod q
  w : ι → ℝ
  α : ℝ

section Statements
variable {ι : Type} [Fintype ι] (D : Data ι)

/-- The largest atom. -/
def Data.p : ℝ := ⨆ x, D.w x

structure Data.Valid : Prop where
  prime : D.q.Prime
  distinct : Function.Injective D.letter
  pos : ∀ x, 0 < D.w x
  sum : ∑ x, D.w x = 1
  α_pos : 0 < D.α
  α_lt : D.α < Real.log D.q / Real.log (1 / D.p)

/-- The weights `ω_x`. -/
def Data.ω (x : ι) : ℝ := D.w x / D.p
/-- The number of letters. -/
def Data.N (_ : Data ι) : ℕ := Fintype.card ι
/-- The number `g` with `p^(-α) = q^(1-g)`. -/
def Data.g : ℝ := 1 - D.α * Real.log (1 / D.p) / Real.log D.q
def Data.β : ℝ := (1 - Real.cos (2 * Real.pi / D.q)) / (2 * D.N)
def c : ℝ := 1 / 10^6
def Data.r : ℝ := (1 + ((D.q:ℝ) - 1) * Real.exp (-(D.β * c))) / D.q
def Data.s₀ : ℝ := (D.r^(-(1 / (2 * D.α))) - 1)^2 / D.N
/-- The exponent `h`. -/
def Data.h (l : ℕ) : ℝ := 1 - D.α / (2 * l)

/-- The conditions on `l` in the proof. -/
structure Data.LargeEnough (l : ℕ) : Prop where
  one : 2 * D.α ≤ l
  two : D.p^(-(D.α / l)) ≤ 2 ∧ (D.N:ℝ)^(D.α / (2 * l)) ≤ 2 ∧ (l:ℝ)^(D.α / l) ≤ 2
  three : ((D.q:ℝ) - 1) * Real.exp (-(D.β * D.s₀ * l)) ≤ (D.q:ℝ)^D.g - 1

/-- The remarks on the constants. -/
theorem constants (hD : D.Valid) : D.p^(-D.α) = (D.q:ℝ)^(1 - D.g) ∧ 0 < D.g ∧ D.g < 1 ∧ 0 < D.β ∧ 0 < D.r ∧ D.r < 1 ∧
    0 < D.s₀ := by
  sorry

/-- All large `l` meet the conditions. -/
theorem large_enough (hD : D.Valid) : ∀ᶠ l : ℕ in atTop, D.LargeEnough l := by
  sorry

/-- Lemma 17.1, the inequality (41), for every `l` that meets the conditions. -/
theorem scalar (hD : D.Valid) (l : ℕ) (hl : D.LargeEnough l) :
    3 / 4 ≤ D.h l ∧ ∀ u : ι → ℝ, (∀ x, 0 ≤ u x) → ∑ x, u x = 1 →
      1 / (D.q:ℝ) * ∑ ζ ∈ Polynomial.nthRootsFinset D.q (1:ℂ),
        ‖∑ x, ((D.ω x^(1 - D.h l) * u x^D.h l : ℝ) : ℂ) * ζ^(D.letter x).val‖^(2 * l) ≤ 1 := by
  sorry

/-- Lemma 17.1 as stated: the inequality (41) for all large `l`. -/
theorem scalar_large (hD : D.Valid) : ∀ᶠ l : ℕ in atTop, ∀ u : ι → ℝ, (∀ x, 0 ≤ u x) → ∑ x, u x = 1 →
      1 / (D.q:ℝ) * ∑ ζ ∈ Polynomial.nthRootsFinset D.q (1:ℂ),
        ‖∑ x, ((D.ω x^(1 - D.h l) * u x^D.h l : ℝ) : ℂ) * ζ^(D.letter x).val‖^(2 * l) ≤ 1 := by
  sorry

end Statements
end FiniteMath.Verification.LawScalar
