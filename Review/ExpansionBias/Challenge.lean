module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.Bias

open Finset Filter Module Real Topology
open scoped Classical

/-!
# Rare zeros, sign bias and orientation averages

V is the allowed real space for one column. A coordinate is active when
varying it alone can change acceptance. The ambient dimension m may vary
independently of the number n of columns. All constants below are uniform
over the spaces with at most S active coordinates and positive fair mass.
-/

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m k : ℕ}

def active (V : Space m) : Finset (Fin m) :=
  univ.filter fun i => Pi.single i (1 : ℝ) ∉ V

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

def accepted (V : Space m) : Finset (Fin m → Bool) :=
  univ.filter fun y => signs y ∈ V

def fair (V : Space m) : ℝ := ((accepted V).card : ℝ) / 2^m

/-- The bit at the forced label is ignored. Its two choices preserve
the original denominator 2^m for the acceptance probability. -/
def zeroFair (V : Space m) (i : Fin m) : ℝ :=
  (((univ : Finset (Fin m → Bool)).filter fun y =>
    Function.update (signs y) i 0 ∈ V).card : ℝ) / 2^m

def gain (V : Space m) : ℝ := ∑ i ∈ active V, zeroFair V i / fair V

/-- Four times the sum of conditional pair correlations of fair signs. -/
def sigma (V : Space m) : ℝ :=
  4 * (∑ y ∈ accepted V, ∑ i ∈ active V, ∑ j ∈ active V with i < j,
    signs y i * signs y j) / (accepted V).card

/-- The entry probabilities are listed in the order zero, plus, minus. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1 - ρ) * (1/2 + δ), (1 - ρ) * (1/2 - δ)]

def ternary (y : Fin m → Fin 3) : Fin m → ℝ := fun i => ![(0 : ℝ), 1, -1] (y i)

/-- The probability that one iid ternary column belongs to V. -/
def mass (ρ δ : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3, if ternary y ∈ V then ∏ i, entry ρ δ (y i) else 0

def exponent (V : Space m) (lam ξ : ℝ) : ℝ :=
  (gain V - (active V).card) * lam + sigma V * ξ

/-! ## Signed blocks and their one-dimensional extensions -/

/-- B maps labels to blocks. The vector o fixes their relative signs. -/
def copies (B : Fin m → Fin k) (o : Fin m → Bool) : Space m :=
  Submodule.span ℝ (Set.range (fun u : Fin k → ℝ =>
    fun i => signs o i * u (B i)))

def sizes (B : Fin m → Fin k) (j : Fin k) : ℕ :=
  (univ.filter fun i => B i = j).card

/-- Fix the sign at the chosen representative of each block. -/
abbrev Orientations (r : Fin k → Fin m) :=
  {o : Fin m → Bool // ∀ j, o (r j) = true}

/-- An extra direction enlarges a copy space W by one dimension using
ternary vectors. Its accepted signs span only W. -/
def Marked (W V : Space m) : Prop :=
  W ≤ V ∧ finrank ℝ V = finrank ℝ W + 1 ∧
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1} = V ∧
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧ ∀ i, x i = 1 ∨ x i = -1} = W ∧ gain V = 2

/-- Count a choice of middle label, or a distinguished pair and a split
of a different block. The formula uses the original labelled blocks. -/
def directions (l : Fin k → ℕ) : ℕ :=
  (∑ j, l j * (2^(l j - 2) - 1)) +
    ∑ i, if l i = 2 then ∑ j ∈ univ.erase i, (2^l j - 2) else 0

def factor (l : ℕ) (ξ : ℝ) : ℝ :=
  (∑ i ∈ range (l + 1), (l.choose i : ℝ) *
    exp (2 * ξ * (((l : ℝ) - 2 * i)^2 - l))) / 2^l

/-- The true linear and quadratic terms of the mass and its logarithm.
A single explicit radius and remainder bound work for all orientations. -/
theorem taylor (S : ℕ) :
    let B := (16 : ℝ)^S
    ∀ (m : ℕ) (V : Space m), (active V).card ≤ S → 0 < fair V →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ + δ^2 ≤ min (1/4) (1 / (2 * B)) →
      let E := ρ^2 + ρ * δ^2 + δ^4
      fair V / 2 ≤ mass ρ δ V ∧
      |mass ρ δ V / fair V - (1 + exponent V ρ (δ^2))| ≤ 2 * B * E ∧
      |log (mass ρ δ V / fair V) - exponent V ρ (δ^2)| ≤ (4 * B^2 + 2 * B) * E := by
  sorry

/-- With nρ bounded by a multiple of log n and nδ² bounded by T,
the scaled log error and the relative error in the nth power vanish
uniformly, even when the dimension and orientation vary with n. -/
theorem logarithmic_window (S : ℕ) (T L ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (V : Space m), (active V).card ≤ S → 0 < fair V →
      ∀ ρ δ : ℝ, 0 ≤ ρ → (n : ℝ) * ρ ≤ L * log n → (n : ℝ) * δ^2 ≤ T →
        let E := exponent V (n * ρ) (n * δ^2)
        0 < mass ρ δ V ∧
        |(n : ℝ) * log (mass ρ δ V / fair V) - E| ≤ ε ∧
        |mass ρ δ V ^ n / (fair V ^ n * exp E) - 1| ≤ ε := by
  sorry

/-- The orientation effect can be absorbed into one constant before log n. -/
theorem early (S : ℕ) (T : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (V : Space m),
      (active V).card ≤ S → 0 < fair V → ∀ ρ δ : ℝ,
      0 ≤ ρ → (n : ℝ) * ρ ≤ log n → (n : ℝ) * δ^2 ≤ T →
        fair V ^ n * exp ((gain V - (active V).card) * (n * ρ)) / M ≤ mass ρ δ V ^ n ∧
        mass ρ δ V ^ n ≤ M * fair V ^ n * exp ((gain V - (active V).card) * (n * ρ)) := by
  sorry

/-- Beyond log n an arbitrarily small multiple of nρ absorbs both the
logarithmic remainder and the bounded orientation effect. -/
theorem late (S : ℕ) (T ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (V : Space m),
      (active V).card ≤ S → 0 < fair V → ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ w → log n ≤ (n : ℝ) * ρ → (n : ℝ) * δ^2 ≤ T →
        fair V ^ n * exp (((gain V - (active V).card) - ε) * (n * ρ)) ≤ mass ρ δ V ^ n ∧
        mass ρ δ V ^ n ≤ fair V ^ n * exp (((gain V - (active V).card) + ε) * (n * ρ)) := by
  sorry

/-- Losing a single trial changes the power by at most a bounded factor. -/
theorem adjacent (S : ℕ) (T : ℝ) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (V : Space m),
      (active V).card ≤ S → 0 < fair V → ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ w → (n : ℝ) * δ^2 ≤ T →
        1 ≤ mass ρ δ V ^ (n - 1) / mass ρ δ V ^ n ∧
        mass ρ δ V ^ (n - 1) / mass ρ δ V ^ n ≤ 2 * 2^S := by
  sorry

/-- The limiting factor at any fixed logarithmic slope. -/
theorem centered {V : Space m} {a y ξ : ℝ} {ρ δ : ℕ → ℝ}
    (hf : 0 < fair V) (hr : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - a * log n) atTop (𝓝 y))
    (hd : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 ξ)) :
    Tendsto (fun n : ℕ => mass (ρ n) (δ n) V ^ n /
      (fair V ^ n * (n : ℝ) ^ (a * (gain V - (active V).card))))
      atTop (𝓝 (exp (exponent V y ξ))) := by
  sorry

/-- Average exp(σξ) over the signed systems after exponentiation. The
bound holds uniformly over every nonempty family of a common size, gain
and fair mass, regardless of the number of orientations in the family. -/
theorem family_average (S : ℕ) (T L ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → (n : ℝ) * ρ ≤ L * log n → (n : ℝ) * δ^2 ≤ T →
      ∀ (m s : ℕ) (F : Finset (Space m)) (b g : ℝ), F.Nonempty → s ≤ S → 0 < b →
        (∀ V ∈ F, fair V = b ∧ (active V).card = s ∧ gain V = g) →
        let A := (∑ V ∈ F, exp (sigma V * (n * δ^2))) / F.card
        let Y := b^n * exp ((g - s) * (n * ρ)) * A
        exp (-(4 * (S : ℝ)^2 * T)) ≤ A ∧ A ≤ exp (4 * (S : ℝ)^2 * T) ∧
          |(∑ V ∈ F, mass ρ δ V ^ n) / F.card - Y| ≤ ε * Y := by
  sorry

/-- For copies the orientation average is the product of explicit
binomial factors. It stays bounded above and away from zero. -/
theorem copy_average (S : ℕ) (T L ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → (n : ℝ) * ρ ≤ L * log n → (n : ℝ) * δ^2 ≤ T →
      ∀ (m k : ℕ) (B : Fin m → Fin k) (r : Fin k → Fin m), (∀ j, B (r j) = j) →
        let s := (active (copies B (fun _ => true))).card
        s ≤ S →
        let A := ∏ j, factor (sizes B j) (n * δ^2)
        let Y := ((2 : ℝ)^k / 2^m)^n * exp (-(s : ℝ) * (n * ρ)) * A
        exp (-(4 * (S : ℝ)^2 * T)) ≤ A ∧ A ≤ exp (4 * (S : ℝ)^2 * T) ∧
          |(∑ o : Orientations r, mass ρ δ (copies B o.val) ^ n) / 2^(m - k) - Y| ≤ ε * Y := by
  sorry

/-- Sum once over each distinct marked extension before averaging over
the parent orientations. The same product occurs, multiplied by the
direction count and with the shifted exponent for gain two. -/
theorem marked_average (S : ℕ) (T L ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → (n : ℝ) * ρ ≤ L * log n → (n : ℝ) * δ^2 ≤ T →
      ∀ (m k : ℕ) (B : Fin m → Fin k) (r : Fin k → Fin m), (∀ j, B (r j) = j) →
        let s := (active (copies B (fun _ => true))).card
        s ≤ S →
        ∃ F : Orientations r → Finset (Space m),
          (∀ o V, V ∈ F o ↔ Marked (copies B o.val) V) ∧
          (∀ o, (F o).card = directions (sizes B)) ∧
          let A := ∏ j, factor (sizes B j) (n * δ^2)
          let Y := ((2 : ℝ)^k / 2^m)^n * exp ((2 - (s : ℝ)) * (n * ρ)) *
            ((directions (sizes B) : ℝ) * A)
          |(∑ o : Orientations r, ∑ V ∈ F o, mass ρ δ V ^ n) / 2^(m - k) - Y| ≤ ε * Y := by
  sorry

end FiniteMath.Boundary.Verification.Bias
end
