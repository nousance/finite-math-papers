module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.Windows

open Filter Finset Module Real Topology
open scoped Classical

/-! # Rank remainders and the three leading families

A space V is the allowed space of a column. Its codimension is the
number of independent relations. Images of finite sets remove repeats,
so each distinct labelled space contributes once.
-/

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

def letters (y : Fin m → Fin 3) : Fin m → ℝ := fun i => ![(0:ℝ),1,-1] (y i)

/-- All subspaces spanned by subsets of the given grid. -/
def gridSpaces {α : Type} [Fintype α] (v : α → Fin m → ℝ) : Finset (Space m) :=
  (univ : Finset (Finset α)).image fun S : Finset α => Submodule.span ℝ (v '' (S : Set α))

def accepted (V : Space m) : Finset (Fin m → Bool) :=
  univ.filter fun y => signs y ∈ V

def signSpan (V : Space m) : Space m :=
  Submodule.span ℝ (signs '' (accepted V : Set (Fin m → Bool)))

def fair (V : Space m) : ℝ := ((accepted V).card : ℝ) / 2^m

def active (V : Space m) : Finset (Fin m) :=
  univ.filter fun i => Pi.single i (1:ℝ) ∉ V

/-- The bit at i is ignored when forcing a zero. Both choices of that
bit are counted, so the denominator is the original accepted count. -/
def gain (V : Space m) : ℝ :=
  ∑ i ∈ active V, (((univ : Finset (Fin m → Bool)).filter fun y =>
    Function.update (signs y) i 0 ∈ V).card : ℝ) / (accepted V).card

def cutoff (d : ℕ) : ℝ := (1/2:ℝ)^(d+1)

def multiplicity (j : ℕ) : ℝ := if j = 0 then 2 else 1

/-- The terms strictly above half the leading mass. -/
def strict (m d : ℕ) : Finset (Space m) :=
  (gridSpaces signs).filter fun V => finrank ℝ V + d = m ∧ cutoff d < fair V

/-- Signed copy systems attain the maximal sign count at defect d+1. -/
def copies (m d : ℕ) : Finset (Space m) :=
  (gridSpaces signs).filter fun W =>
    finrank ℝ W + (d+1) = m ∧ (accepted W).card = 2 ^ finrank ℝ W

/-- The sign-spanned spaces of defect d at the cutoff. -/
def spanned (m d : ℕ) : Finset (Space m) :=
  (gridSpaces signs).filter fun V => finrank ℝ V + d = m ∧ fair V = cutoff d

/-- The third family consists of ternary extensions of copy systems.
The sign span recovers the unique parent, and the extension adds one
dimension without adding a sign word. -/
def directions (m d : ℕ) : Finset (Space m) :=
  (gridSpaces letters).filter fun V =>
    finrank ℝ V + d = m ∧ signSpan V ∈ copies m d ∧ gain V = 2

/-- The two sign-spanned leading families and the gain-two extensions. -/
def leaders (m d : ℕ) : Finset (Space m) :=
  ((spanned m d).filter fun V => (active V).card = 2*d+4) ∪
  ((spanned m d).filter fun V => (active V).card = 2*d+3 ∧ gain V = 3/2) ∪
  directions m d

def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

def mass (ρ δ : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3, if letters y ∈ V then ∏ i, entry ρ δ (y i) else 0

def rankProbability (m n : ℕ) (ρ δ : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ x : Fin n → Fin m → Fin 3,
    let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => letters (x j) i
    if P A.rank then ∏ j, ∏ i, entry ρ δ (x j i) else 0

def strictTerms (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  multiplicity j * ∑ V ∈ strict (n-j) d, mass ρ δ V ^ n

def tailR (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  rankProbability (n-j) n ρ δ (fun r => r+d ≤ n-j) - strictTerms d j n ρ δ

def pointR (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  rankProbability (n-j) n ρ δ (fun r => r+d = n-j) - strictTerms d j n ρ δ

/-- The positive leading sum Tₙ uses each space's actual column mass. -/
def leading (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  multiplicity j * ∑ V ∈ leaders (n-j) d, mass ρ δ V ^ n

/-- On s fixed labels, use exactly the directions active on all of them. -/
def coefficient (d s : ℕ) : ℝ :=
  (((directions s d).filter fun V => active V = univ).card : ℝ) / s.factorial

def P (d : ℕ) (x : ℝ) : ℝ :=
  ∑ s ∈ Icc (d+2) (2*d+2), coefficient d s * x^s

def L (d : ℕ) : ℝ := if 2 ≤ d then 2 / (3 * ((d-2).factorial:ℝ)) else 0

def U (d : ℕ) : ℝ := 2 / (3 * ((d-1).factorial:ℝ))

/-- Right hand side of (18.1), with l the mean number of zeros per row. -/
def profile (d n : ℕ) (l : ℝ) : ℝ :=
  let x := (n:ℝ) * exp (-l)
  L d * x^(2*d+4) + U d * x^(2*d+3) * exp (3*l/2) + exp (2*l) * P d x

/-- Theorem 14, with a single positive leading sum and a uniform relative
error for the tail and the point. The power improves to one for defect one. -/
theorem relative (d j : ℕ) (hd : 0 < d) (hj : 2 ≤ d+j) (T : ℝ) :
    let r : ℝ := if d = 1 then 1 else 1/3
    ∃ K w : ℝ, 0 < K ∧ 0 < w ∧ w ≤ 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
        0 < leading d j n ρ δ ∧
        |tailR d j n ρ δ / leading d j n ρ δ - 1| ≤ K * (n:ℝ)^(-r) ∧
        |pointR d j n ρ δ / leading d j n ρ δ - 1| ≤ K * (n:ℝ)^(-r) := by
  sorry

/-- At the second window for defect two the leading relative error has
coefficient exactly one. -/
theorem sharpness (j : ℕ) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n = (2/3)*log n) :
    Tendsto (fun n : ℕ => (tailR 2 j n (ρ n) 0 / leading 2 j n (ρ n) 0 - 1) /
      (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (pointR 2 j n (ρ n) 0 / leading 2 j n (ρ n) 0 - 1) /
      (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 1) := by
  sorry

/-- The degree range, its endpoint coefficients and the first two
transition polynomials. Every intermediate size contributes. -/
theorem marked_polynomial :
    (∀ d s : ℕ, 1 ≤ d → d+2 ≤ s → s ≤ 2*d+2 → 0 < coefficient d s) ∧
    (∀ d s : ℕ, s < d+2 ∨ 2*d+2 < s → coefficient d s = 0) ∧
    (∀ d : ℕ, 1 ≤ d →
      coefficient d (d+2) = (2:ℝ)^(d+1) * (2^d - 1) / (d+1).factorial ∧
      coefficient d (2*d+2) = 2 / ((d-1).factorial:ℝ)) ∧
    (∀ x : ℝ, P 1 x = 2*x^3 + 2*x^4) ∧
    (∀ x : ℝ, P 2 x = 4*x^4 + 6*x^5 + 2*x^6) := by
  sorry

/-- Equation (18.1) holds along all zero-bias sequences with at most a
constant times log n expected zeros per row. -/
theorem central_equivalent (d j : ℕ) (hd : 0 < d) (hj : 2 ≤ d+j) {ρ : ℕ → ℝ} {A : ℝ}
    (hr : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ A*log n) :
    Tendsto (fun n : ℕ => (tailR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n)) /
      profile d n (n * ρ n)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (pointR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n)) /
      profile d n (n * ρ n)) atTop (𝓝 1) := by
  sorry

/-- The two sign-spanned families at the first center. The coefficient
of the largest family vanishes at defect one. -/
theorem first (d j : ℕ) (hd : 0 < d) (hj : 2 ≤ d+j) {ρ : ℕ → ℝ} {y : ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)*ρ n - (2/5)*log n) atTop (𝓝 y)) :
    let a := (6*(d:ℝ)+12)/5
    let z := L d * exp (-(2*(d:ℝ)+4)*y) + U d * exp ((-2*(d:ℝ)-3/2)*y)
    Tendsto (fun n : ℕ => tailR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n * (n:ℝ)^a))
      atTop (𝓝 z) ∧
    Tendsto (fun n : ℕ => pointR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n * (n:ℝ)^a))
      atTop (𝓝 z) := by
  sorry

/-- The second center retains the middle family and the largest active
size in the gain-two family. -/
theorem second (d j : ℕ) (hd : 0 < d) (hj : 2 ≤ d+j) {ρ : ℕ → ℝ} {y : ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)*ρ n - (2/3)*log n) atTop (𝓝 y)) :
    let a := (2*(d:ℝ)+6)/3
    let z := U d * exp ((-2*(d:ℝ)-3/2)*y) +
      (2 / ((d-1).factorial:ℝ)) * exp ((-2*(d:ℝ))*y)
    Tendsto (fun n : ℕ => tailR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n * (n:ℝ)^a))
      atTop (𝓝 z) ∧
    Tendsto (fun n : ℕ => pointR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n * (n:ℝ)^a))
      atTop (𝓝 z) := by
  sorry

/-- The last window retains contributions from every active size. -/
theorem last (d j : ℕ) (hd : 0 < d) (hj : 2 ≤ d+j) {ρ : ℕ → ℝ} {y : ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)*ρ n - log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => tailR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n * (n:ℝ)^2))
      atTop (𝓝 (exp (2*y) * P d (exp (-y)))) ∧
    Tendsto (fun n : ℕ => pointR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n * (n:ℝ)^2))
      atTop (𝓝 (exp (2*y) * P d (exp (-y)))) := by
  sorry

/-- At defect two all three degrees occur in the last window. -/
theorem last_two (j : ℕ) {ρ : ℕ → ℝ} {y : ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)*ρ n - log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => tailR 2 j n (ρ n) 0 / (multiplicity j * (1/8)^n * (n:ℝ)^2))
      atTop (𝓝 (4*exp (-2*y) + 6*exp (-3*y) + 2*exp (-4*y))) ∧
    Tendsto (fun n : ℕ => pointR 2 j n (ρ n) 0 / (multiplicity j * (1/8)^n * (n:ℝ)^2))
      atTop (𝓝 (4*exp (-2*y) + 6*exp (-3*y) + 2*exp (-4*y))) := by
  sorry

end FiniteMath.Boundary.Verification.Windows
end
