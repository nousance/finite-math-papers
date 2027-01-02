module

public import Review.ExpansionProof.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! # The two signed copy terms for square deficiency two -/

noncomputable section
namespace FiniteMath.Boundary.Links

/-- The triple has one constant orientation and three mixed orientations.
The factor two accounts for the two sides of the square. -/
def tripleTerm (n : ℕ) (ρ δ : ℝ) : ℝ :=
  let p := pos ρ δ
  let b := neg ρ δ
  2 * (n.choose 3 : ℝ) * ((ρ^3 + p^3 + b^3)^n + 3 * (ρ^3 + p*b*(p+b))^n)

/-- Each four-element support has three pairings on each of the two sides.
The sign of each pair can be chosen independently. -/
def pairsTerm (n : ℕ) (ρ δ : ℝ) : ℝ :=
  let p := pos ρ δ
  let b := neg ρ δ
  6 * (n.choose 4 : ℝ) * ((ρ^2 + p^2 + b^2)^n + (ρ^2 + 2*p*b)^n)^2

def tripleLimit (y t : ℝ) : ℝ :=
  Real.exp (-y)^3 / 3 * (Real.exp (12*t) + 3 * Real.exp (-4*t))

def pairsLimit (y t : ℝ) : ℝ :=
  Real.exp (-y)^4 * Real.cosh (4*t)^2

end FiniteMath.Boundary.Links
end
