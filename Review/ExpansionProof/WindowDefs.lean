module

public import Review.ExpansionProof.CorrectionProbability
public import Review.ExpansionProof.LeadersDefs
public import Review.ExpansionProof.MarkedDefs
public import Review.ExpansionProof.ProfileDefs

@[expose] public section

/-! # The leading families and the discarded terms of the transition estimate -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Finset Filter Real Core Correction
open scoped Classical

/-- Directions of maximal gain at a specified copy system. -/
def marked {m : ℕ} (W : Space m) : Finset (Space m) :=
  (extra W).filter fun V => gain V = 2

def markedSum (m d n : ℕ) (ρ δ : ℝ) : ℝ :=
  ∑ W ∈ copies m d, ∑ V ∈ marked W, power n ρ δ V

/-- In the paper this is Tₙ. The height is n − j, and no correction weights occur. -/
def main (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  c j * ((∑ V ∈ Leaders.large (n-j) d, power n ρ δ V) +
    (∑ V ∈ Leaders.middle (n-j) d, power n ρ δ V) + markedSum (n-j) d n ρ δ)

/-- A separate sum for checking sharpness of the relative error at d = 2. -/
def sharpTerm (j n : ℕ) (ρ δ : ℝ) : ℝ :=
  c j * ∑ V ∈ Leaders.sharp (n-j), power n ρ δ V

/-- The Boolean records whether the sharpness term at d=2 has been extracted. -/
def approx (sharp : Bool) (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  main d j n ρ δ + if sharp then sharpTerm j n ρ δ else 0

def leader (d s : ℕ) (g : ℝ) : Prop :=
  (2 ≤ d ∧ s = 2*d+4 ∧ g = 0) ∨
  (s = 2*d+3 ∧ g = 3/2) ∨
  (d+2 ≤ s ∧ s ≤ 2*d+2 ∧ g = 2)

/-- All discarded terms meet these support and one-zero bounds. -/
def discarded (sharp : Bool) (d s : ℕ) (g : ℝ) : Prop :=
  d+2 ≤ s ∧ (d = 1 → g = 0) ∧
  ((s ≤ 2*d+2 ∧ g ≤ 3/2 ∧ (sharp = true → s = 6 → g ≤ 1)) ∨
    (2 ≤ d ∧ s = 2*d+3 ∧ g = 0))

def scale (d n : ℕ) (ρ : ℝ) (s : ℕ) (g : ℝ) : ℝ :=
  cutoff d ^ n * exp ((s:ℝ) * log n + (g - s) * (n * ρ))

def slack (n : ℕ) (ρ : ℝ) : ℝ :=
  if (n:ℝ) * ρ ≤ log n then 0 else 1/12 * (n*ρ)

/-- Uniform lower bound for the leading sum at each possible leading support. -/
def Lower : Prop :=
  ∀ d j : ℕ, 0 < d → 2 ≤ d+j → ∀ T : ℝ,
    ∃ C w : ℝ, 0 < C ∧ 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T → ∀ s : ℕ, ∀ g : ℝ, leader d s g →
        scale d n ρ s g * exp (-(slack n ρ)) ≤ C * main d j n ρ δ

/-- A single largest discarded support/gain scale absorbs the bounded sum of
all the omitted families, including every subtraction with its multiplicity. -/
def Upper : Prop :=
  ∀ d j : ℕ, 0 < d → 2 ≤ d+j → ∀ sharp : Bool, (sharp = true → d = 2) → ∀ T : ℝ,
    ∃ C w : ℝ, 0 < C ∧ 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T → ∀ e : ℝ, (e = 0 ∨ e = 1) →
        ∃ s : ℕ, ∃ g : ℝ, discarded sharp d s g ∧
          |correction d j (n-j) n ρ δ e - approx sharp d j n ρ δ| ≤
            C * scale d n ρ s g * exp (slack n ρ)

end FiniteMath.Boundary.Expansion.Window
end
