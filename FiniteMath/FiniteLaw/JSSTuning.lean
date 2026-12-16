module

public import FiniteMath.FiniteLaw.JSSBase
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Parameters of the three blocks

The width is n and r is the number of pivots. All logarithmic rates h
are in base q. The caps take the actual length of their own block.
-/

noncomputable section
namespace JSS

/-- Common length of each of the two shorter blocks. -/
def midLen (δ : ℝ) (n : ℕ) : ℕ := ⌊δ * n / 16⌋₊

/-- Length left after the pivots and both shorter blocks. -/
def firstLen (δ : ℝ) (r n : ℕ) : ℕ := n - r - 2 * midLen δ n

/-- Largest precision used to count graphs. -/
def maxLevel (δ h : ℝ) (r n : ℕ) : ℕ := ⌊(1 - δ) * h * n / r⌋₊

/-- Number of independent masks used for each tail. -/
def tupleLen (h : ℝ) (b : ℕ) : ℕ := ⌊h * b / 8⌋₊

/-- Largest mass retained in the first block. -/
def firstCap (q : ℕ) (δ h : ℝ) (a : ℕ) : ℝ :=
  (q : ℝ) ^ (-((1 - δ / 4) * h * a))

/-- Upper bound on the mass of the omitted first-block masks. -/
def badCap (q k : ℕ) (δ h : ℝ) (a : ℕ) : ℝ :=
  (q : ℝ) ^ (-(δ * k * h * a / 4))

/-- Upper bound on each final product atom. -/
def lastCap (q : ℕ) (h : ℝ) (b : ℕ) : ℝ :=
  (q : ℝ) ^ (-(h * b / 2))

end JSS
