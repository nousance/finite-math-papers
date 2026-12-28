module

public import Review.ExpansionProof.BiasDefs
public import Review.ExpansionProof.PartitionSupport

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Marked

open Finset Core Partition
open scoped Classical

/-! # The transition polynomial for directions of gain two -/

/-- The two choices are a varying block with one middle label, or a
varying pair and a separate block split into its endpoint values. -/
def directions {k : ℕ} (l : Fin k → ℕ) : ℕ :=
  (∑ j, l j * (2 ^ (l j - 2) - 1)) +
    ∑ i, if l i = 2 then ∑ j ∈ univ.erase i, (2 ^ l j - 2) else 0

/-- The total counts spaces on all s active labels and retains every
orientation. The sign span determines the parent copy space. -/
def count (d s : ℕ) : ℕ :=
  ∑ W ∈ fullFamily s (d+1), ((Correction.extra W).filter (fun V => gain V = 2)).card

def coeff (d s : ℕ) : ℝ := (count d s : ℝ) / s.factorial

def P (d : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (d+1), coeff d (d+2+i) * x ^ (d+2+i)

/-- Ordinary signed copy systems on s active labels, divided by s!. -/
def alpha (t s : ℕ) : ℝ := (aCoeff t s : ℝ) / s.factorial

/-- The common normalized factor at total marked defect a. -/
def factor (a : ℕ) : ℝ := (2 : ℝ) ^ a * (2 ^ (a-1) - 1) / a.factorial

end FiniteMath.Boundary.Expansion.Marked
end
