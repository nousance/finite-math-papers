module

public import Review.ExpansionProof.ClassDefs

@[expose] public section

/-! # Binomial convolution for two and three direction classes -/

noncomputable section
namespace FiniteMath.Boundary.Classes

open Finset

theorem sum_card_block {s : ℕ} (f : Fin s → Fin 3) :
    (block f 0).card + (block f 1).card + (block f 2).card = s := by
  simpa [block, Fin.sum_univ_three] using
    sum_card_fiberwise_eq_card_filter univ univ f

/-- Ways to obtain the signed sum `2*t-i` on `n` signs. The test also
excludes negative or non-integral numbers of plus signs. If more than
`n` plus signs would be needed, the binomial coefficient itself is zero. -/
def layer (n i t : ℕ) : ℕ :=
  let r := (n + 2*t - i)/2
  if 2*r + i = n + 2*t then n.choose r else 0

/-- Group by the number of positive contributions on the first block.
An empty third block forces the other two sums to be zero. -/
def count (i j k : ℕ) : ℕ :=
  ∑ t ∈ range (i+1), i.choose t * (layer j i t * layer k i t)

def mass (i j k : ℕ) : ℝ := (count i j k : ℝ) / 2^(i+j+k)

/-- All orderings of the eleven strict shapes. The five predicates are
the mass tests for the five rows of the supplement, respectively. -/
def StrictShapes (i j k : ℕ) (a b c d e : Prop) : Prop :=
  i = 2 ∧ j = 2 ∧ k = 0 ∧ a ∨
  i = 2 ∧ j = 4 ∧ k = 0 ∧ b ∨
  i = 4 ∧ j = 2 ∧ k = 0 ∧ b ∨
  i = 2 ∧ j = 6 ∧ k = 0 ∧ c ∨
  i = 6 ∧ j = 2 ∧ k = 0 ∧ c ∨
  i = 2 ∧ j = 8 ∧ k = 0 ∧ e ∨
  i = 8 ∧ j = 2 ∧ k = 0 ∧ e ∨
  i = 4 ∧ j = 4 ∧ k = 0 ∧ d ∨
  i = 1 ∧ j = 1 ∧ k = 1 ∧ a ∨
  i = 1 ∧ j = 1 ∧ k = 3 ∧ b ∨
  i = 1 ∧ j = 3 ∧ k = 1 ∧ b ∨
  i = 3 ∧ j = 1 ∧ k = 1 ∧ b ∨
  i = 1 ∧ j = 1 ∧ k = 5 ∧ c ∨
  i = 1 ∧ j = 5 ∧ k = 1 ∧ c ∨
  i = 5 ∧ j = 1 ∧ k = 1 ∧ c ∨
  i = 1 ∧ j = 1 ∧ k = 7 ∧ e ∨
  i = 1 ∧ j = 7 ∧ k = 1 ∧ e ∨
  i = 7 ∧ j = 1 ∧ k = 1 ∧ e ∨
  i = 1 ∧ j = 3 ∧ k = 3 ∧ d ∨
  i = 3 ∧ j = 1 ∧ k = 3 ∧ d ∨
  i = 3 ∧ j = 3 ∧ k = 1 ∧ d ∨
  i = 2 ∧ j = 2 ∧ k = 2 ∧ c

def StrictRow (i j k : ℕ) (p : ℝ) : Prop :=
  StrictShapes i j k (p = 1/4) (p = 3/16) (p = 5/32) (p = 9/64) (p = 35/256)

def EighthRow (i j k : ℕ) : Prop :=
  i = 2 ∧ j = 2 ∧ k = 4 ∨
  i = 2 ∧ j = 4 ∧ k = 2 ∨
  i = 4 ∧ j = 2 ∧ k = 2

end FiniteMath.Boundary.Classes
end
