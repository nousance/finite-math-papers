module

public import Review.ExpansionProof.LinkSmallBasis

@[expose] public section

/-! # The four signed triples and the twelve systems of two signed pairs -/

noncomputable section
namespace FiniteMath.Boundary.Links.Small

open Finset Core Expansion Expansion.Sixth.Triples
open scoped Classical

def triple (o : Bool × Bool) : SignedCopy 3 1 where
  block _ := 0
  rep _ := 0
  orient := ![true, o.1, o.2]
  block_rep := by decide
  orient_rep _ := rfl

/-- The matching index specifies the partner of label 0. The first Boolean
chooses the relative orientation on that pair, and the second on the other. -/
def twoPairs (u : Fin 3 × Bool × Bool) : SignedCopy 4 2 :=
  match u.1 with
  | 0 => {
      block := ![0, 0, 1, 1]
      rep := ![0, 2]
      orient := ![true, u.2.1, true, u.2.2]
      block_rep := by decide
      orient_rep := by intro j; fin_cases j <;> rfl
    }
  | 1 => {
      block := ![0, 1, 0, 1]
      rep := ![0, 1]
      orient := ![true, true, u.2.1, u.2.2]
      block_rep := by decide
      orient_rep := by intro j; fin_cases j <;> rfl
    }
  | 2 => {
      block := ![0, 1, 1, 0]
      rep := ![0, 1]
      orient := ![true, true, u.2.2, u.2.1]
      block_rep := by decide
      orient_rep := by intro j; fin_cases j <;> rfl
    }

theorem sum_three (f : Space 3 → ℝ) :
    (∑ V ∈ Partition.fullFamily 3 2, f V) = ∑ u, f (triple u).space := by
  refine sum_copies triple rfl ?_ ?_ ?_ f
  · decide +kernel
  · decide +kernel
  · have h := Partition.presentation_count (m := 3) (k := 1) (t := 2) rfl
    rw [show (assignments 3 1).card = 1 by decide +kernel] at h
    norm_num [Partition.aCoeff, Nat.factorial] at h
    rw [Fintype.card_prod, Fintype.card_bool]
    omega

theorem sum_four (f : Space 4 → ℝ) :
    (∑ V ∈ Partition.fullFamily 4 2, f V) = ∑ u, f (twoPairs u).space := by
  refine sum_copies twoPairs rfl ?_ ?_ ?_ f
  · decide +kernel
  · decide +kernel
  · have h := Partition.aCoeff_top 2
    norm_num [Partition.aCoeff, Nat.factorial] at h
    norm_num [Fintype.card_prod]
    change 2 * (Partition.fullFamily 4 2).card = 24 at h
    omega

end FiniteMath.Boundary.Links.Small
end
