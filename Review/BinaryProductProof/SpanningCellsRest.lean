module

public import Review.BinaryProductProof.SpanningCellsSix
public import Review.BinaryProductProof.SpanningFive

@[expose] public section

/-! # The occupied cells of the table of rank 5, measured from the least cell, without index five -/

namespace SignProjection.Spanning.Tables

/-- The entries without index five. -/
def tableRest : List (ℕ × ℕ × ℕ) := table5.filter fun t => Nat.blt 5 t.1

/-- The unordered occupied cells by the product of their corner. -/
def cellsRest : List (ℕ × ℕ) :=
  [ (0,0), (0,1), (0,2), (1,1), (0,3), (1,2), (0,4), (1,3), (2,2), (0,5), (1,4), (2,3), (0,6),
    (1,5), (0,7), (2,4), (3,3), (1,6), (0,8), (2,5), (3,4), (0,9), (1,7), (2,6), (0,10), (1,8),
    (3,5), (4,4), (0,11), (2,7), (1,9), (3,6), (4,5), (0,12), (2,8), (1,10), (0,13), (3,7), (4,6),
    (1,11), (2,9), (5,5), (0,14), (3,8), (1,12), (2,10), (0,15), (4,7), (5,6), (1,13), (3,9),
    (0,16), (2,11), (0,17), (3,10) ]

def endsRest : List ℕ := [23, 19, 17, 16, 13, 12]

theorem coversRest : covers 6 tableRest endsRest cellsRest = true := by decide +kernel

theorem unitsRest : bounded cellsRest.length 1 (units cellsRest.length) = true := by decide +kernel

end SignProjection.Spanning.Tables
