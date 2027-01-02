module

public import Review.BinaryProductProof.SpanningWindow
public import Review.BinaryProductProof.SpanningCells
public import Review.BinaryProductProof.SpanningFive

@[expose] public section

/-! # The occupied cells of the table of rank 5, measured from the least cell -/

namespace SignProjection.Spanning.Tables

/-- The unordered occupied cells by the product of their corner. -/
def cells5 : List (ℕ × ℕ) :=
  [ (0,0), (0,1), (0,2), (1,1), (0,3), (1,2), (0,4), (1,3), (2,2), (0,5), (1,4), (0,6), (2,3),
    (1,5), (0,7), (2,4), (3,3), (0,8), (1,6), (2,5), (0,9), (3,4), (1,7), (0,10), (2,6), (1,8),
    (3,5), (4,4), (0,11), (2,7), (1,9), (0,12), (3,6), (4,5), (1,10), (2,8), (0,13), (3,7), (1,11),
    (0,14), (2,9), (4,6), (5,5), (0,15), (1,12), (3,8), (2,10), (4,7), (0,16), (5,6), (1,13),
    (3,9), (2,11), (0,17), (1,14), (4,8), (5,7), (0,18), (2,12), (3,10), (6,6), (1,15), (0,19),
    (4,9), (2,13), (3,11), (1,16), (5,8), (0,20), (6,7), (2,14), (4,10), (1,17), (0,21), (3,12),
    (0,22), (1,18), (4,11), (0,23), (0,24), (0,25), (0,26) ]

def ends5 : List ℕ := [31, 23, 19, 17, 16, 13, 12]

theorem covers5 : covers 5 table5 ends5 cells5 = true := by decide +kernel

theorem beta5 : beta 5 = (-1)^5 :: [5, -10, 10, -5, 1] := by decide +kernel

theorem units5 : bounded cells5.length 1 (units cells5.length) = true := by decide +kernel

end SignProjection.Spanning.Tables
