module

public import Review.BinaryProductProof.SpanningFive
public import Review.BinaryProductProof.SpanningThreshold

@[expose] public section

/-! # Rank six: the signs of the margin -/

namespace SignProjection.Spanning.Tables

theorem grow5 : check 168 24 (7+25) 1 (grow (17 : ℕ) (terms 0 matrix5)) = true := by decide +kernel

theorem few5 : ranged 7 25 (smallGrowth matrix5 (17 : ℕ) 24) = true := by decide +kernel

theorem square5 : check 170 1 (7+95) 0 (along (-1) 0 0 (terms 0 matrix5)) = true := by decide +kernel

theorem starts5 : ranged 7 95 (startCheck matrix5) = true := by decide +kernel

theorem corner5 : check 4032 1 (7+8) 0 (along 1 1 0 (terms 0 matrix5)) = true := by decide +kernel

theorem corners5 : ranged 7 8 (fun m => decide (0 < ev (m+m) 0 (atm m 0 matrix5))) = true := by
  decide +kernel

theorem rising5 : Rising (D matrix5) 7 17 where
  grow := growth grow5 few5
  zero := start square5 starts5
  some := later corner5 corners5

theorem squares5 : ranged 7 95 (fun m => decide (0 < ev (m+0) 0 (atm m 0 matrix5)) ==
    (Nat.ble m 10 || (Nat.ble 62 m && Nat.ble m 93))) = true := by decide +kernel

def exceptions5 : List (ℕ × ℕ × ℕ) :=
  [(11,11,3), (12,14,4), (15,21,5), (22,30,4), (31,40,3), (41,52,2), (53,61,1), (94,101,1),
    (111,130,2), (142,160,3), (176,189,4), (210,218,5), (242,247,6), (274,276,7), (304,305,8),
    (334,334,9), (393,393,11)]

end SignProjection.Spanning.Tables
