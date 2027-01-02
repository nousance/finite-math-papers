module

public import Review.BinaryProductProof.SpanningSix
public import Review.BinaryProductProof.SpanningThreshold

@[expose] public section

/-! # Rank seven: the signs of the margin -/

namespace SignProjection.Spanning.Tables

theorem grow6 : check 384 48 (8+29) 1 (grow (33 : ℕ) (terms 0 matrix6)) = true := by decide +kernel

theorem few6 : ranged 8 29 (smallGrowth matrix6 (33 : ℕ) 48) = true := by decide +kernel

theorem square6 : check 396 1 (8+53) 0 (along (-1) 0 0 (terms 0 matrix6)) = true := by decide +kernel

theorem starts6 : ranged 8 53 (startCheck matrix6) = true := by decide +kernel

theorem corner6 : check 18432 1 (8+9) 0 (along 1 1 0 (terms 0 matrix6)) = true := by decide +kernel

theorem corners6 : ranged 8 9 (fun m => decide (0 < ev (m+m) 0 (atm m 0 matrix6))) = true := by
  decide +kernel

theorem rising6 : Rising (D matrix6) 8 33 where
  grow := growth grow6 few6
  zero := start square6 starts6
  some := later corner6 corners6

theorem squares6 : ranged 8 53 (fun m => decide (0 < ev (m+0) 0 (atm m 0 matrix6)) ==
    Nat.ble m 10) = true := by decide +kernel

theorem second6 : check 396 1 (8+70) 0 (along (-1) 0 2 (terms 0 matrix6)) = true := by decide +kernel

theorem seconds6 : ranged 8 70 (fun m => decide (0 < ev (m+2) 0 (atm m 0 matrix6)) ==
    (Nat.ble m 10 || (Nat.ble 36 m && Nat.ble m 72))) = true := by decide +kernel

def exceptions6 : List (ℕ × ℕ × ℕ) :=
  [(11,11,3), (12,12,4), (13,21,5), (22,27,4), (28,35,3), (36,64,2), (73,76,3), (88,88,4),
    (162,162,9)]

end SignProjection.Spanning.Tables
