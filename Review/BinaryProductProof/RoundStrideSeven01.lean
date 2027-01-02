module

public import Review.BinaryProductProof.RoundSplit

@[expose] public section

/-! # Rank seven: the leading terms decide, sides 1008 to 1807 -/

namespace SignProjection.Round

open Spanning.Tables

theorem strideSeven4 : stride (before 33 32 5 1 16 11) up6 down6 200 1008 79 = true := by
  decide +kernel

theorem strideSeven5 : stride (before 33 32 5 1 16 11) up6 down6 200 1208 95 = true := by
  decide +kernel

theorem strideSeven6 : stride (before 33 32 5 1 16 11) up6 down6 200 1408 112 = true := by
  decide +kernel

theorem strideSeven7 : stride (before 33 32 5 1 16 11) up6 down6 200 1608 128 = true := by
  decide +kernel

end SignProjection.Round
