module

public import Review.BinaryProductProof.RoundSplit

@[expose] public section

/-! # Rank seven: the leading terms decide, sides 208 to 1007 -/

namespace SignProjection.Round

open Spanning.Tables

theorem strideSeven0 : stride (before 33 32 5 1 16 11) up6 down6 200 208 13 = true := by
  decide +kernel

theorem strideSeven1 : stride (before 33 32 5 1 16 11) up6 down6 200 408 30 = true := by
  decide +kernel

theorem strideSeven2 : stride (before 33 32 5 1 16 11) up6 down6 200 608 46 = true := by
  decide +kernel

theorem strideSeven3 : stride (before 33 32 5 1 16 11) up6 down6 200 808 63 = true := by
  decide +kernel

end SignProjection.Round
