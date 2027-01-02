module

public import Review.BinaryProductProof.RoundSplit

@[expose] public section

/-! # Rank seven: the leading terms decide, sides 1808 to 2007 -/

namespace SignProjection.Round

open Spanning.Tables

theorem strideSeven8 : stride (before 33 32 5 1 16 11) up6 down6 200 1808 145 = true := by
  decide +kernel

end SignProjection.Round
