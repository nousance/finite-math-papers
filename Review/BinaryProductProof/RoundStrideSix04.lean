module

public import Review.BinaryProductProof.RoundSplit

@[expose] public section

/-! # Rank six: the leading terms decide, sides 3607 to 4006 -/

namespace SignProjection.Round

open Spanning.Tables

theorem strideSix16 : stride (before 85 84 10 3 24 17) up5 down5 200 3607 121 = true := by
  decide +kernel

theorem strideSix17 : stride (before 85 84 10 3 24 17) up5 down5 200 3807 128 = true := by
  decide +kernel

end SignProjection.Round
