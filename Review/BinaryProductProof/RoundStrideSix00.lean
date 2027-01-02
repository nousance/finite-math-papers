module

public import Review.BinaryProductProof.RoundSplit

@[expose] public section

/-! # Rank six: the leading terms decide, sides 407 to 1206 -/

namespace SignProjection.Round

open Spanning.Tables

theorem strideSix0 : stride (before 85 84 10 3 24 17) up5 down5 200 407 11 = true := by
  decide +kernel

theorem strideSix1 : stride (before 85 84 10 3 24 17) up5 down5 200 607 18 = true := by
  decide +kernel

theorem strideSix2 : stride (before 85 84 10 3 24 17) up5 down5 200 807 25 = true := by
  decide +kernel

theorem strideSix3 : stride (before 85 84 10 3 24 17) up5 down5 200 1007 32 = true := by
  decide +kernel

end SignProjection.Round
