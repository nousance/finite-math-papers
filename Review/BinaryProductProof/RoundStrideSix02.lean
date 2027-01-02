module

public import Review.BinaryProductProof.RoundSplit

@[expose] public section

/-! # Rank six: the leading terms decide, sides 2007 to 2806 -/

namespace SignProjection.Round

open Spanning.Tables

theorem strideSix8 : stride (before 85 84 10 3 24 17) up5 down5 200 2007 66 = true := by
  decide +kernel

theorem strideSix9 : stride (before 85 84 10 3 24 17) up5 down5 200 2207 73 = true := by
  decide +kernel

theorem strideSix10 : stride (before 85 84 10 3 24 17) up5 down5 200 2407 80 = true := by
  decide +kernel

theorem strideSix11 : stride (before 85 84 10 3 24 17) up5 down5 200 2607 86 = true := by
  decide +kernel

end SignProjection.Round
