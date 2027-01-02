module

public import Review.BinaryProductProof.RoundSplit

@[expose] public section

/-! # Rank six: the leading terms decide, sides 2807 to 3606 -/

namespace SignProjection.Round

open Spanning.Tables

theorem strideSix12 : stride (before 85 84 10 3 24 17) up5 down5 200 2807 93 = true := by
  decide +kernel

theorem strideSix13 : stride (before 85 84 10 3 24 17) up5 down5 200 3007 100 = true := by
  decide +kernel

theorem strideSix14 : stride (before 85 84 10 3 24 17) up5 down5 200 3207 107 = true := by
  decide +kernel

theorem strideSix15 : stride (before 85 84 10 3 24 17) up5 down5 200 3407 114 = true := by
  decide +kernel

end SignProjection.Round
