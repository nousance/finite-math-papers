module

public import Review.BinaryProductProof.RoundSplit

@[expose] public section

/-! # Rank six: the leading terms decide, sides 1207 to 2006 -/

namespace SignProjection.Round

open Spanning.Tables

theorem strideSix4 : stride (before 85 84 10 3 24 17) up5 down5 200 1207 38 = true := by
  decide +kernel

theorem strideSix5 : stride (before 85 84 10 3 24 17) up5 down5 200 1407 45 = true := by
  decide +kernel

theorem strideSix6 : stride (before 85 84 10 3 24 17) up5 down5 200 1607 52 = true := by
  decide +kernel

theorem strideSix7 : stride (before 85 84 10 3 24 17) up5 down5 200 1807 59 = true := by
  decide +kernel

end SignProjection.Round
