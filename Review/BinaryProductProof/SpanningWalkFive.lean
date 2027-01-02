module

public import Review.BinaryProductProof.SpanningSignsFive

@[expose] public section

/-! # Rank six: every gap for sides 7 to 406 -/

namespace SignProjection.Spanning.Tables

theorem walk5a : walk matrix5 exceptions5 (before 85 84 10 3 24 17) 50 7 0 = true := by
  decide +kernel

theorem walk5b : walk matrix5 exceptions5 (before 85 84 10 3 24 17) 50 57 0 = true := by
  decide +kernel

theorem walk5c : walk matrix5 exceptions5 (before 85 84 10 3 24 17) 50 107 1 = true := by
  decide +kernel

theorem walk5d : walk matrix5 exceptions5 (before 85 84 10 3 24 17) 50 157 2 = true := by
  decide +kernel

theorem walk5e : walk matrix5 exceptions5 (before 85 84 10 3 24 17) 50 207 4 = true := by
  decide +kernel

theorem walk5f : walk matrix5 exceptions5 (before 85 84 10 3 24 17) 50 257 6 = true := by
  decide +kernel

theorem walk5g : walk matrix5 exceptions5 (before 85 84 10 3 24 17) 50 307 8 = true := by
  decide +kernel

theorem walk5h : walk matrix5 exceptions5 (before 85 84 10 3 24 17) 50 357 9 = true := by
  decide +kernel

end SignProjection.Spanning.Tables
