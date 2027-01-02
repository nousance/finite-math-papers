module

public import Review.BinaryProductProof.SpanningSignsSix

@[expose] public section

/-! # Rank seven: every gap for sides 8 to 207 -/

namespace SignProjection.Spanning.Tables

theorem walk6a : walk matrix6 exceptions6 (before 33 32 5 1 16 11) 50 8 0 = true := by
  decide +kernel

theorem walk6b : walk matrix6 exceptions6 (before 33 32 5 1 16 11) 50 58 1 = true := by
  decide +kernel

theorem walk6c : walk matrix6 exceptions6 (before 33 32 5 1 16 11) 50 108 5 = true := by
  decide +kernel

theorem walk6d : walk matrix6 exceptions6 (before 33 32 5 1 16 11) 50 158 9 = true := by
  decide +kernel

end SignProjection.Spanning.Tables
