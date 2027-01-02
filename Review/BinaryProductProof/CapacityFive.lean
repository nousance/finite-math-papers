module

public import Review.BinaryProductProof.CapacityRows
public import Review.BinaryProductProof.CapacityData
public import Review.BinaryProductProof.SpanningFive

@[expose] public section

/-! # Kernel evaluation of the square counts at rank five -/

namespace SignProjection.Spanning.Tables.Terms

theorem low_five : valid 4 23040 33 table5 = true := by decide +kernel

theorem fits_five : fits 5 table5 = true := by decide +kernel

theorem rows_five : flat (rowsOf table5) = table5 := by decide +kernel

theorem terms_five : gather 23040 (rowsOf table5) = (times 8 square5).reverse := by
  decide +kernel

end SignProjection.Spanning.Tables.Terms
