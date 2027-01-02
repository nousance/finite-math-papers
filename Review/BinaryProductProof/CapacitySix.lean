module

public import Review.BinaryProductProof.CapacityRows
public import Review.BinaryProductProof.CapacityData
public import Review.BinaryProductProof.SpanningSix

@[expose] public section

/-! # Kernel evaluation of the square counts at rank six -/

namespace SignProjection.Spanning.Tables.Terms

theorem low_six : valid 5 2903040 65 table6 = true := by decide +kernel

theorem fits_six : fits 6 table6 = true := by decide +kernel

theorem rows_six : flat (rowsOf table6) = table6 := by decide +kernel

theorem terms_six : gather 2903040 (rowsOf table6) = (times 504 square6).reverse := by
  decide +kernel

end SignProjection.Spanning.Tables.Terms
