module

public import Review.BinaryProductProof.CapacityMaps
public import Review.BinaryProductProof.CapacityData
public import Review.BinaryProductProof.SpanningSix

@[expose] public section

/-! # Kernel evaluation of the flats of rank six -/

namespace SignProjection.Spanning.Tables.Terms

theorem proper_six : proper 2903040 saturated6 = true := by decide +kernel

theorem saturate_six : rowPowers 1 0 (saturate 2903040 saturated6) = (times 252 second6).reverse := by
  decide +kernel

end SignProjection.Spanning.Tables.Terms
