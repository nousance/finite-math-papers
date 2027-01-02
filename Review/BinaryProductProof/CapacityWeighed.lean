module

public import Review.BinaryProductProof.CapacityMaps
public import Review.BinaryProductProof.CapacityData
public import Review.BinaryProductProof.CapacitySix

@[expose] public section

/-! # Kernel evaluation of the Möbius weights at rank six -/

namespace SignProjection.Spanning.Tables.Terms

theorem fits_below_six : fits 5 table6 = true := by decide +kernel

theorem weigh_six : rowPowers 1 0 (weigh 6 2903040 table6) = (times 252 first6).reverse := by
  decide +kernel

end SignProjection.Spanning.Tables.Terms
