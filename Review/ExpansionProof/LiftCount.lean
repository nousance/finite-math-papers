module

public import Review.ExpansionProof.LiftCanonical
public import Review.ExpansionProof.LiftCore
public import Review.ExpansionProof.PartitionStirling

@[expose] public section

/-! # Bijections and the Stirling formula for signed lifts

Fixing the number of copy classes gives a signed partition and a space
without copies. The remaining active label set then determines a reduced
core. Both bijections are between labelled objects, so permutations of
the coordinates of a core require no extra quotient.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Module Finset Core Correction
open scoped Classical

variable {m d k r s : ℕ}

def signingEquiv (m k : ℕ) :
    Signing m k ≃ (Σ P : ↥(Partition.partitions m k), ↥(Partition.orientations P.val)) where
  toFun q := ⟨⟨q.val.1, q.property.1⟩, ⟨q.val.2, q.property.2⟩⟩
  invFun p := ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_signing (m k : ℕ) :
    Fintype.card (Signing m k) = 2 ^ (m - k) * Nat.stirlingSecond m k := by
  rw [Fintype.card_congr (signingEquiv m k), Fintype.card_sigma]
  have h (P : ↥(Partition.partitions m k)) :
      Fintype.card ↥(Partition.orientations P.val) = 2 ^ (m - k) := by
    rw [Fintype.card_coe, Partition.card_orientations P.property]
  rw [sum_congr rfl (fun P _ => h P), sum_const, smul_eq_mul, card_univ, Fintype.card_coe,
    Partition.card_partitions, mul_comm]

/-- Fix the number of representatives before removing the inactive ones. -/
def layer (m d k : ℕ) : Finset (Space m) :=
  (spanned m d).filter (fun V => numClasses V = k)

theorem mem_layer {V : Space m} :
    V ∈ layer m d k ↔ V ∈ spanned m d ∧ numClasses V = k := mem_filter

variable (he : k + d = m + r)

include he in
/-- The ambient and reduced defects differ by the number of deleted copies. -/
theorem spanned_liftSpace (C : SignedCopy m k) (U : Space k) :
    liftSpace C U ∈ spanned m d ↔ U ∈ spanned k r := by
  rw [mem_spanned_half, mem_spanned_half, spans_liftSpace, half_liftSpace, dim_liftSpace]
  exact and_congr_right fun _ => and_congr_left' (by omega)

def readSigning (V : layer m d k) : Signing m k :=
  signing V.val (mem_layer.mp V.property).2

theorem readSigning_le (V : layer m d k) : V.val ≤ (system (readSigning V)).space :=
  le_system V.val _

def readDistinct (he : k + d = m + r) (V : layer m d k) : ↥(distinct k r) :=
  ⟨forget (system (readSigning V)) V.val, mem_distinct.mpr
    ⟨(spanned_liftSpace he (system (readSigning V)) _).mp (by
      rw [liftSpace_forget _ _ (readSigning_le V)]
      exact (mem_layer.mp V.property).1),
      noCopies_forget V.val (mem_layer.mp V.property).2⟩⟩

def buildLayer (he : k + d = m + r) (q : Signing m k) (U : distinct k r) : ↥(layer m d k) :=
  let hu := mem_distinct.mp U.property
  ⟨liftSpace (system q) U.val, mem_layer.mpr
    ⟨(spanned_liftSpace he _ _).mpr hu.1, numClasses_lift q U.val hu.2⟩⟩

theorem readSigning_buildLayer (q : Signing m k) (U : distinct k r) :
    readSigning (buildLayer he q U) = q :=
  signing_lift q U.val (mem_distinct.mp U.property).2
    (spanned_nonempty (mem_distinct.mp U.property).1) _

theorem readDistinct_buildLayer (q : Signing m k) (U : distinct k r) :
    readDistinct he (buildLayer he q U) = U := by
  apply Subtype.ext
  change forget (system (readSigning (buildLayer he q U))) (liftSpace (system q) U.val) = _
  rw [readSigning_buildLayer, forget_liftSpace]

theorem buildLayer_read (V : layer m d k) :
    buildLayer he (readSigning V) (readDistinct he V) = V :=
  Subtype.ext (liftSpace_forget _ _ (readSigning_le V))

/-- The inverse of a signed lift is the intrinsic least-label partition
together with the projected space on its representatives. -/
def layerEquiv (he : k + d = m + r) :
    ↥(layer m d k) ≃ Signing m k × ↥(distinct k r) where
  toFun V := (readSigning V, readDistinct he V)
  invFun p := buildLayer he p.1 p.2
  left_inv := buildLayer_read he
  right_inv p := Prod.ext (readSigning_buildLayer he p.1 p.2)
    (readDistinct_buildLayer he p.1 p.2)

include he in
theorem card_layer :
    (layer m d k).card =
      2 ^ (m - k) * Nat.stirlingSecond m k * (distinct k r).card := by
  simpa only [Fintype.card_prod, card_signing, Fintype.card_coe] using
    Fintype.card_congr (layerEquiv he)

/-- Removing inactive representatives preserves defect. -/
def coreDefect (V : Space m) : ℕ := numClasses V - finrank ℝ V

theorem coreDefect_le {V : Space m} (hv : V ∈ spanned m d) : coreDefect V ≤ d := by
  have := numClasses_le V
  have := (mem_spanned.mp hv).2.1
  unfold coreDefect
  omega

theorem numClasses_eq {V : Space m} (hv : V ∈ spanned m d) :
    numClasses V = m - d + coreDefect V := by
  have := dim_le_numClasses V
  have := (mem_spanned.mp hv).2.1
  unfold coreDefect
  omega

theorem coreDefect_fiber (m d r : ℕ) :
    (spanned m d).filter (fun V => coreDefect V = r) = layer m d (m - d + r) := by
  ext V
  rw [mem_filter, mem_layer]
  exact and_congr_right fun hv => by rw [numClasses_eq hv, Nat.add_right_inj]

/-- Count using actual labelled core sets before evaluating the six rows.
The factor of two for each deleted member is independent of its block. -/
theorem card_spanned (h : d ≤ m) :
    (spanned m d).card =
      ∑ r ∈ range (d + 1), 2 ^ (d - r) * Nat.stirlingSecond m (m - d + r) *
        ∑ s ∈ range (m - d + r + 1), (m - d + r).choose s * (cores s r).card := by
  have ht : Set.MapsTo (coreDefect (m := m)) ↑(spanned m d) ↑(range (d + 1)) :=
    fun _ hv => mem_range.mpr (Nat.lt_succ_of_le (coreDefect_le hv))
  rw [card_eq_sum_card_fiberwise ht]
  refine sum_congr rfl fun r _ => ?_
  have he : m - d + r + d = m + r := by omega
  rw [coreDefect_fiber, card_layer he, card_distinct, show m - (m - d + r) = d - r by omega]

end FiniteMath.Boundary.Expansion.Lift
end
