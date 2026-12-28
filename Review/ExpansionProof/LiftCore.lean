module

public import Review.ExpansionProof.LiftLabels
public import Review.ExpansionProof.LiftDefs

@[expose] public section

/-! # Choosing the active representatives

Once the nonrepresentatives are deleted there are no nontrivial copies.
The second bijection records the active labels and a reduced core numbered
on exactly those labels. The defect is unchanged in this step.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Module Finset Core Place Correction
open scoped Classical

variable {k r s : ℕ} {I : Finset (Fin k)} (h : I.card = s) (T : Space s)

theorem half_inflate :
    2 * (accepted (inflate h T)).card = 2 ^ finrank ℝ (inflate h T) ↔
      2 * (accepted T).card = 2 ^ finrank ℝ T := by
  rw [card_inflate, dim_inflate, pow_add, ← mul_assoc]
  exact mul_left_inj' (by positivity)

theorem spanned_nonempty {U : Space k} (hu : U ∈ spanned k r) :
    (accepted U).Nonempty := by
  rw [← card_pos]
  have := (mem_spanned_half.mp hu).2.2
  have : 0 < 2 ^ finrank ℝ U := by positivity
  omega

theorem spanned_inflate :
    inflate h T ∈ spanned k r ↔ T ∈ spanned s r := by
  simp only [mem_spanned_half, defect_inflate, half_inflate]
  have hs (hf : 2 * (accepted T).card = 2 ^ finrank ℝ T) :
      signSpan (inflate h T) = inflate h T ↔ signSpan T = T := by
    have ht : (accepted T).Nonempty := by
      rw [← card_pos]
      have : 0 < 2 ^ finrank ℝ T := by positivity
      omega
    simpa only [closed, gridSpan_sign] using closed_inflate h T ht
  exact ⟨fun ⟨hc, hd, hf⟩ => ⟨(hs hf).mp hc, hd, hf⟩,
    fun ⟨hc, hd, hf⟩ => ⟨(hs hf).mpr hc, hd, hf⟩⟩

/-- The spaces on `k` distinct representatives, allowing inactive ones. -/
def distinct (k r : ℕ) : Finset (Space k) := (spanned k r).filter NoCopies

theorem mem_distinct {U : Space k} :
    U ∈ distinct k r ↔ U ∈ spanned k r ∧ NoCopies U := mem_filter

theorem distinct_inflate :
    inflate h T ∈ distinct k r ↔ T ∈ distinct s r := by
  rw [mem_distinct, spanned_inflate, noCopies_inflate, mem_distinct]

theorem mem_cores_iff :
    T ∈ cores s r ↔ T ∈ distinct s r ∧ active T = univ := by
  rw [cores, mem_filter, reduced_iff, mem_distinct]
  tauto

def distinctAt (k r s : ℕ) : Finset (Space k) :=
  (distinct k r).filter (fun U => (active U).card = s)

theorem mem_distinctAt {U : Space k} :
    U ∈ distinctAt k r s ↔ U ∈ distinct k r ∧ (active U).card = s := mem_filter

abbrev Labels (k s : ℕ) := ↥(powersetCard s (univ : Finset (Fin k)))

theorem labels_card (A : Labels k s) : A.val.card = s :=
  (mem_powersetCard.mp A.property).2

theorem card_labels (k s : ℕ) : Fintype.card (Labels k s) = k.choose s := by
  simp only [Fintype.card_coe, card_powersetCard, card_fin]

def activeLabels (U : distinctAt k r s) : Labels k s :=
  ⟨active U.val, mem_powersetCard.mpr
    ⟨subset_univ _, (mem_distinctAt.mp U.property).2⟩⟩

def readCore (U : distinctAt k r s) : ↥(cores s r) :=
  let ha := (mem_distinctAt.mp U.property).2
  ⟨shrink ha U.val, (mem_cores_iff _).mpr
    ⟨(distinct_inflate ha _).mp (by rw [inflate_shrink ha U.val le_rfl]
                                    exact (mem_distinctAt.mp U.property).1),
      active_shrink ha U.val rfl⟩⟩

def placeCore (A : Labels k s) (T : cores s r) : ↥(distinctAt k r s) :=
  let hT := (mem_cores_iff T.val).mp T.property
  ⟨inflate (labels_card A) T.val, mem_distinctAt.mpr
    ⟨(distinct_inflate _ _).mpr hT.1,
      by rw [(active_inflate _ _).mpr hT.2, labels_card]⟩⟩

theorem activeLabels_placeCore (A : Labels k s) (T : cores s r) :
    activeLabels (placeCore A T) = A :=
  Subtype.ext ((active_inflate (labels_card A) T.val).mpr
    ((mem_cores_iff T.val).mp T.property).2)

theorem readCore_placeCore (A : Labels k s) (T : cores s r) :
    readCore (placeCore A T) = T := by
  apply Subtype.ext
  change shrink (labels_card (activeLabels (placeCore A T))) (inflate (labels_card A) T.val) = _
  rw [activeLabels_placeCore, shrink_inflate]

theorem placeCore_readCore (U : distinctAt k r s) :
    placeCore (activeLabels U) (readCore U) = U :=
  Subtype.ext (inflate_shrink (labels_card (activeLabels U)) U.val le_rfl)

/-- The actual inverse correspondence, independent of a presentation by equations. -/
def coreEquiv (k r s : ℕ) : ↥(distinctAt k r s) ≃ Labels k s × ↥(cores s r) where
  toFun U := (activeLabels U, readCore U)
  invFun p := placeCore p.1 p.2
  left_inv := placeCore_readCore
  right_inv p := Prod.ext (activeLabels_placeCore p.1 p.2) (readCore_placeCore p.1 p.2)

theorem card_distinctAt (k r s : ℕ) :
    (distinctAt k r s).card = k.choose s * (cores s r).card := by
  simpa only [Fintype.card_prod, Fintype.card_coe, card_powersetCard, card_fin] using
    Fintype.card_congr (coreEquiv k r s)

theorem card_distinct (k r : ℕ) :
    (distinct k r).card = ∑ s ∈ range (k + 1), k.choose s * (cores s r).card := by
  have h : Set.MapsTo (fun U : Space k => (active U).card) (↑(distinct k r)) ↑(range (k + 1)) := by
    intro U _
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ (active U)))
  rw [card_eq_sum_card_fiberwise h]
  exact sum_congr rfl fun s _ => card_distinctAt k r s

end FiniteMath.Boundary.Expansion.Lift
end
