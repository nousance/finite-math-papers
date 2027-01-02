module

public import Review.BinaryProductProof.SpanningSign
public import Review.BinaryProductProof.SpanningDefs

@[expose] public section

/-! # Flats and the Möbius function of a finite arrangement

The arrangement is given by a finite set `N` of nonzero normals. -/

noncomputable section
namespace SignProjection.Spanning.Arrangement

open Finset Module
open scoped Classical

variable {m d q : ℕ} {A : Set (Fin m → ℝ)} {N : Finset (Fin m → ℝ)}

def Flat (A : Set (Fin m → ℝ)) (V : Submodule ℝ (Fin m → ℝ)) : Prop :=
  ∃ B ⊆ A, V = Submodule.span ℝ B

def stratum (A : Set (Fin m → ℝ)) (d q : ℕ) : Set (Submodule ℝ (Fin m → ℝ)) :=
  {V | Flat A V ∧ finrank ℝ V = d ∧ {v ∈ A | v ∈ V}.ncard = q}

def Mobius (A : Set (Fin m → ℝ)) (μ : Submodule ℝ (Fin m → ℝ) → ℤ) : Prop :=
  μ ⊥ = 1 ∧ ∀ V, Flat A V → V ≠ ⊥ → ∑ᶠ W ∈ {W | Flat A W ∧ W ≤ V}, μ W = 0

/-- The normals in a subspace. -/
def inside (N : Finset (Fin m → ℝ)) (V : Submodule ℝ (Fin m → ℝ)) : Finset (Fin m → ℝ) :=
  N.filter fun v => v ∈ V

theorem inside_ncard (V : Submodule ℝ (Fin m → ℝ)) :
    {v ∈ (N : Set (Fin m → ℝ)) | v ∈ V}.ncard = #(inside N V) := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  rw [mem_coe, inside, mem_filter]
  rfl

abbrev spanSet (B : Finset (Fin m → ℝ)) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ (B : Set (Fin m → ℝ))

theorem flat_iff {V : Submodule ℝ (Fin m → ℝ)} : Flat (N : Set (Fin m → ℝ)) V ↔ spanSet (inside N V) = V := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    refine le_antisymm (Submodule.span_le.mpr fun v hv => ?_) (Submodule.span_mono fun v hv => ?_)
    · exact (mem_filter.mp (mem_coe.mp hv)).2
    · exact mem_coe.mpr (mem_filter.mpr ⟨mem_coe.mp (hB hv), Submodule.subset_span hv⟩)
  · intro h
    exact ⟨_, fun _ hv => mem_coe.mpr (mem_filter.mp (mem_coe.mp hv)).1, h.symm⟩

theorem spanSet_flat {B : Finset (Fin m → ℝ)} (h : B ⊆ N) : Flat (N : Set (Fin m → ℝ)) (spanSet B) :=
  ⟨B, coe_subset.mpr h, rfl⟩

theorem sub_inside {B : Finset (Fin m → ℝ)} (h : B ⊆ N) {V : Submodule ℝ (Fin m → ℝ)} :
    B ⊆ inside N V ↔ spanSet B ≤ V := by
  constructor
  · intro s
    exact Submodule.span_le.mpr fun v hv => (mem_filter.mp (s (mem_coe.mp hv))).2
  · intro s v hv
    exact mem_filter.mpr ⟨h hv, s (Submodule.subset_span (mem_coe.mpr hv))⟩

theorem flat_finite (N : Finset (Fin m → ℝ)) : {V | Flat (N : Set (Fin m → ℝ)) V}.Finite := by
  refine Set.Finite.subset (finite_toSet (N.powerset.image spanSet)) fun V hV => ?_
  exact mem_coe.mpr (mem_image.mpr ⟨inside N V, mem_powerset.mpr (filter_subset _ _), flat_iff.mp hV⟩)

def flatSet (N : Finset (Fin m → ℝ)) : Finset (Submodule ℝ (Fin m → ℝ)) := (flat_finite N).toFinset

theorem mem_flatSet {V : Submodule ℝ (Fin m → ℝ)} : V ∈ flatSet N ↔ Flat (N : Set (Fin m → ℝ)) V :=
  (flat_finite N).mem_toFinset

/-! ## The Möbius function -/

/-- The alternating count of the generating sets. -/
def signedSpans (N : Finset (Fin m → ℝ)) (V : Submodule ℝ (Fin m → ℝ)) : ℤ :=
  ∑ B ∈ N.powerset with spanSet B = V, (-1)^#B

theorem sum_signedSpans (V : Submodule ℝ (Fin m → ℝ)) :
    ∑ W ∈ (flatSet N).filter (fun W => W ≤ V), signedSpans N W =
      ∑ B ∈ (inside N V).powerset, (-1 : ℤ)^#B := by
  have e : (inside N V).powerset = N.powerset.filter fun B => spanSet B ≤ V := by
    ext B
    rw [mem_powerset, mem_filter, mem_powerset]
    constructor
    · intro h
      have : B ⊆ N := h.trans (filter_subset _ _)
      exact ⟨this, (sub_inside this).mp h⟩
    · rintro ⟨h, le⟩
      exact (sub_inside h).mpr le
  rw [e, ← sum_fiberwise_of_maps_to (g := spanSet) (t := (flatSet N).filter fun W => W ≤ V)]
  · refine sum_congr rfl fun W hW => ?_
    rw [signedSpans, filter_filter]
    refine sum_congr (filter_congr fun B _ => ?_) fun _ _ => rfl
    constructor
    · intro h; exact ⟨h ▸ (mem_filter.mp hW).2, h⟩
    · exact fun h => h.2
  · intro B hB
    obtain ⟨hB, le⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨mem_flatSet.mpr (spanSet_flat (mem_powerset.mp hB)), le⟩

theorem finsum_flats (V : Submodule ℝ (Fin m → ℝ)) (μ : Submodule ℝ (Fin m → ℝ) → ℤ) :
    ∑ᶠ W ∈ {W | Flat (N : Set (Fin m → ℝ)) W ∧ W ≤ V}, μ W = ∑ W ∈ (flatSet N).filter (fun W => W ≤ V), μ W := by
  have e : {W : Submodule ℝ (Fin m → ℝ) | Flat (N : Set (Fin m → ℝ)) W ∧ W ≤ V} =
      (((flatSet N).filter fun W => W ≤ V : Finset (Submodule ℝ (Fin m → ℝ))) : Set _) := by
    ext W
    rw [mem_coe, mem_filter, mem_flatSet]
    rfl
  rw [e, finsum_mem_coe_finset]

variable (nz : 0 ∉ N)
include nz

theorem inside_bot : inside N (⊥ : Submodule ℝ (Fin m → ℝ)) = ∅ :=
  filter_eq_empty_iff.mpr fun _ hv h => nz ((Submodule.mem_bot ℝ).mp h ▸ hv)

omit nz in
theorem flat_bot : Flat (N : Set (Fin m → ℝ)) (⊥ : Submodule ℝ (Fin m → ℝ)) :=
  ⟨∅, Set.empty_subset _, Submodule.span_empty.symm⟩

omit nz in
theorem sum_signedSpans_zero {V : Submodule ℝ (Fin m → ℝ)} (hV : Flat (N : Set (Fin m → ℝ)) V) (h : V ≠ ⊥) :
    ∑ W ∈ (flatSet N).filter (fun W => W ≤ V), signedSpans N W = 0 := by
  rw [sum_signedSpans, sum_powerset_neg_one_pow_card, ite_eq_right]
  intro e
  apply h
  rw [← flat_iff.mp hV, e, spanSet, coe_empty, Submodule.span_empty]

theorem signedSpans_bot : signedSpans N (⊥ : Submodule ℝ (Fin m → ℝ)) = 1 := by
  have h := sum_signedSpans (N := N) (⊥ : Submodule ℝ (Fin m → ℝ))
  rw [inside_bot nz, powerset_empty, sum_singleton, card_empty, pow_zero] at h
  rw [← h, sum_eq_single ⊥]
  · intro W hW ne
    exact absurd (le_bot_iff.mp (mem_filter.mp hW).2) ne
  · intro h
    exact (h (mem_filter.mpr ⟨mem_flatSet.mpr flat_bot, le_rfl⟩)).elim

theorem mobius_spans : Mobius (N : Set (Fin m → ℝ)) (signedSpans N) :=
  ⟨signedSpans_bot nz, fun V hV h => by rw [finsum_flats, sum_signedSpans_zero hV h]⟩

theorem mobius_eq {μ : Submodule ℝ (Fin m → ℝ) → ℤ} (hμ : Mobius (N : Set (Fin m → ℝ)) μ) :
    ∀ (k : ℕ) (V : Submodule ℝ (Fin m → ℝ)), finrank ℝ V = k → Flat (N : Set (Fin m → ℝ)) V → μ V = signedSpans N V := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro V hk hV
    by_cases h : V = ⊥
    · rw [h, hμ.1, signedSpans_bot nz]
    · have one := hμ.2 V hV h
      rw [finsum_flats] at one
      have two := sum_signedSpans_zero hV h
      have mem : V ∈ (flatSet N).filter fun W => W ≤ V := mem_filter.mpr ⟨mem_flatSet.mpr hV, le_rfl⟩
      rw [← add_sum_erase _ _ mem] at one two
      have same : ∑ W ∈ ((flatSet N).filter fun W => W ≤ V).erase V, μ W =
          ∑ W ∈ ((flatSet N).filter fun W => W ≤ V).erase V, signedSpans N W := by
        refine sum_congr rfl fun W hW => ?_
        obtain ⟨ne, hW⟩ := mem_erase.mp hW
        obtain ⟨hW, le⟩ := mem_filter.mp hW
        exact ih _ (hk ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le ne)) W rfl (mem_flatSet.mp hW)
      linarith

theorem mobius_function : {V | Flat (N : Set (Fin m → ℝ)) V}.Finite ∧
    ∃ μ, Mobius (N : Set (Fin m → ℝ)) μ ∧ ∀ ν, Mobius (N : Set (Fin m → ℝ)) ν → ∀ V, Flat (N : Set (Fin m → ℝ)) V → ν V = μ V :=
  ⟨flat_finite N, _, mobius_spans nz, fun _ hν V hV => mobius_eq nz hν _ V rfl hV⟩

/-- The Möbius function has the sign of the rank. -/
theorem mobius_abs {μ : Submodule ℝ (Fin m → ℝ) → ℤ} (hμ : Mobius (N : Set (Fin m → ℝ)) μ)
    {V : Submodule ℝ (Fin m → ℝ)} (hV : Flat (N : Set (Fin m → ℝ)) V) :
    |μ V| = (-1)^finrank ℝ V * signedSpans N V := by
  have e : signedSpans N V = alternating (fun v : Fin m → ℝ => v) (inside N V) := by
    rw [signedSpans, alternating]
    refine sum_congr ?_ fun _ _ => rfl
    ext B
    have im : ∀ B : Finset (Fin m → ℝ), spanOf (fun v : Fin m → ℝ => v) B = spanSet B := fun B => by
      rw [spanOf, Set.image_id']
    rw [mem_filter, mem_filter, mem_powerset, mem_powerset, im, im, flat_iff.mp hV]
    constructor
    · rintro ⟨h, e⟩
      exact ⟨(sub_inside h).mpr e.le, e⟩
    · rintro ⟨h, e⟩
      exact ⟨h.trans (filter_subset _ _), e⟩
  have sg := alternating_sign (inside N V) (fun v : Fin m → ℝ => v)
  rw [← e, show spanOf (fun v : Fin m → ℝ => v) (inside N V) = V by
    rw [spanOf, Set.image_id']; exact flat_iff.mp hV] at sg
  rw [mobius_eq nz hμ _ V rfl hV, ← abs_of_nonneg sg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-! ## Sets of normals -/

omit nz

/-- The sets of `b` normals of rank `d` whose span contains `q` normals. -/
def sets (N : Finset (Fin m → ℝ)) (d b q : ℕ) : Finset (Finset (Fin m → ℝ)) :=
  (N.powersetCard b).filter fun B => finrank ℝ (spanSet B) = d ∧ #(inside N (spanSet B)) = q

def flatsOf (N : Finset (Fin m → ℝ)) (d q : ℕ) : Finset (Submodule ℝ (Fin m → ℝ)) :=
  (flatSet N).filter fun V => finrank ℝ V = d ∧ #(inside N V) = q

theorem stratum_coe : stratum (N : Set (Fin m → ℝ)) d q = (flatsOf N d q : Set (Submodule ℝ (Fin m → ℝ))) := by
  ext V
  rw [mem_coe, flatsOf, mem_filter, mem_flatSet, stratum]
  change (Flat _ V ∧ finrank ℝ V = d ∧ {v ∈ (N : Set (Fin m → ℝ)) | v ∈ V}.ncard = q) ↔ _
  rw [inside_ncard]

include nz in
theorem first_kind {μ : Submodule ℝ (Fin m → ℝ) → ℤ} (hμ : Mobius (N : Set (Fin m → ℝ)) μ) {M : ℕ} (hM : #N ≤ M) :
    (∑ᶠ V ∈ stratum (N : Set (Fin m → ℝ)) d q, |μ V| : ℤ) = ∑ b ∈ range (M+1), (-1)^(b+d) * (#(sets N d b q) : ℤ) := by
  rw [stratum_coe, finsum_mem_coe_finset]
  have term : ∀ V ∈ flatsOf N d q, |μ V| = ∑ B ∈ N.powerset with spanSet B = V, (-1 : ℤ)^(#B + d) := by
    intro V hV
    obtain ⟨hV, rk, -⟩ := mem_filter.mp hV
    rw [mobius_abs nz hμ (mem_flatSet.mp hV), rk, signedSpans, mul_sum]
    exact sum_congr rfl fun B _ => by rw [pow_add, mul_comm]
  rw [sum_congr rfl term]
  have back : ∑ V ∈ flatsOf N d q, ∑ B ∈ N.powerset with spanSet B = V, (-1 : ℤ)^(#B + d) =
      ∑ B ∈ N.powerset with (finrank ℝ (spanSet B) = d ∧ #(inside N (spanSet B)) = q),
        (-1 : ℤ)^(#B + d) := by
    rw [← sum_fiberwise_of_maps_to (s := N.powerset.filter fun B =>
      finrank ℝ (spanSet B) = d ∧ #(inside N (spanSet B)) = q) (g := spanSet) (t := flatsOf N d q)]
    · refine sum_congr rfl fun V hV => sum_congr ?_ fun _ _ => rfl
      ext B
      rw [mem_filter, mem_filter, mem_filter]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨⟨h, (mem_filter.mp hV).2⟩, rfl⟩
      · rintro ⟨⟨h, -⟩, e⟩; exact ⟨h, e⟩
    · intro B hB
      obtain ⟨hB, h⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨mem_flatSet.mpr (spanSet_flat (mem_powerset.mp hB)), h⟩
  rw [back, ← sum_fiberwise_of_maps_to (g := card) (t := range (M+1))]
  · refine sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr ?_ fun B hB => by rw [(mem_powersetCard.mp (mem_filter.mp hB).1).2]
    ext B
    rw [mem_filter, mem_filter, sets, mem_filter, mem_powerset, mem_powersetCard]
    tauto
  · intro B hB
    have := card_le_card (mem_powerset.mp (mem_filter.mp hB).1)
    exact mem_range.mpr (by omega)

theorem second_kind : (stratum (N : Set (Fin m → ℝ)) d q).ncard = #(sets N d q q) := by
  rw [stratum_coe, Set.ncard_coe_finset]
  refine card_nbij (inside N) ?_ ?_ ?_
  · intro V hV
    obtain ⟨hV, h1, h2⟩ := mem_filter.mp (mem_coe.mp hV)
    have e := flat_iff.mp (mem_flatSet.mp hV)
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _, h2⟩, ?_⟩)
    rw [e]; exact ⟨h1, h2⟩
  · intro V hV W hW e
    have hV := flat_iff.mp (mem_flatSet.mp (mem_filter.mp (mem_coe.mp hV)).1)
    have hW := flat_iff.mp (mem_flatSet.mp (mem_filter.mp (mem_coe.mp hW)).1)
    rw [← hV, ← hW, e]
  · intro B hB
    obtain ⟨hB, h1, h2⟩ := mem_filter.mp (mem_coe.mp hB)
    obtain ⟨sub, card⟩ := mem_powersetCard.mp hB
    refine ⟨spanSet B, mem_coe.mpr (mem_filter.mpr ⟨mem_flatSet.mpr (spanSet_flat sub), h1, h2⟩), ?_⟩
    exact (eq_of_subset_of_card_le ((sub_inside sub).mpr le_rfl) (by omega)).symm

end SignProjection.Spanning.Arrangement
