module

public import Review.BinaryProductProof.SpanningLabels
public import Review.BinaryProductProof.SpanningSign

@[expose] public section

/-! # Whitney numbers of the arrangement with all nonzero binary normals -/

noncomputable section
namespace SignProjection.Spanning

open Finset Module
open scoped Classical Nat

variable {n d q : ℕ}

def normals (n : ℕ) : Set (Fin n → ℝ) := {v | (∀ x, v x = 0 ∨ v x = 1) ∧ v ≠ 0}

def Flat (V : Submodule ℝ (Fin n → ℝ)) : Prop := ∃ A ⊆ normals n, V = Submodule.span ℝ A

def flats (n d q : ℕ) : Set (Submodule ℝ (Fin n → ℝ)) :=
  {V | Flat V ∧ finrank ℝ V = d ∧ {v ∈ normals n | v ∈ V}.ncard = q-1}

def Mobius (μ : Submodule ℝ (Fin n → ℝ) → ℤ) : Prop :=
  μ ⊥ = 1 ∧ ∀ V, Flat V → V ≠ ⊥ → ∑ᶠ W ∈ {W | Flat W ∧ W ≤ V}, μ W = 0

def normalSet (n : ℕ) : Finset (Fin n → ℝ) := (Fintype.piFinset fun _ => ({0, 1} : Finset ℝ)).erase 0

theorem mem_normalSet {v : Fin n → ℝ} : v ∈ normalSet n ↔ v ∈ normals n := by
  rw [normalSet, mem_erase, Fintype.mem_piFinset]
  exact ⟨fun h => ⟨fun x => by simpa using h.2 x, h.1⟩, fun h => ⟨h.2, fun x => by simpa using h.1 x⟩⟩

/-- The normals in a subspace. -/
def inside (V : Submodule ℝ (Fin n → ℝ)) : Finset (Fin n → ℝ) := (normalSet n).filter fun v => v ∈ V

theorem inside_ncard (V : Submodule ℝ (Fin n → ℝ)) :
    {v ∈ normals n | v ∈ V}.ncard = #(inside V) := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  rw [mem_coe, inside, mem_filter, mem_normalSet]
  rfl

abbrev spanSet (A : Finset (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (A : Set (Fin n → ℝ))

theorem flat_iff {V : Submodule ℝ (Fin n → ℝ)} : Flat V ↔ spanSet (inside V) = V := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine le_antisymm (Submodule.span_le.mpr fun v hv => ?_) (Submodule.span_mono fun v hv => ?_)
    · exact (mem_filter.mp (mem_coe.mp hv)).2
    · exact mem_coe.mpr (mem_filter.mpr ⟨mem_normalSet.mpr (hA hv), Submodule.subset_span hv⟩)
  · intro h
    exact ⟨_, fun _ hv => mem_normalSet.mp (mem_filter.mp (mem_coe.mp hv)).1, h.symm⟩

theorem spanSet_flat {A : Finset (Fin n → ℝ)} (h : A ⊆ normalSet n) : Flat (spanSet A) :=
  ⟨A, fun _ hv => mem_normalSet.mp (h (mem_coe.mp hv)), rfl⟩

theorem sub_inside {A : Finset (Fin n → ℝ)} (h : A ⊆ normalSet n) {V : Submodule ℝ (Fin n → ℝ)} :
    A ⊆ inside V ↔ spanSet A ≤ V := by
  constructor
  · intro s
    exact Submodule.span_le.mpr fun v hv => (mem_filter.mp (s (mem_coe.mp hv))).2
  · intro s v hv
    exact mem_filter.mpr ⟨h hv, s (Submodule.subset_span (mem_coe.mpr hv))⟩

theorem flat_finite (n : ℕ) : {V : Submodule ℝ (Fin n → ℝ) | Flat V}.Finite := by
  refine Set.Finite.subset (finite_toSet ((normalSet n).powerset.image spanSet)) fun V hV => ?_
  exact mem_coe.mpr (mem_image.mpr ⟨inside V, mem_powerset.mpr (filter_subset _ _), flat_iff.mp hV⟩)

def flatSet (n : ℕ) : Finset (Submodule ℝ (Fin n → ℝ)) := (flat_finite n).toFinset

theorem mem_flatSet {V : Submodule ℝ (Fin n → ℝ)} : V ∈ flatSet n ↔ Flat V :=
  (flat_finite n).mem_toFinset

/-! ## The Möbius function -/

/-- The alternating count of the generating sets. -/
def signedSpans (V : Submodule ℝ (Fin n → ℝ)) : ℤ :=
  ∑ A ∈ (normalSet n).powerset with spanSet A = V, (-1)^#A

theorem sum_signedSpans (V : Submodule ℝ (Fin n → ℝ)) :
    ∑ W ∈ (flatSet n).filter (fun W => W ≤ V), signedSpans W = ∑ A ∈ (inside V).powerset, (-1 : ℤ)^#A := by
  have e : (inside V).powerset = (normalSet n).powerset.filter fun A => spanSet A ≤ V := by
    ext A
    rw [mem_powerset, mem_filter, mem_powerset]
    constructor
    · intro h
      have : A ⊆ normalSet n := h.trans (filter_subset _ _)
      exact ⟨this, (sub_inside this).mp h⟩
    · rintro ⟨h, le⟩
      exact (sub_inside h).mpr le
  rw [e, ← sum_fiberwise_of_maps_to (g := spanSet) (t := (flatSet n).filter fun W => W ≤ V)]
  · refine sum_congr rfl fun W hW => ?_
    rw [signedSpans, filter_filter]
    refine sum_congr (filter_congr fun A _ => ?_) fun _ _ => rfl
    constructor
    · intro h; exact ⟨h ▸ (mem_filter.mp hW).2, h⟩
    · exact fun h => h.2
  · intro A hA
    obtain ⟨hA, le⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨mem_flatSet.mpr (spanSet_flat (mem_powerset.mp hA)), le⟩

theorem finsum_flats (V : Submodule ℝ (Fin n → ℝ)) (μ : Submodule ℝ (Fin n → ℝ) → ℤ) :
    ∑ᶠ W ∈ {W | Flat W ∧ W ≤ V}, μ W = ∑ W ∈ (flatSet n).filter (fun W => W ≤ V), μ W := by
  have e : {W : Submodule ℝ (Fin n → ℝ) | Flat W ∧ W ≤ V} =
      (((flatSet n).filter fun W => W ≤ V : Finset (Submodule ℝ (Fin n → ℝ))) : Set _) := by
    ext W
    rw [mem_coe, mem_filter, mem_flatSet]
    rfl
  rw [e, finsum_mem_coe_finset]

theorem inside_bot : inside (⊥ : Submodule ℝ (Fin n → ℝ)) = ∅ := by
  refine filter_eq_empty_iff.mpr fun v hv h => ?_
  exact (mem_normalSet.mp hv).2 ((Submodule.mem_bot ℝ).mp h)

theorem flat_bot : Flat (⊥ : Submodule ℝ (Fin n → ℝ)) :=
  ⟨∅, Set.empty_subset _, Submodule.span_empty.symm⟩

theorem sum_signedSpans_zero {V : Submodule ℝ (Fin n → ℝ)} (hV : Flat V) (h : V ≠ ⊥) :
    ∑ W ∈ (flatSet n).filter (fun W => W ≤ V), signedSpans W = 0 := by
  rw [sum_signedSpans, sum_powerset_neg_one_pow_card, ite_eq_right]
  intro e
  apply h
  rw [← flat_iff.mp hV, e, spanSet, coe_empty, Submodule.span_empty]

theorem signedSpans_bot : signedSpans (⊥ : Submodule ℝ (Fin n → ℝ)) = 1 := by
  have h := sum_signedSpans (⊥ : Submodule ℝ (Fin n → ℝ))
  rw [inside_bot, powerset_empty, sum_singleton, card_empty, pow_zero] at h
  rw [← h, sum_eq_single ⊥]
  · intro W hW ne
    exact absurd (le_bot_iff.mp (mem_filter.mp hW).2) ne
  · intro h
    exact (h (mem_filter.mpr ⟨mem_flatSet.mpr flat_bot, le_rfl⟩)).elim

theorem exists_mobius (n : ℕ) : ∃ μ : Submodule ℝ (Fin n → ℝ) → ℤ, Mobius μ :=
  ⟨signedSpans, signedSpans_bot, fun V hV h => by rw [finsum_flats, sum_signedSpans_zero hV h]⟩

theorem mobius_eq {μ : Submodule ℝ (Fin n → ℝ) → ℤ} (hμ : Mobius μ) :
    ∀ (k : ℕ) (V : Submodule ℝ (Fin n → ℝ)), finrank ℝ V = k → Flat V → μ V = signedSpans V := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro V hk hV
    by_cases h : V = ⊥
    · rw [h, hμ.1, signedSpans_bot]
    · have one := hμ.2 V hV h
      rw [finsum_flats] at one
      have two := sum_signedSpans_zero hV h
      have mem : V ∈ (flatSet n).filter fun W => W ≤ V := mem_filter.mpr ⟨mem_flatSet.mpr hV, le_rfl⟩
      rw [← add_sum_erase _ _ mem] at one two
      have same : ∑ W ∈ ((flatSet n).filter fun W => W ≤ V).erase V, μ W =
          ∑ W ∈ ((flatSet n).filter fun W => W ≤ V).erase V, signedSpans W := by
        refine sum_congr rfl fun W hW => ?_
        obtain ⟨ne, hW⟩ := mem_erase.mp hW
        obtain ⟨hW, le⟩ := mem_filter.mp hW
        exact ih _ (hk ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le ne)) W rfl (mem_flatSet.mp hW)
      linarith

/-- The Möbius function has the sign of the rank. -/
theorem mobius_abs {μ : Submodule ℝ (Fin n → ℝ) → ℤ} (hμ : Mobius μ) {V : Submodule ℝ (Fin n → ℝ)}
    (hV : Flat V) : |μ V| = (-1)^finrank ℝ V * signedSpans V := by
  have e : signedSpans V = alternating (fun v : Fin n → ℝ => v) (inside V) := by
    rw [signedSpans, alternating]
    refine sum_congr ?_ fun _ _ => rfl
    ext A
    have im : ∀ B : Finset (Fin n → ℝ), spanOf (fun v : Fin n → ℝ => v) B = spanSet B := fun B => by
      rw [spanOf, Set.image_id']
    rw [mem_filter, mem_filter, mem_powerset, mem_powerset, im, im, flat_iff.mp hV]
    constructor
    · rintro ⟨h, e⟩
      exact ⟨(sub_inside h).mpr e.le, e⟩
    · rintro ⟨h, e⟩
      exact ⟨h.trans (filter_subset _ _), e⟩
  have sg := alternating_sign (inside V) (fun v : Fin n → ℝ => v)
  rw [← e, show spanOf (fun v : Fin n → ℝ => v) (inside V) = V by
    rw [spanOf, Set.image_id']; exact flat_iff.mp hV] at sg
  rw [mobius_eq hμ _ V rfl hV, ← abs_of_nonneg sg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-! ## Sets of normals -/

/-- The sets of `j` normals with span of dimension `d` that contains `q-1` normals. -/
def sets (n d j q : ℕ) : Finset (Finset (Fin n → ℝ)) :=
  ((normalSet n).powersetCard j).filter fun A =>
    finrank ℝ (spanSet A) = d ∧ #(inside (spanSet A)) + 1 = q

theorem capacity_inside (V : Submodule ℝ (Fin n → ℝ)) :
    {v : Fin n → ℝ | (∀ x, v x = 0 ∨ v x = 1) ∧ v ∈ V}.ncard = #(inside V) + 1 := by
  have z : (0 : Fin n → ℝ) ∉ inside V := fun h => (mem_normalSet.mp (mem_filter.mp h).1).2 rfl
  rw [← card_insert_of_notMem z, ← Set.ncard_coe_finset]
  congr 1
  ext v
  rw [mem_coe, mem_insert, inside, mem_filter, mem_normalSet]
  constructor
  · rintro ⟨b, h⟩
    by_cases e : v = 0
    · exact Or.inl e
    · exact Or.inr ⟨⟨b, e⟩, h⟩
  · rintro (rfl | ⟨⟨b, -⟩, h⟩)
    · exact ⟨fun _ => Or.inl rfl, V.zero_mem⟩
    · exact ⟨b, h⟩

theorem col_span {j : ℕ} (M : Matrix (Fin n) (Fin j) ℝ) :
    spanSet (univ.image M.col) = Submodule.span ℝ (Set.range M.col) := by
  rw [spanSet, coe_image, coe_univ, Set.image_univ]

theorem col_rank {j : ℕ} (M : Matrix (Fin n) (Fin j) ℝ) :
    finrank ℝ (spanSet (univ.image M.col)) = M.rank := by
  rw [col_span, ← Matrix.finrank_span_range_col]

theorem col_capacity {j : ℕ} (M : Matrix (Fin n) (Fin j) ℝ) :
    #(inside (spanSet (univ.image M.col))) + 1 = capacity M := by
  rw [col_span, ← capacity_inside]; rfl

/-- The lists of `j` distinct normals that satisfy the conditions of `sets`. -/
def listed (n d j q : ℕ) : Finset (Fin j → Fin n → ℝ) :=
  (Fintype.piFinset fun _ => normalSet n).filter fun C =>
    Function.Injective C ∧ univ.image C ∈ sets n d j q

theorem mem_listed {j : ℕ} (M : Matrix (Fin n) (Fin j) ℝ) : M.col ∈ listed n d j q ↔
    Binary M ∧ (Function.Injective M.col ∧ ∀ y, M.col y ≠ 0) ∧ M.rank = d ∧ capacity M = q := by
  rw [listed, mem_filter, Fintype.mem_piFinset, sets, mem_filter, col_rank, col_capacity,
    mem_powersetCard]
  constructor
  · rintro ⟨h, inj, -, h1, h2⟩
    exact ⟨fun x y => (mem_normalSet.mp (h y)).1 x, ⟨inj, fun y => (mem_normalSet.mp (h y)).2⟩, h1, h2⟩
  · rintro ⟨bin, ⟨inj, nz⟩, h1, h2⟩
    have h : ∀ y, M.col y ∈ normalSet n := fun y => mem_normalSet.mpr ⟨fun x => bin x y, nz y⟩
    refine ⟨h, inj, ⟨fun v hv => ?_, ?_⟩, h1, h2⟩
    · obtain ⟨y, -, rfl⟩ := mem_image.mp hv
      exact h y
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]

/-- A list of distinct normals is an ordered set of normals. -/
theorem sets_card (n d j q : ℕ) :
    {M : Matrix (Fin n) (Fin j) ℝ | Binary M ∧ (Function.Injective M.col ∧ ∀ y, M.col y ≠ 0) ∧
      M.rank = d ∧ capacity M = q}.ncard = j ! * #(sets n d j q) := by
  have e : {M : Matrix (Fin n) (Fin j) ℝ | Binary M ∧ (Function.Injective M.col ∧ ∀ y, M.col y ≠ 0) ∧
      M.rank = d ∧ capacity M = q}.ncard = #(listed n d j q) := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun M _ => M.col) (fun M hM => mem_coe.mpr ((mem_listed M).mpr hM))
      (fun M M' _ _ e => ?_) fun C hC => ?_
    · funext x y
      exact congrFun (congrFun e y) x
    · exact ⟨Matrix.of fun x y => C y x, (mem_listed (Matrix.of fun x y => C y x)).mp (mem_coe.mp hC), rfl⟩
  rw [e, card_eq_sum_card_fiberwise (f := fun C => univ.image C) (t := sets n d j q)
    fun C hC => mem_coe.mpr (mem_filter.mp (mem_coe.mp hC)).2.2]
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨hA', -⟩ := mem_filter.mp hA
  obtain ⟨sub, card⟩ := mem_powersetCard.mp hA'
  have count : #(univ : Finset (Fin j ≃ A)) = j ! := by
    rw [card_univ, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [card])), Fintype.card_fin]
  rw [← count]
  symm
  refine card_nbij (fun σ y => (σ y).val) ?_ ?_ ?_
  · intro σ _
    have im : univ.image (fun y => (σ y).val) = A := by
      ext v
      rw [mem_image]
      constructor
      · rintro ⟨y, -, rfl⟩; exact (σ y).property
      · intro hv; exact ⟨σ.symm ⟨v, hv⟩, mem_univ _, by simp⟩
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun y =>
      sub (σ y).property, fun y y' e => σ.injective (Subtype.ext e), ?_⟩, im⟩)
    rw [im]; exact hA
  · intro σ _ τ _ e
    exact Equiv.ext fun y => Subtype.ext (congrFun e y)
  · intro C hC
    obtain ⟨hC, im⟩ := mem_filter.mp (mem_coe.mp hC)
    obtain ⟨-, inj, -⟩ := mem_filter.mp hC
    have inA : ∀ y, C y ∈ A := fun y => im ▸ mem_image_of_mem _ (mem_univ y)
    have bij : Function.Bijective fun y => (⟨C y, inA y⟩ : A) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun y y' e => inj (congrArg Subtype.val e), by simp [card]⟩
    exact ⟨Equiv.ofBijective _ bij, mem_coe.mpr (mem_univ _), rfl⟩

theorem normalSet_card (n : ℕ) : #(normalSet n) + 1 = 2^n := by
  have z : (0 : Fin n → ℝ) ∈ Fintype.piFinset fun _ : Fin n => ({0, 1} : Finset ℝ) :=
    Fintype.mem_piFinset.mpr fun _ => by simp
  rw [normalSet, card_erase_add_one z, Fintype.card_piFinset]
  simp

/-- The number of sets of `b-1` normals of rank `d` in the stratum `q`. -/
theorem sets_count (n d j q : ℕ) :
    (#(sets n d j q) : ℚ) =
      ∑ i ∈ range (n+1), Nat.stirlingSecond (n+1) (i+1) * ((J d (i+1) (j+1) q : ℚ) / j !) := by
  have h := (sets_card n d j q).symm.trans (columns_count d n j q)
  have h : (j ! : ℚ) * #(sets n d j q) =
      ∑ i ∈ range (n+1), (Nat.stirlingSecond (n+1) (i+1) : ℚ) * J d (i+1) (j+1) q := by
    exact_mod_cast h
  have ne : (j ! : ℚ) ≠ 0 := by positivity
  rw [← mul_right_inj' ne, h, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  field_simp

/-! ## The two Whitney numbers -/

def flatsOf (n d q : ℕ) : Finset (Submodule ℝ (Fin n → ℝ)) :=
  (flatSet n).filter fun V => finrank ℝ V = d ∧ #(inside V) + 1 = q

theorem mem_flats (hq : 1 ≤ q) {V : Submodule ℝ (Fin n → ℝ)} : V ∈ flats n d q ↔ V ∈ flatsOf n d q := by
  rw [flatsOf, mem_filter, mem_flatSet, flats]
  change (Flat V ∧ finrank ℝ V = d ∧ {v ∈ normals n | v ∈ V}.ncard = q-1) ↔ _
  rw [inside_ncard]
  exact and_congr Iff.rfl (and_congr Iff.rfl (by omega))

theorem flats_coe (hq : 1 ≤ q) : flats n d q = (flatsOf n d q : Set _) := by
  ext V; rw [mem_coe]; exact mem_flats hq

/-- Whitney numbers of the first kind, by incidence count. -/
theorem first_kind {μ : Submodule ℝ (Fin n → ℝ) → ℤ} (hμ : Mobius μ) (hq : 1 ≤ q) :
    ((∑ᶠ V ∈ flats n d q, |μ V| : ℤ) : ℚ) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (2^n),
        Nat.stirlingSecond (n+1) (i+1) * ((-1)^(j+d) * (J d (i+1) (j+1) q : ℚ) / j !) := by
  have one : (∑ᶠ V ∈ flats n d q, |μ V| : ℤ) =
      ∑ j ∈ range (2^n), (-1)^(j+d) * (#(sets n d j q) : ℤ) := by
    rw [flats_coe hq, finsum_mem_coe_finset]
    have term : ∀ V ∈ flatsOf n d q, |μ V| =
        ∑ A ∈ (normalSet n).powerset with spanSet A = V, (-1 : ℤ)^(#A + d) := by
      intro V hV
      obtain ⟨hV, rk, -⟩ := mem_filter.mp hV
      rw [mobius_abs hμ (mem_flatSet.mp hV), rk, signedSpans, mul_sum]
      exact sum_congr rfl fun A _ => by rw [pow_add, mul_comm]
    rw [sum_congr rfl term]
    have back : ∑ V ∈ flatsOf n d q, ∑ A ∈ (normalSet n).powerset with spanSet A = V, (-1 : ℤ)^(#A + d) =
        ∑ A ∈ (normalSet n).powerset with
          (finrank ℝ (spanSet A) = d ∧ #(inside (spanSet A)) + 1 = q), (-1 : ℤ)^(#A + d) := by
      rw [← sum_fiberwise_of_maps_to (s := (normalSet n).powerset.filter fun A =>
        finrank ℝ (spanSet A) = d ∧ #(inside (spanSet A)) + 1 = q) (g := spanSet) (t := flatsOf n d q)]
      · refine sum_congr rfl fun V hV => sum_congr ?_ fun _ _ => rfl
        ext A
        rw [mem_filter, mem_filter, mem_filter]
        constructor
        · rintro ⟨h, rfl⟩; exact ⟨⟨h, (mem_filter.mp hV).2⟩, rfl⟩
        · rintro ⟨⟨h, -⟩, e⟩; exact ⟨h, e⟩
      · intro A hA
        obtain ⟨hA, h⟩ := mem_filter.mp hA
        exact mem_filter.mpr ⟨mem_flatSet.mpr (spanSet_flat (mem_powerset.mp hA)), h⟩
    rw [back, ← sum_fiberwise_of_maps_to (g := card) (t := range (2^n))]
    · refine sum_congr rfl fun j _ => ?_
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr ?_ fun A hA => by rw [(mem_powersetCard.mp (mem_filter.mp hA).1).2]
      ext A
      rw [mem_filter, mem_filter, sets, mem_filter, mem_powerset, mem_powersetCard]
      tauto
    · intro A hA
      have := card_le_card (mem_powerset.mp (mem_filter.mp hA).1)
      have := normalSet_card n
      exact mem_range.mpr (by omega)
  rw [one, sum_comm]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [sets_count, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Whitney numbers of the second kind, by incidence count. -/
theorem second_kind (hq : 1 ≤ q) :
    ((flats n d q).ncard : ℚ) =
      ∑ i ∈ range (n+1), Nat.stirlingSecond (n+1) (i+1) * ((J d (i+1) q q : ℚ) / (q-1)!) := by
  obtain ⟨j, rfl⟩ : ∃ j, q = j+1 := ⟨q-1, by omega⟩
  rw [Nat.add_sub_cancel, ← sets_count, flats_coe hq, Set.ncard_coe_finset]
  congr 1
  refine card_nbij inside ?_ ?_ ?_
  · intro V hV
    obtain ⟨hV, h1, h2⟩ := mem_filter.mp (mem_coe.mp hV)
    have e := flat_iff.mp (mem_flatSet.mp hV)
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _, by omega⟩, ?_⟩)
    rw [e]; exact ⟨h1, h2⟩
  · intro V hV W hW e
    have hV := flat_iff.mp (mem_flatSet.mp (mem_filter.mp (mem_coe.mp hV)).1)
    have hW := flat_iff.mp (mem_flatSet.mp (mem_filter.mp (mem_coe.mp hW)).1)
    rw [← hV, ← hW, e]
  · intro A hA
    obtain ⟨hA, h1, h2⟩ := mem_filter.mp (mem_coe.mp hA)
    obtain ⟨sub, card⟩ := mem_powersetCard.mp hA
    refine ⟨spanSet A, mem_coe.mpr (mem_filter.mpr ⟨mem_flatSet.mpr (spanSet_flat sub), h1, h2⟩), ?_⟩
    exact (eq_of_subset_of_card_le ((sub_inside sub).mpr le_rfl) (by omega)).symm

end SignProjection.Spanning
