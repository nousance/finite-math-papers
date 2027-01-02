module

public import Review.BinaryProductProof.GrowSteps

@[expose] public section

/-! # Adding one column at a time -/

noncomputable section
namespace SignProjection.Grow

open Finset Spanning
open scoped Classical

variable {r b : ℕ}

def axesOf (K : Finset (Fin r)) : Finset (Space r) := K.image fun i => Pi.single i 1

def pivots (C : Fin b → Space r) : Finset (Space r) :=
  (univ.filter fun y => C y ∉ Submodule.span ℝ (C '' {z | z < y})).image C

/-! ## Forms supported on a set of axes -/

theorem single_inj {i j : Fin r} (h : (Pi.single i 1 : Space r) = Pi.single j 1) : i = j := by
  by_contra ne
  have := congrFun h i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne ne] at this
  norm_num at this

theorem mem_axesOf {K : Finset (Fin r)} {j : Fin r} : (Pi.single j 1 : Space r) ∈ axesOf K ↔ j ∈ K := by
  unfold axesOf
  rw [mem_image]
  exact ⟨fun ⟨i, hi, e⟩ => single_inj e ▸ hi, fun h => ⟨j, h, rfl⟩⟩

theorem axesOf_inj {K K' : Finset (Fin r)} (h : axesOf K = axesOf K') : K = K' := by
  ext j
  rw [← mem_axesOf, h, mem_axesOf]

theorem axesOf_card (K : Finset (Fin r)) : #(axesOf K) = #K := card_image_of_injective _ fun _ _ => single_inj

theorem mem_span_axes {K : Finset (Fin r)} {f : Space r} : f ∈ spanP (axesOf K) ↔ ∀ i ∉ K, f i = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      exact fun i hi => Pi.single_eq_of_ne (fun e => hi (by rw [e]; exact hj)) _
    | zero => exact fun _ _ => rfl
    | add x y _ _ hx hy => exact fun i hi => by rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
    | smul c x _ hx => exact fun i hi => by rw [Pi.smul_apply, hx i hi, smul_zero]
  · intro h
    have e : f = ∑ i ∈ K, f i • (Pi.single i 1 : Space r) := by
      funext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq]
      split
      · rfl
      · exact h j ‹_›
    rw [e]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_coe.mpr (mem_axesOf.mpr hi)))

/-! ## The last step of a list -/

theorem image_before (C : Fin b → Space r) (c : Space r) (y : Fin b) :
    (Fin.snoc C c : Fin (b+1) → Space r) '' {z | z < y.castSucc} = C '' {z | z < y} := by
  ext f
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : z.val < y.val := hz
    have hz'' : z.val < b := hz'.trans y.isLt
    refine ⟨z.castLT hz'', hz', ?_⟩
    have := Fin.snoc_castSucc (α := fun _ => Space r) c C (z.castLT hz'')
    rw [Fin.castSucc_castLT] at this
    exact this.symm
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.castSucc, hz, Fin.snoc_castSucc (α := fun _ => Space r) c C z⟩

theorem image_last (C : Fin b → Space r) (c : Space r) :
    (Fin.snoc C c : Fin (b+1) → Space r) '' {z | z < Fin.last b} = Set.range C := by
  ext f
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : z.val < b := hz
    refine ⟨z.castLT hz', ?_⟩
    have := Fin.snoc_castSucc (α := fun _ => Space r) c C (z.castLT hz')
    rw [Fin.castSucc_castLT] at this
    exact this.symm
  · rintro ⟨z, rfl⟩
    exact ⟨z.castSucc, Fin.castSucc_lt_last z, Fin.snoc_castSucc (α := fun _ => Space r) c C z⟩

theorem mem_pivots {C : Fin b → Space r} {f : Space r} :
    f ∈ pivots C ↔ ∃ y, C y ∉ Submodule.span ℝ (C '' {z | z < y}) ∧ C y = f := by
  unfold pivots
  simp

theorem pivots_snoc (C : Fin b → Space r) (c : Space r) : pivots (Fin.snoc C c : Fin (b+1) → Space r) =
    if c ∈ Submodule.span ℝ (Set.range C) then pivots C else insert c (pivots C) := by
  have old : ∀ y : Fin b, (Fin.snoc C c : Fin (b+1) → Space r) y.castSucc = C y :=
    fun y => Fin.snoc_castSucc (α := fun _ => Space r) c C y
  have new : (Fin.snoc C c : Fin (b+1) → Space r) (Fin.last b) = c := Fin.snoc_last (α := fun _ => Space r) c C
  ext f
  have key : f ∈ pivots (Fin.snoc C c : Fin (b+1) → Space r) ↔
      f ∈ pivots C ∨ (c ∉ Submodule.span ℝ (Set.range C) ∧ c = f) := by
    rw [mem_pivots, mem_pivots, Fin.exists_fin_succ']
    simp only [image_before, image_last, old, new]
  rw [key]
  split
  · simp [*]
  · simp only [mem_insert, *, not_false_eq_true, true_and]
    rw [or_comm, eq_comm]

theorem span_pivots (C : Fin b → Space r) : spanP (pivots C) = Submodule.span ℝ (Set.range C) := by
  induction b with
  | zero =>
    have : pivots C = ∅ := by
      ext f; rw [mem_pivots]; simp
    rw [this, spanP, coe_empty, Set.range_eq_empty]
  | succ b ih =>
    obtain ⟨C', c, rfl⟩ : ∃ (C' : Fin b → Space r) (c : Space r), C = Fin.snoc C' c :=
      ⟨Fin.init C, C (Fin.last b), (Fin.snoc_init_self (α := fun _ => Space r) C).symm⟩
    have rng : Set.range (Fin.snoc C' c : Fin (b+1) → Space r) = insert c (Set.range C') := by
      ext f
      rw [Set.mem_range, Fin.exists_fin_succ', Set.mem_insert_iff, Set.mem_range]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [or_comm, eq_comm]
    rw [pivots_snoc, rng]
    split
    · rw [ih, Submodule.span_insert_eq_span ‹_›]
    · rw [spanP, coe_insert, Submodule.span_insert, Submodule.span_insert, ← ih C']

/-! ## Lists with given pivots -/

variable {T : Finset (Space r)} {K : Finset (Fin r)}

def walks (T : Finset (Space r)) (K : Finset (Fin r)) (b : ℕ) : Finset (Fin b → Space r) :=
  (Fintype.piFinset fun _ => T).filter fun C => Function.Injective C ∧ pivots C = axesOf K

theorem mem_walks {C : Fin b → Space r} :
    C ∈ walks T K b ↔ (∀ y, C y ∈ T) ∧ Function.Injective C ∧ pivots C = axesOf K := by
  rw [walks, mem_filter, Fintype.mem_piFinset]

/-- The forms of `T` supported on `K`. -/
def within (T : Finset (Space r)) (K : Finset (Fin r)) : Finset (Space r) := T.filter fun f => ∀ i ∉ K, f i = 0

theorem walks_span {C : Fin b → Space r} (h : C ∈ walks T K b) {f : Space r} :
    f ∈ Submodule.span ℝ (Set.range C) ↔ ∀ i ∉ K, f i = 0 := by
  rw [← span_pivots, (mem_walks.mp h).2.2, mem_span_axes]

theorem walks_within {C : Fin b → Space r} (h : C ∈ walks T K b) : univ.image C ⊆ within T K := by
  intro f hf
  obtain ⟨y, -, rfl⟩ := mem_image.mp hf
  exact mem_filter.mpr ⟨(mem_walks.mp h).1 y, (walks_span h).mp (Submodule.subset_span ⟨y, rfl⟩)⟩

theorem walks_image {C : Fin b → Space r} (h : C ∈ walks T K b) : #(univ.image C) = b := by
  rw [card_image_of_injective _ (mem_walks.mp h).2.1, card_univ, Fintype.card_fin]

theorem snoc_injective_iff {C : Fin b → Space r} {c : Space r} :
    Function.Injective (Fin.snoc C c : Fin (b+1) → Space r) ↔ Function.Injective C ∧ c ∉ univ.image C := by
  constructor
  · intro h
    refine ⟨fun x y e => ?_, fun hc => ?_⟩
    · have := @h x.castSucc y.castSucc (by simpa only [Fin.snoc_castSucc] using e)
      exact Fin.castSucc_injective _ this
    · obtain ⟨y, -, e⟩ := mem_image.mp hc
      have := @h y.castSucc (Fin.last b) (by simpa only [Fin.snoc_castSucc, Fin.snoc_last] using e)
      exact absurd this (Fin.castSucc_lt_last y).ne
  · rintro ⟨inj, new⟩ x y
    refine Fin.lastCases ?_ (fun x => ?_) x <;> refine Fin.lastCases ?_ (fun y => ?_) y
    · exact fun _ => rfl
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact fun e => (new (mem_image.mpr ⟨y, mem_univ _, e.symm⟩)).elim
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact fun e => (new (mem_image.mpr ⟨x, mem_univ _, e⟩)).elim
    · simp only [Fin.snoc_castSucc]
      exact fun e => congrArg _ (inj e)

/-- The last step uses one unused dependent form or adds one axis. -/
theorem snoc_walks (axes : ∀ j, (Pi.single j 1 : Space r) ∈ T) {C : Fin b → Space r} {c : Space r} :
    (Fin.snoc C c : Fin (b+1) → Space r) ∈ walks T K (b+1) ↔
      (C ∈ walks T K b ∧ c ∈ within T K \ univ.image C) ∨
        ∃ j ∈ K, c = Pi.single j 1 ∧ C ∈ walks T (K.erase j) b := by
  have all : (∀ y, (Fin.snoc C c : Fin (b+1) → Space r) y ∈ T) ↔ (∀ y, C y ∈ T) ∧ c ∈ T := by
    rw [Fin.forall_fin_succ']; simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [mem_walks, all, snoc_injective_iff, pivots_snoc]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    split at h5
    · rename_i dep
      have hC : C ∈ walks T K b := mem_walks.mpr ⟨h1, h3, h5⟩
      exact Or.inl ⟨hC, mem_sdiff.mpr ⟨mem_filter.mpr ⟨h2, (walks_span hC).mp dep⟩, h4⟩⟩
    · rename_i ind
      right
      have hc : c ∈ axesOf K := h5 ▸ mem_insert_self _ _
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hc
      refine ⟨j, hj, rfl, mem_walks.mpr ⟨h1, h3, ?_⟩⟩
      have no : (Pi.single j 1 : Space r) ∉ pivots C := fun h =>
        ind (by rw [← span_pivots]; exact Submodule.subset_span h)
      rw [← erase_insert no, h5]
      ext f
      rw [mem_erase, axesOf, axesOf, mem_image, mem_image]
      constructor
      · rintro ⟨ne, i, hi, rfl⟩
        exact ⟨i, mem_erase.mpr ⟨fun e => ne (by rw [e]), hi⟩, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨ne, hi⟩ := mem_erase.mp hi
        exact ⟨fun e => ne (single_inj e), i, hi, rfl⟩
  · rintro (⟨hC, hc⟩ | ⟨j, hj, rfl, hC⟩)
    · obtain ⟨h1, h3, h5⟩ := mem_walks.mp hC
      obtain ⟨hc, h4⟩ := mem_sdiff.mp hc
      obtain ⟨h2, sup⟩ := mem_filter.mp hc
      rw [ite_eq_left ((walks_span hC).mpr sup)]
      exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    · obtain ⟨h1, h3, h5⟩ := mem_walks.mp hC
      have ind : (Pi.single j 1 : Space r) ∉ Submodule.span ℝ (Set.range C) := by
        rw [walks_span hC]
        intro h
        have := h j (notMem_erase _ _)
        rw [Pi.single_eq_same] at this
        norm_num at this
      rw [ite_eq_right ind, h5]
      refine ⟨⟨h1, axes j⟩, ⟨h3, fun h => ?_⟩, ?_⟩
      · obtain ⟨y, -, e⟩ := mem_image.mp h
        exact ind (Submodule.subset_span ⟨y, e⟩)
      · conv_rhs => rw [← insert_erase hj, axesOf, image_insert]
        rfl

theorem snoc_inj {C C' : Fin b → Space r} {c c' : Space r}
    (h : (Fin.snoc C c : Fin (b+1) → Space r) = Fin.snoc C' c') : C = C' ∧ c = c' := by
  constructor
  · have := congrArg (Fin.init (α := fun _ => Space r)) h
    rwa [Fin.init_snoc, Fin.init_snoc] at this
  · have := congrFun h (Fin.last b)
    rwa [Fin.snoc_last, Fin.snoc_last] at this

theorem walks_succ (axes : ∀ j, (Pi.single j 1 : Space r) ∈ T) (K : Finset (Fin r)) (b : ℕ) :
    (#(walks T K (b+1)) : ℤ) =
      ∑ j ∈ K, (#(walks T (K.erase j) b) : ℤ) + (#(within T K) - b) * #(walks T K b) := by
  let X := (walks T K b).sigma fun C => within T K \ univ.image C
  let f : ((_ : Fin b → Space r) × Space r) → Fin (b+1) → Space r := fun p => Fin.snoc p.1 p.2
  let Y := K.sigma fun j => walks T (K.erase j) b
  let g : ((_ : Fin r) × (Fin b → Space r)) → Fin (b+1) → Space r := fun p => Fin.snoc p.2 (Pi.single p.1 1)
  have fi : Function.Injective f := by
    rintro ⟨C, c⟩ ⟨C', c'⟩ h
    obtain ⟨rfl, rfl⟩ := snoc_inj h
    rfl
  have gi : Function.Injective g := by
    rintro ⟨j, C⟩ ⟨j', C'⟩ h
    obtain ⟨rfl, e⟩ := snoc_inj h
    obtain rfl := single_inj e
    rfl
  have eq : walks T K (b+1) = X.image f ∪ Y.image g := by
    ext C
    obtain ⟨C, c, rfl⟩ : ∃ (C' : Fin b → Space r) (c : Space r), C = Fin.snoc C' c :=
      ⟨Fin.init C, C (Fin.last b), (Fin.snoc_init_self (α := fun _ => Space r) C).symm⟩
    rw [snoc_walks axes, mem_union, mem_image, mem_image]
    refine or_congr ⟨fun h => ⟨⟨C, c⟩, mem_sigma.mpr h, rfl⟩, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨⟨C', c'⟩, h, e⟩
      obtain ⟨rfl, rfl⟩ := snoc_inj e
      exact mem_sigma.mp h
    · rintro ⟨j, hj, rfl, h⟩
      exact ⟨⟨j, C⟩, mem_sigma.mpr ⟨hj, h⟩, rfl⟩
    · rintro ⟨⟨j, C'⟩, h, e⟩
      obtain ⟨rfl, rfl⟩ := snoc_inj e
      obtain ⟨hj, h⟩ := mem_sigma.mp h
      exact ⟨j, hj, rfl, h⟩
  have disj : Disjoint (X.image f) (Y.image g) := by
    rw [disjoint_left]
    intro C h h'
    obtain ⟨⟨C, c⟩, l, rfl⟩ := mem_image.mp h
    obtain ⟨⟨j, C'⟩, k, e⟩ := mem_image.mp h'
    obtain ⟨rfl, rfl⟩ := snoc_inj e
    obtain ⟨hj, k⟩ := mem_sigma.mp k
    have a := (mem_walks.mp (mem_sigma.mp l).1).2.2
    have b := (mem_walks.mp k).2.2
    have := axesOf_inj (a.symm.trans b)
    exact notMem_erase j K (this ▸ hj)
  rw [eq, card_union_of_disjoint disj, card_image_of_injective _ fi, card_image_of_injective _ gi,
    card_sigma, card_sigma]
  have each : ∀ C ∈ walks T K b, (#(within T K \ univ.image C) : ℤ) = #(within T K) - b := by
    intro C hC
    have sub := walks_within hC
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub), walks_image hC]
  push_cast
  rw [sum_congr rfl each, sum_const, nsmul_eq_mul]
  ring

theorem walks_empty (nz : (0 : Space r) ∉ T) : ∀ b, #(walks T ∅ b) = if b = 0 then 1 else 0
  | 0 => by
    rw [ite_eq_left rfl, card_eq_one]
    refine ⟨Fin.elim0, eq_singleton_iff_unique_mem.mpr ⟨mem_walks.mpr ⟨fun y => y.elim0, fun y => y.elim0, ?_⟩,
      fun C _ => funext fun y => y.elim0⟩⟩
    ext f; rw [mem_pivots]; simp [axesOf]
  | b+1 => by
    rw [ite_eq_right (Nat.succ_ne_zero b), card_eq_zero]
    refine eq_empty_of_forall_notMem fun C hC => nz ?_
    have h := (walks_span hC).mp (Submodule.subset_span ⟨0, rfl⟩)
    rw [show (0 : Space r) = C 0 from funext fun i => (h i (notMem_empty i)).symm]
    exact (mem_walks.mp hC).1 0

theorem walks_long (h : #(within T K) < b) : #(walks T K b) = 0 := by
  rw [card_eq_zero]
  refine eq_empty_of_forall_notMem fun C hC => ?_
  have := card_le_card (walks_within hC)
  rw [walks_image hC] at this
  omega

theorem walks_short (h : b < #K) : #(walks T K b) = 0 := by
  rw [card_eq_zero]
  refine eq_empty_of_forall_notMem fun C hC => ?_
  have a := (mem_walks.mp hC).2.2
  have c : #(pivots C) ≤ b := by
    refine (card_le_card (image_subset_image (filter_subset _ _))).trans ?_
    exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  rw [a, axesOf_card] at c
  omega

/-! ## The form of the statement -/

def A (T : Set (Space r)) (K : Finset (Fin r)) (t : ℕ) : ℕ :=
  {C : Fin (#K+t) → Space r | Function.Injective C ∧ (∀ y, C y ∈ T) ∧ pivots C = axesOf K}.ncard

def e (T : Set (Space r)) (K : Finset (Fin r)) : ℕ :=
  {f | f ∈ T ∧ (∀ i ∉ K, f i = 0) ∧ f ∉ axesOf K}.ncard

theorem A_eq (T : Finset (Space r)) (K : Finset (Fin r)) (t : ℕ) : A (T : Set (Space r)) K t = #(walks T K (#K+t)) := by
  rw [A, ← Set.ncard_coe_finset (walks T K (#K+t))]
  congr 1
  ext C
  rw [mem_coe, mem_walks]
  simp only [Set.mem_ofPred_eq, mem_coe]
  tauto

theorem e_eq (axes : ∀ j, (Pi.single j 1 : Space r) ∈ T) (K : Finset (Fin r)) :
    e (T : Set (Space r)) K + #K = #(within T K) := by
  have sub : axesOf K ⊆ within T K := by
    intro f hf
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hf
    exact mem_filter.mpr ⟨axes j, fun i hi => Pi.single_eq_of_ne (fun h => hi (by rw [h]; exact hj)) _⟩
  have eq : {f | f ∈ (T : Set (Space r)) ∧ (∀ i ∉ K, f i = 0) ∧ f ∉ axesOf K} = (within T K \ axesOf K : Finset _) := by
    ext f
    rw [mem_coe, mem_sdiff, within, mem_filter, and_assoc]; rfl
  rw [e, eq, Set.ncard_coe_finset, card_sdiff_of_subset sub, axesOf_card]
  have := card_le_card sub
  rw [axesOf_card] at this
  omega

theorem ordering_finset (axes : ∀ j, (Pi.single j 1 : Space r) ∈ T) (nz : (0 : Space r) ∉ T) :
    A (T : Set (Space r)) ∅ 0 = 1 ∧ (∀ K t, e (T : Set (Space r)) K < t → A (T : Set (Space r)) K t = 0) ∧
    (∀ K, K.Nonempty → A (T : Set (Space r)) K 0 = ∑ j ∈ K, A (T : Set (Space r)) (K.erase j) 0) ∧
    ∀ K t, 1 ≤ t → (A (T : Set (Space r)) K t : ℤ) = ∑ j ∈ K, (A (T : Set (Space r)) (K.erase j) t : ℤ) +
      (e (T : Set (Space r)) K - t + 1) * A (T : Set (Space r)) K (t-1) := by
  have er : ∀ (K : Finset (Fin r)) (t : ℕ), ∀ j ∈ K, A (T : Set (Space r)) (K.erase j) t = #(walks T (K.erase j) (#K+t-1)) := by
    intro K t j hj
    have pos := card_pos.mpr ⟨j, hj⟩
    rw [A_eq]
    rw [card_erase_of_mem hj, show #K - 1 + t = #K + t - 1 by omega]
  refine ⟨?_, fun K t h => ?_, fun K hK => ?_, fun K t ht => ?_⟩
  · rw [A_eq]
    exact (walks_empty nz _).trans (ite_eq_left rfl)
  · rw [A_eq]
    exact walks_long (by have := e_eq axes K; omega)
  · have pos := card_pos.mpr hK
    have h := walks_succ axes K (#K-1)
    rw [show #K - 1 + 1 = #K by omega, walks_short (b := #K-1) (by omega)] at h
    rw [A_eq, sum_congr rfl (er K 0)]
    simp only [Nat.add_zero]
    have h' : (#(walks T K #K) : ℤ) = ((∑ j ∈ K, #(walks T (K.erase j) (#K-1)) : ℕ) : ℤ) := by
      rw [h, Nat.cast_sum]; ring
    exact_mod_cast h'
  · have h := walks_succ axes K (#K+t-1)
    rw [show #K + t - 1 + 1 = #K + t by omega] at h
    rw [A_eq, h, A_eq, show #K + (t-1) = #K + t - 1 by omega]
    congr 1
    · exact sum_congr rfl fun j hj => by rw [er K t j hj]
    · rw [← e_eq axes K]
      have : ((#K+t-1 : ℕ) : ℤ) = #K + t - 1 := by omega
      rw [this]; push_cast; ring

/-- The recurrence for the forms of a spanning set of points. -/
theorem ordering {P : Finset (Space r)} (hP : P ⊆ half r) (sp : Spans P) :
    A (tests P) ∅ 0 = 1 ∧ (∀ K t, e (tests P) K < t → A (tests P) K t = 0) ∧
    (∀ K, K.Nonempty → A (tests P) K 0 = ∑ j ∈ K, A (tests P) (K.erase j) 0) ∧
    ∀ K t, 1 ≤ t → (A (tests P) K t : ℤ) =
      ∑ j ∈ K, (A (tests P) (K.erase j) t : ℤ) + (e (tests P) K - t + 1) * A (tests P) K (t-1) := by
  have fin := tests_finite sp
  rw [← fin.coe_toFinset]
  refine ordering_finset (fun j => fin.mem_toFinset.mpr (axes_tests hP (mem_coe.mpr (mem_axes.mpr ⟨j, rfl⟩)))) ?_
  rw [fin.mem_toFinset]
  rintro ⟨⟨i, hi, -⟩, -⟩
  exact absurd hi (lt_irrefl _)

end SignProjection.Grow
