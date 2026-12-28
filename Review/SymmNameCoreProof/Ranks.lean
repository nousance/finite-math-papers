module

public import Review.SymmNameCoreProof.Atom
public import Review.SymmNameFlatsProof.Main
public import Review.SymmNameImplicationsProof.Perp

@[expose] public section

/-! # Coordinate ranks of a subspace of `ℚ^n` -/

noncomputable section
namespace FiniteMath.SymmName
open Finset Module

variable {t m : ℕ}

theorem map_ker {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
    [FiniteDimensional ℚ E] (f : E →ₗ[ℚ] F) (D : Submodule ℚ E) :
    finrank ℚ (D.map f) + finrank ℚ (D ⊓ LinearMap.ker f : Submodule ℚ E) = finrank ℚ D := by
  have h := (f.domRestrict D).finrank_range_add_finrank_ker
  have h1 : LinearMap.range (f.domRestrict D) = D.map f := by
    ext y; simp [LinearMap.mem_range, Submodule.mem_map]
  have h2 : finrank ℚ (LinearMap.ker (f.domRestrict D)) = finrank ℚ (D ⊓ LinearMap.ker f : Submodule ℚ E) := by
    rw [← Submodule.map_comap_subtype, LinearEquiv.finrank_eq (Submodule.equivMapOfInjective D.subtype D.injective_subtype _)]
    congr 1
  rw [← h, h1, h2]

/-- Vectors vanishing outside `T`. -/
def supp (T : Finset (Fin t)) : Submodule ℚ (Fin t → ℚ) where
  carrier := {x | ∀ i ∉ T, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  smul_mem' := fun c x hx i hi => by simp [hx i hi]

theorem mem_supp {T : Finset (Fin t)} {x : Fin t → ℚ} : x ∈ supp T ↔ ∀ i ∉ T, x i = 0 := Iff.rfl

/-- Restriction of a vector to the positions in `T`. -/
def res (T : Finset (Fin t)) : (Fin t → ℚ) →ₗ[ℚ] ({i // i ∈ T} → ℚ) := LinearMap.funLeft ℚ ℚ Subtype.val

theorem supp_eq (T : Finset (Fin t)) :
    supp T = Submodule.span ℚ ((fun i => Pi.single i (1:ℚ)) '' (T : Set (Fin t))) := by
  apply le_antisymm
  · intro x hx
    have : x = ∑ i, x i • Pi.single i (1:ℚ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ T
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [hx i hi, zero_smul]; exact zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩ j hj
    simp only [Pi.single_apply]
    rw [ite_eq_right]; rintro rfl; exact hj hi

theorem finrank_supp (T : Finset (Fin t)) : finrank ℚ (supp T) = T.card := by
  have h : LinearIndependent ℚ fun i : T => (Pi.single (i:Fin t) (1:ℚ) : Fin t → ℚ) :=
    (Pi.linearIndependent_single_one (Fin t) ℚ).comp _ Subtype.val_injective
  have := finrank_span_eq_card h
  rw [supp_eq, ← Fintype.card_coe T, ← this]
  have e : Set.range (fun i : T => (Pi.single (i:Fin t) (1:ℚ) : Fin t → ℚ)) =
      (fun i => Pi.single i (1:ℚ)) '' (T : Set (Fin t)) := by ext; simp
  rw [← e]

/-- The vectors `e_i` modulo `D`: the columns of a basis matrix of the relations. -/
def cols (D : Submodule ℚ (Fin t → ℚ)) : Fin t → (Fin t → ℚ) ⧸ D := fun i => D.mkQ (Pi.single i 1)

theorem vrank_cols (D : Submodule ℚ (Fin t → ℚ)) (T : Finset (Fin t)) :
    vrank (cols D) T + finrank ℚ (D ⊓ supp T : Submodule ℚ (Fin t → ℚ)) = T.card := by
  have h := map_ker D.mkQ (supp T)
  rw [finrank_supp, Submodule.ker_mkQ, inf_comm] at h
  rw [← h]
  congr 1
  unfold vrank
  rw [supp_eq, Submodule.map_span, Set.image_image]
  rfl

theorem perp_res (D : Submodule ℚ (Fin t → ℚ)) (T : Finset (Fin t)) :
    finrank ℚ ((perp D).map (res T)) + finrank ℚ (D ⊓ supp T : Submodule ℚ (Fin t → ℚ)) = T.card := by
  have h1 := map_ker (res T) (perp D)
  have h2 : perp D ⊓ LinearMap.ker (res T) = perp (D ⊔ supp T) := by
    ext x
    rw [Submodule.mem_inf, mem_perp, mem_perp, LinearMap.mem_ker]
    constructor
    · rintro ⟨h, h'⟩ v hv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      rw [dotProduct_add, h a ha, zero_add]
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ T
      · rw [show x i = 0 from congrFun h' ⟨i, hi⟩, zero_mul]
      · rw [hb i hi, mul_zero]
    · intro h
      refine ⟨fun v hv => h v (Submodule.mem_sup_left hv), ?_⟩
      funext i
      have := h (Pi.single i 1) (Submodule.mem_sup_right (by
        intro j hj; rw [Pi.single_apply, ite_eq_right]; rintro rfl; exact hj i.2))
      rw [dotProduct_single, mul_one] at this
      exact this
  have h3 := finrank_perp D
  have h4 := finrank_perp (D ⊔ supp T)
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq D (supp T)
  rw [h2] at h1
  rw [finrank_supp] at h5
  omega

/-- Reading the coordinates listed by `g`. -/
abbrev pick (g : Fin m → Fin t) : (Fin t → ℚ) →ₗ[ℚ] (Fin m → ℚ) := LinearMap.funLeft ℚ ℚ g

theorem ker_pick {g : Fin m → Fin t} {X : Finset (Fin t)} (hX : ∀ i, i ∈ X ↔ i ∉ Set.range g) :
    LinearMap.ker (pick g) = supp X := by
  ext x
  rw [LinearMap.mem_ker, mem_supp]
  constructor
  · intro h i hi
    rw [hX, not_not] at hi
    obtain ⟨j, rfl⟩ := hi
    exact congrFun h j
  · intro h; funext j
    exact h (g j) (by rw [hX, not_not]; exact ⟨j, rfl⟩)

theorem pick_surj {g : Fin m → Fin t} (hg : Function.Injective g) : Function.Surjective (pick g) :=
  LinearMap.funLeft_surjective_of_injective ℚ ℚ g hg

theorem dim_pick {g : Fin m → Fin t} {X : Finset (Fin t)} (hX : ∀ i, i ∈ X ↔ i ∉ Set.range g)
    (D : Submodule ℚ (Fin t → ℚ)) :
    finrank ℚ (D.map (pick g)) + X.card = finrank ℚ D + vrank (cols D) X := by
  have h1 := map_ker (pick g) D
  rw [ker_pick hX] at h1
  have := vrank_cols D X
  omega

/-- Contraction: ranks of the projected space. -/
theorem rank_contract {g : Fin m → Fin t} (hg : Function.Injective g) {X : Finset (Fin t)}
    (hX : ∀ i, i ∈ X ↔ i ∉ Set.range g) (D : Submodule ℚ (Fin t → ℚ)) (T : Finset (Fin m)) :
    finrank ℚ ((perp (D.map (pick g))).map (res T)) + vrank (cols D) X =
      vrank (cols D) (X ∪ T.image g) := by
  have h1 := perp_res (D.map (pick g)) T
  have h2 := vrank_cols D X
  have h3 := vrank_cols D (X ∪ T.image g)
  have h4 := map_ker (pick g) (D ⊓ supp (X ∪ T.image g))
  have e1 : (D ⊓ supp (X ∪ T.image g)).map (pick g) = D.map (pick g) ⊓ supp T := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, fun j hj => hs (g j) ?_⟩
      rw [mem_union, not_or]
      refine ⟨by rw [hX, not_not]; exact ⟨j, rfl⟩, fun h => ?_⟩
      obtain ⟨j', h', e⟩ := mem_image.1 h
      exact hj (hg e ▸ h')
    · rintro ⟨⟨x, hx, rfl⟩, hs⟩
      refine ⟨x, ⟨hx, fun i hi => ?_⟩, rfl⟩
      rw [mem_union, not_or, hX, not_not] at hi
      obtain ⟨⟨j, rfl⟩, hj⟩ := hi
      exact hs j fun h => hj (mem_image_of_mem g h)
  have e2 : D ⊓ supp (X ∪ T.image g) ⊓ LinearMap.ker (pick g) = D ⊓ supp X := by
    rw [ker_pick hX, inf_assoc]
    congr 1
    refine inf_eq_right.2 fun x hx i hi => hx i fun h => hi (mem_union_left _ h)
  have e3 : (X ∪ T.image g).card = X.card + T.card := by
    rw [card_union_of_disjoint, card_image_of_injective _ hg]
    rw [disjoint_left]; intro i hi hi'
    obtain ⟨j, -, rfl⟩ := mem_image.1 hi'
    exact (hX _).1 hi ⟨j, rfl⟩
  rw [e1, e2] at h4
  omega

end FiniteMath.SymmName
