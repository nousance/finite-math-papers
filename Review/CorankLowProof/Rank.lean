module

public import Review.CorankLowProof.Gap

@[expose] public section

/-! # Rank and types of repeated rows -/

noncomputable section
namespace CorankLow

open Finset Matrix
open scoped Classical

set_option linter.unusedSectionVars false

variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P] {p y : ℕ}

theorem rank_tr (x : I → J → Bool) : (mat (tr x)).rank = (mat x).rank := by
  rw [mat_tr, Matrix.rank_transpose]

theorem rank_rows (x : I → J → Bool) :
    (mat x).rank = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => vec (x i))) :=
  (Matrix.finrank_span_range_row (mat x)).symm

theorem sg_smul (b : Bool) (v : J → Bool) : vec (fun j => xor b (v j)) = sg b • vec v := by
  funext j; simp [vec]

theorem span_build_le (f : I → P) (s : I → Bool) (V : P → J → Bool) :
    Submodule.span ℝ (Set.range fun i => vec (build f s V i)) ≤
      Submodule.span ℝ (Set.range fun a => vec (V a)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  change vec (fun j => xor (s i) (V (f i) j)) ∈ _
  rw [sg_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f i, rfl⟩)

theorem span_build {f : I → P} (hf : Function.Surjective f) (s : I → Bool) (V : P → J → Bool) :
    Submodule.span ℝ (Set.range fun i => vec (build f s V i)) =
      Submodule.span ℝ (Set.range fun a => vec (V a)) := by
  refine le_antisymm (span_build_le f s V) (Submodule.span_le.2 ?_)
  rintro _ ⟨a, rfl⟩
  obtain ⟨i, rfl⟩ := hf a
  have e : vec (V (f i)) = sg (s i) • vec (build f s V i) := by
    change _ = _ • vec (fun j => xor (s i) (V (f i) j))
    rw [sg_smul, smul_smul, sg_sq, one_smul]
  change vec (V (f i)) ∈ _
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem rank_build_le (f : I → P) (s : I → Bool) (V : P → J → Bool) :
    (mat (build f s V)).rank ≤ (mat V).rank := by
  rw [rank_rows, rank_rows]
  exact Submodule.finrank_mono (span_build_le f s V)

theorem rank_build {f : I → P} (hf : Function.Surjective f) (s : I → Bool) (V : P → J → Bool) :
    (mat (build f s V)).rank = (mat V).rank := by
  rw [rank_rows, rank_rows, span_build hf]

omit [Fintype I] [Fintype J] [Fintype P] in
theorem col_same {f : I → P} (hf : Function.Surjective f) (s : I → Bool) (V : P → J → Bool)
    (j j' : J) : Same (tr (build f s V) j) (tr (build f s V) j') ↔ Same (tr V j) (tr V j') := by
  rw [same_iff, same_iff]
  constructor
  · rintro ⟨e, h⟩
    refine ⟨e, fun a => ?_⟩
    obtain ⟨i, rfl⟩ := hf a
    have := h i
    change xor (s i) (V (f i) j) = xor e (xor (s i) (V (f i) j')) at this
    change V (f i) j = xor e (V (f i) j')
    revert this
    cases s i <;> cases e <;> cases V (f i) j <;> cases V (f i) j' <;> decide
  · rintro ⟨e, h⟩
    refine ⟨e, fun i => ?_⟩
    have := h (f i)
    change V (f i) j = xor e (V (f i) j') at this
    change xor (s i) (V (f i) j) = xor e (xor (s i) (V (f i) j'))
    rw [this]
    cases s i <;> cases e <;> cases V (f i) j' <;> decide

omit [Fintype J] in
/-- Equal patterns of agreement give equal numbers of types. -/
theorem types_congr [Finite J] {K L : Type} {x : J → K → Bool} {y : J → L → Bool}
    (h : ∀ j j', Same (x j) (x j') ↔ Same (y j) (y j')) : types x = types y := by
  have key {K L : Type} {x : J → K → Bool} {y : J → L → Bool}
      (h : ∀ j j', Same (y j) (y j') → Same (x j) (x j')) : types x ≤ types y := by
    have ex : ∀ z ∈ Set.range fun j => pair (vec (y j)), ∃ j, pair (vec (y j)) = z :=
      fun z ⟨j, hj⟩ => ⟨j, hj⟩
    let g : Set (L → ℝ) → Set (K → ℝ) := fun z =>
      if hz : z ∈ Set.range fun j => pair (vec (y j)) then pair (vec (x (ex z hz).choose)) else ∅
    refine (Set.ncard_le_ncard (t := g '' Set.range fun j => pair (vec (y j))) ?_
      ((Set.finite_range _).image _)).trans (Set.ncard_image_le (Set.finite_range _))
    rintro _ ⟨j, rfl⟩
    have hz : pair (vec (y j)) ∈ Set.range fun j => pair (vec (y j)) := ⟨j, rfl⟩
    refine ⟨_, hz, ?_⟩
    exact (dite_eq_left hz).trans (pair_eq.2 (h _ _ (pair_eq.1 (ex _ hz).choose_spec)))
  exact le_antisymm (key fun j j' => (h j j').2) (key fun j j' => (h j j').1)

omit [Fintype I] [Fintype P] in
theorem types_col_build {f : I → P} (hf : Function.Surjective f) (s : I → Bool)
    (V : P → J → Bool) : types (tr (build f s V)) = types (tr V) :=
  types_congr (col_same hf s V)

theorem spanOf_cols (C : Fin y → Col p) {W : Finset (Col p)} (h : ∀ j, C j ∈ W) :
    spanOf (W.filter fun v => ∃ j, C j = v) = Submodule.span ℝ (Set.range fun j => vec (C j)) := by
  unfold spanOf
  congr 1
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨j, rfl⟩ := (mem_filter.1 hv).2
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨C j, mem_filter.2 ⟨h j, j, rfl⟩, rfl⟩

/-- A space with few relations is large. -/
theorem big {Z : Submodule ℝ (Fin p → ℝ)} {ρ : Fin p → ℝ}
    (h : ∀ w : Fin p → ℝ, (∀ z ∈ Z, w ⬝ᵥ z = 0) → ∃ c : ℝ, w = c • ρ) :
    p ≤ Module.finrank ℝ Z + 1 := by
  let φ : (Fin p → ℝ) →ₗ[ℝ] Module.Dual ℝ Z :=
    { toFun := fun w =>
        { toFun := fun z => w ⬝ᵥ z.1
          map_add' := fun a b => dotProduct_add _ _ _
          map_smul' := fun c a => by simp [dotProduct_smul] }
      map_add' := fun a b => LinearMap.ext fun z => by simp [add_dotProduct]
      map_smul' := fun c a => LinearMap.ext fun z => by simp [smul_dotProduct] }
  have rn := φ.finrank_range_add_finrank_ker
  have r : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ Z := by
    rw [← Subspace.dual_finrank_eq]
    exact Submodule.finrank_le _
  have k : Module.finrank ℝ (LinearMap.ker φ) ≤ 1 := by
    have : LinearMap.ker φ ≤ Submodule.span ℝ {ρ} := fun w hw => by
      obtain ⟨c, rfl⟩ := h w fun z hz => LinearMap.congr_fun (LinearMap.mem_ker.1 hw) ⟨z, hz⟩
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ρ)
    refine (Submodule.finrank_mono this).trans ?_
    simpa using finrank_span_le_card (R := ℝ) ({ρ} : Set (Fin p → ℝ))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at rn
  omega

omit [Fintype J] in
/-- Relations need only be tested on the generating words. -/
theorem relation_span {W : Finset (Col p)} {w : Fin p → ℝ} (h : ∀ v ∈ W, w ⬝ᵥ vec v = 0) :
    ∀ z ∈ spanOf W, w ⬝ᵥ z = 0 := by
  intro z hz
  unfold spanOf at hz
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨v, hv, rfl⟩ := hz; exact h v hv
  | zero => exact dotProduct_zero _
  | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]

end CorankLow
