module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # Flats, deficiency and cost: common definitions and first facts -/

noncomputable section
namespace FiniteMath.SymmName
open Module

variable {K : Type} [Field K] {t : ℕ}

/-- The cube points `W ∩ {0,1}^t` of an affine subspace `W` of `K^t`. -/
def cubeSet (W : AffineSubspace K (Fin t → K)) : Set (Fin t → K) :=
  {x | x ∈ W ∧ ∀ i, x i = 0 ∨ x i = 1}

/-- A closed flat is a nonempty affine subspace spanned by its cube points. -/
def Closed (W : AffineSubspace K (Fin t → K)) : Prop :=
  (cubeSet W).Nonempty ∧ affineSpan K (cubeSet W) = W

/-- The dimension `d` of the direction `D` of `W`. -/
def dim (W : AffineSubspace K (Fin t → K)) : ℕ := finrank K W.direction

/-- The rate `σ = log₂ |W ∩ {0,1}^t|`. -/
def rate (W : AffineSubspace K (Fin t → K)) : ℝ := Real.logb 2 (cubeSet W).ncard

/-- The deficiency `r = d - σ`. -/
def deficiency (W : AffineSubspace K (Fin t → K)) : ℝ := dim W - rate W

/-- The excess `u = dim S - dim (S ∩ D)` of a name `S`. -/
def excess (S : Submodule K (Fin t → K)) (W : AffineSubspace K (Fin t → K)) : ℝ :=
  (finrank K S : ℝ) - finrank K (S ⊓ W.direction : Submodule K (Fin t → K))

/-- The loss `w = d - dim (S ∩ D)` of a name `S`. -/
def loss (S : Submodule K (Fin t → K)) (W : AffineSubspace K (Fin t → K)) : ℝ :=
  (dim W : ℝ) - finrank K (S ⊓ W.direction : Submodule K (Fin t → K))

/-- The cost `w + 3u`. -/
def cost (S : Submodule K (Fin t → K)) (W : AffineSubspace K (Fin t → K)) : ℝ :=
  loss S W + 3 * excess S W

/-- The uniform law of the finite set `Z` is `κ`-spread: an affine subspace that meets `aff Z`
in codimension `c ≥ 1` contains at most a fraction `2^(-c/κ)` of `Z`. -/
def Spread (κ : ℝ) (Z : Set (Fin t → K)) : Prop :=
  ∀ (F : AffineSubspace K (Fin t → K)) (c : ℕ), F ⊓ affineSpan K Z ≠ ⊥ → 1 ≤ c →
    dim (F ⊓ affineSpan K Z) + c = dim (affineSpan K Z) →
      ((Z ∩ F).ncard : ℝ) ≤ 2 ^ (-(c:ℝ) / κ) * Z.ncard

theorem isCube_finite : {x : Fin t → K | ∀ i, x i = 0 ∨ x i = 1}.Finite := by
  have : {x : Fin t → K | ∀ i, x i = 0 ∨ x i = 1} = Set.pi Set.univ (fun _ => {0, 1}) := by
    ext x; simp [Set.mem_pi]
  rw [this]
  exact Set.Finite.pi fun _ => Set.toFinite _

theorem cubeSet_finite (W : AffineSubspace K (Fin t → K)) : (cubeSet W).Finite :=
  isCube_finite.subset fun _ h => h.2

/-- Some `dim C` coordinates are injective on `C`. -/
theorem coord_select (C : Submodule K (Fin t → K)) :
    ∃ J : Finset (Fin t), J.card ≤ finrank K C ∧
      ∀ v ∈ C, (∀ i ∈ J, v i = 0) → v = 0 := by
  classical
  let f : Fin t → Module.Dual K C := fun i => (LinearMap.proj i).comp C.subtype
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent'.{0} K f
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  refine ⟨Finset.univ.image a, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ]
    have := hli.fintype_card_le_finrank
    rwa [Subspace.dual_finrank_eq] at this
  · intro v hv h0
    have key : ∀ g ∈ Submodule.span K (Set.range (f ∘ a)), g ⟨v, hv⟩ = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact h0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | smul c x _ hx => simp [hx]
    funext i
    have := key (f i) (hsp ▸ Submodule.subset_span ⟨i, rfl⟩)
    simpa [f] using this

/-- Odlyzko's bound: a set of cube points with differences in `C` has at most `2^(dim C)` elements. -/
theorem card_le_pow (C : Submodule K (Fin t → K)) (Z : Set (Fin t → K))
    (hZ : ∀ x ∈ Z, ∀ i, x i = 0 ∨ x i = 1) (hd : ∀ x ∈ Z, ∀ y ∈ Z, x - y ∈ C) :
    Z.ncard ≤ 2 ^ finrank K C := by
  classical
  obtain ⟨J, hJ, hinj⟩ := coord_select C
  let g : (Fin t → K) → (J → Bool) := fun x i => decide (x i = 1)
  have h1 : Set.InjOn g Z := by
    intro x hx y hy hxy
    refine sub_eq_zero.1 (hinj _ (hd x hx y hy) fun i hi => ?_)
    have h := congrFun hxy ⟨i, hi⟩
    simp only [g, decide_eq_decide] at h
    rcases hZ x hx i with h1 | h1 <;> rcases hZ y hy i with h2 | h2 <;> simp_all
  calc Z.ncard = (g '' Z).ncard := h1.ncard_image.symm
    _ ≤ (Set.univ : Set (J → Bool)).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = 2 ^ J.card := by simp [Set.ncard_univ]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hJ

theorem cubeSet_card_le (W : AffineSubspace K (Fin t → K)) :
    (cubeSet W).ncard ≤ 2 ^ dim W :=
  card_le_pow _ _ (fun _ h => h.2) fun _ hx _ hy => W.vsub_mem_direction hx.1 hy.1

theorem ncard_pos {W : AffineSubspace K (Fin t → K)} (h : Closed W) : 0 < (cubeSet W).ncard :=
  (Set.ncard_pos (cubeSet_finite W)).2 h.1

theorem rate_nonneg (W : AffineSubspace K (Fin t → K)) : 0 ≤ rate W := by
  unfold rate
  rcases Nat.eq_zero_or_pos (cubeSet W).ncard with h | h
  · simp [h]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

theorem rate_le (W : AffineSubspace K (Fin t → K)) : rate W ≤ dim W := by
  unfold rate
  rcases Nat.eq_zero_or_pos (cubeSet W).ncard with h | h
  · simp [h]
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast h), Real.rpow_natCast]
    exact_mod_cast cubeSet_card_le W

theorem deficiency_nonneg (W : AffineSubspace K (Fin t → K)) : 0 ≤ deficiency W := by
  have := rate_le W
  unfold deficiency; linarith

theorem dim_le (W : AffineSubspace K (Fin t → K)) : dim W ≤ t := by
  simpa [dim] using Submodule.finrank_le W.direction

theorem deficiency_le (W : AffineSubspace K (Fin t → K)) : deficiency W ≤ t := by
  have := rate_nonneg W
  have h : (dim W : ℝ) ≤ t := by exact_mod_cast dim_le W
  unfold deficiency; linarith

theorem dim_mono {W' W : AffineSubspace K (Fin t → K)} (h : W' ≤ W) : dim W' ≤ dim W :=
  Submodule.finrank_mono (AffineSubspace.direction_le h)

/-- The affine span of a nonempty set of cube points is closed. -/
theorem closed_span (Y : Set (Fin t → K)) (hY : Y.Nonempty) (h : ∀ x ∈ Y, ∀ i, x i = 0 ∨ x i = 1) :
    Closed (affineSpan K Y) ∧ Y ⊆ cubeSet (affineSpan K Y) := by
  have h2 : Y ⊆ cubeSet (affineSpan K Y) := fun x hx => ⟨subset_affineSpan K Y hx, h x hx⟩
  exact ⟨⟨hY.mono h2, le_antisymm (affineSpan_le_of_subset_coe fun x hx => hx.1)
    (affineSpan_mono K h2)⟩, h2⟩

theorem inf_mono (S : Submodule K (Fin t → K)) {A B : Submodule K (Fin t → K)} (h : A ≤ B) :
    finrank K (S ⊓ A : Submodule K (Fin t → K)) ≤ finrank K (S ⊓ B : Submodule K (Fin t → K)) :=
  Submodule.finrank_mono (inf_le_inf_left S h)

theorem inf_step (S : Submodule K (Fin t → K)) {A B : Submodule K (Fin t → K)} (h : A ≤ B) :
    finrank K (S ⊓ B : Submodule K (Fin t → K)) + finrank K A ≤
      finrank K (S ⊓ A : Submodule K (Fin t → K)) + finrank K B := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (S ⊓ B) A
  have h2 : finrank K ((S ⊓ B) ⊔ A : Submodule K (Fin t → K)) ≤ finrank K B :=
    Submodule.finrank_mono (sup_le inf_le_right h)
  have h3 : S ⊓ B ⊓ A = S ⊓ A := by rw [inf_assoc, inf_eq_right.2 h]
  rw [h3] at h1
  omega

/-- A subspace of any given dimension between two others. -/
theorem exists_between (A : Submodule K (Fin t → K)) (n : ℕ) (hA : finrank K A ≤ n) :
    ∀ B : Submodule K (Fin t → K), A ≤ B → n ≤ finrank K B →
      ∃ S, A ≤ S ∧ S ≤ B ∧ finrank K S = n := by
  induction n, hA using Nat.le_induction with
  | base => exact fun B hB _ => ⟨A, le_rfl, hB, rfl⟩
  | succ n hn ih =>
    intro B hB hnB
    obtain ⟨S, h1, h2, h3⟩ := ih B hB (by omega)
    have hne : ¬ B ≤ S := fun h => by
      have := Submodule.finrank_mono h; omega
    obtain ⟨v, hv, hvS⟩ := Set.not_subset.1 hne
    refine ⟨S ⊔ K ∙ v, h1.trans le_sup_left, sup_le h2 ((Submodule.span_singleton_le_iff_mem v B).2 hv), ?_⟩
    have hlt : S < S ⊔ K ∙ v := lt_of_le_of_ne le_sup_left fun h =>
      hvS (h ▸ (le_sup_right : K ∙ v ≤ S ⊔ K ∙ v) (Submodule.mem_span_singleton_self v))
    have h4 := Submodule.finrank_lt_finrank_of_lt hlt
    have h5 := Submodule.finrank_add_le_finrank_add_finrank S (K ∙ v)
    have h6 : finrank K (K ∙ v) ≤ 1 := by
      simpa using finrank_span_le_card (R := K) ({v} : Set (Fin t → K))
    omega

end FiniteMath.SymmName
