module

public import Review.SymmGridProof.Level
public import Review.SymmCatalogueProof.Naming
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-! # A catalogue for a finite pool from the catalogue for binary words

A word over the pool is coded by its indicator word, one bit for each position and symbol. The
word is a fixed linear image of the code, so names for sets of codes map to names for sets of
words, and the excess does not grow. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount
open scoped Classical Kronecker

variable {K : Type} [Field K] [Algebra ℚ K] {l : ℕ} {b : Module.Basis (Fin l) ℚ K} {Γ : Pool K} {n s d q n₀ c₀ : ℕ}

/-- Copies of a controlled rational matrix. -/
theorem kron_tame {X Y : Type} {B m : ℕ} (hB : 1 ≤ B) {F : Matrix X Y ℚ} (h : Tame B m F) (l : ℕ) :
    Tame B (m*l) (F ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℚ)) := by
  obtain ⟨Z, i, N, R, C, V, S, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
  have ik : ∀ {A D : Type} {G : Matrix A D ℚ}, IntB B G → IntB B (G ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℚ)) := by
    rintro A D G hG ⟨x, i⟩ ⟨y, j⟩
    obtain ⟨z, e1, e2⟩ := hG x y
    by_cases h : i = j
    · subst h; exact ⟨z, by simp [Matrix.kroneckerMap_apply, e1], e2⟩
    · exact ⟨0, by simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h], by simp⟩
  refine ⟨Z × Fin l, inferInstance, N ⊗ₖ 1, R ⊗ₖ 1, C ⊗ₖ 1, V ⊗ₖ 1, S ⊗ₖ 1, ?_, ik h2, ik h3, ik h4, ik h5, ?_, ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_le_mul_right l h1
  · intro _
    have : (N ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℚ)).det = N.det ^ Fintype.card (Fin l) * (1 : Matrix (Fin l) (Fin l) ℚ).det ^ Fintype.card Z := by
      rw [← Matrix.det_kronecker]; congr!
    rw [this, det_one, one_pow, mul_one]
    exact pow_ne_zero _ (h6 _)
  · rw [← Matrix.mul_kronecker_mul, h7, Matrix.one_mul]
  · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]

theorem big_rat {X Y : Type} (F : Matrix X Y ℚ) :
    big b (F.map (algebraMap ℚ K)) = F ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℚ) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [big, Matrix.of_apply, Matrix.map_apply, AlgHom.commutes, Matrix.kroneckerMap_apply,
    Matrix.algebraMap_matrix_apply, Matrix.one_apply]
  split <;> simp

theorem tameK_rat {X Y : Type} {B m : ℕ} (hB : 1 ≤ B) {F : Matrix X Y ℚ} (h : Tame B m F) :
    TameK b B (m*l) (F.map (algebraMap ℚ K)) := by
  refine ⟨?_, ?_⟩
  · rw [big_rat]; exact kron_tame hB h l
  · rw [← Matrix.transpose_map, big_rat]; exact kron_tame hB h.transpose l

/-- The span over `K` of the image of a rational space. -/
theorem span_image_le {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Module K W]
    [IsScalarTower ℚ K W] [FiniteDimensional ℚ V] (T : V →ₗ[ℚ] W) (C : Submodule ℚ V) :
    (Submodule.span K (T '' C)).FG ∧ Module.finrank K (Submodule.span K (T '' C)) ≤ Module.finrank ℚ C := by
  let cb := Module.finBasis ℚ C
  have h : Submodule.span K (T '' C) = Submodule.span K (Set.range fun i => T (cb i).1) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨v, hv, rfl⟩
      have e := cb.sum_repr ⟨v, hv⟩
      have e' : v = ∑ i, cb.repr ⟨v, hv⟩ i • (cb i).1 := by
        have := congrArg C.subtype e
        rw [map_sum] at this
        exact this.symm
      rw [e', map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, ← algebraMap_smul K (cb.repr ⟨v, hv⟩ i) (T (cb i).1)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩; exact ⟨_, (cb i).2, rfl⟩
  rw [h]
  refine ⟨Submodule.fg_span (Set.finite_range _), ?_⟩
  have := finrank_range_le_card (R := K) (fun i => T (cb i).1)
  rw [Fintype.card_fin] at this
  exact this

/-- Excess does not grow under a linear image. -/
theorem excess_image {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Module K W]
    [IsScalarTower ℚ K W] [FiniteDimensional ℚ V] [FiniteDimensional K W] (T : V →ₗ[ℚ] W) (D S : Submodule ℚ V)
    (h : D ≤ S) (e : ℕ) (he : Module.finrank ℚ S ≤ Module.finrank ℚ D + e) :
    Module.finrank K (Submodule.span K (T '' S)) ≤ Module.finrank K (Submodule.span K (T '' D)) + e := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl D
  have s1 : D ⊔ (Q ⊓ S) = S := by rw [← sup_inf_assoc_of_le Q h, hQ.sup_eq_top, top_inf_eq]
  have s2 : D ⊓ (Q ⊓ S) = ⊥ := by rw [← inf_assoc, hQ.inf_eq_bot, bot_inf_eq]
  have dims := Submodule.finrank_sup_add_finrank_inf_eq D (Q ⊓ S)
  rw [s1, s2, finrank_bot] at dims
  have le : Submodule.span K (T '' S) ≤ Submodule.span K (T '' D) ⊔ Submodule.span K (T '' (Q ⊓ S : Submodule ℚ V)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv' : v ∈ D ⊔ (Q ⊓ S) := by rw [s1]; exact hv
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv'
    rw [map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨x, hx, rfl⟩) (Submodule.subset_span ⟨y, hy, rfl⟩)
  have := (span_image_le (K := K) T (Q ⊓ S)).2
  have h3 := (Submodule.finrank_mono le).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  omega

/-- Independent columns of a matrix. -/
theorem independent_columns {d' : ℕ} (D : Matrix (Fin s) (Fin d') K) :
    ∃ (m : ℕ) (J : Fin m → Fin d'), (D.submatrix id J).rank = m ∧
      LinearMap.range (D.submatrix id J).mulVecLin = LinearMap.range D.mulVecLin := by
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' K D.col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  have hr : Set.range (D.submatrix id (a ∘ e.symm)).col = Set.range (D.col ∘ a) := by
    change Set.range ((D.col ∘ a) ∘ e.symm) = _
    exact e.symm.surjective.range_comp _
  have h2 : LinearMap.range (D.submatrix id (a ∘ e.symm)).mulVecLin = LinearMap.range D.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, hr, hs]
  refine ⟨Fintype.card κ, a ∘ e.symm, ?_, h2⟩
  rw [← Matrix.finrank_range_mulVecLin, Matrix.range_mulVecLin, hr, finrank_span_eq_card hl]

/-- The matrix that reads a word from its indicator word. -/
def decode (Γ : Pool K) {s' : ℕ} (φ : Fin s' ≃ Fin s × Γ.Sym) : Matrix (Fin s) (Fin s') K :=
  Matrix.of fun i j => if (φ j).1 = i then Γ.val (φ j).2 else 0

/-- The indicator word. -/
def code {s' : ℕ} (φ : Fin s' ≃ Fin s × Γ.Sym) (x : Word Γ s) : Cube s' := fun j => decide (x (φ j).1 = (φ j).2)

theorem code_inj {s' : ℕ} (φ : Fin s' ≃ Fin s × Γ.Sym) : Function.Injective (code φ) := by
  intro x y h
  funext i
  have := congrFun h (φ.symm (i, x i))
  simp only [code, Equiv.apply_symm_apply, decide_true] at this
  exact (of_decide_eq_true this.symm).symm

/-- Decoding as a rational linear map. -/
def dec {s' : ℕ} (φ : Fin s' ≃ Fin s × Γ.Sym) : (Fin s' → ℚ) →ₗ[ℚ] (Fin s → K) where
  toFun v := (decode Γ φ).mulVec fun j => algebraMap ℚ K (v j)
  map_add' v w := by rw [← Matrix.mulVec_add]; congr 1; ext j; exact map_add (algebraMap ℚ K) _ _
  map_smul' t v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
      mul_sum]
    exact sum_congr rfl fun j _ => by ring

theorem dec_code {s' : ℕ} (φ : Fin s' ≃ Fin s × Γ.Sym) (x : Word Γ s) :
    dec φ (SymmCount.value (code φ x)) = value Γ x := by
  ext i
  change ∑ j, decode Γ φ i j * algebraMap ℚ K (SymmCount.value (code φ x) j) = _
  rw [← φ.symm.sum_comp, Fintype.sum_prod_type]
  simp only [decode, Matrix.of_apply, Equiv.apply_symm_apply, SymmCount.value, code, decide_eq_true_eq]
  rw [sum_eq_single i (fun k _ hk => by simp [hk]) (by simp), sum_eq_single (x i) (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp [value]

set_option maxHeartbeats 800000 in
theorem catalogue_transfer (hs : 1 ≤ s) (hn : 3*Γ.size*l ≤ n₀) (c1 : 1 ≤ c₀) (hc : Γ.size ≤ c₀) (hΓ : Γ.Int b c₀) {M e : ℕ} {a : ℝ}
    (hC : CatalogueAt (s*Γ.size) M e a) : CatalogueK b Γ n₀ c₀ s M e a := by
  have z1 := Γ.size_pos
  set s' := s*Γ.size with hs'
  obtain ⟨φ⟩ : Nonempty (Fin s' ≃ Fin s × Γ.Sym) := ⟨Fintype.equivOfCardEq (by simp [hs', Pool.size])⟩
  obtain ⟨m, H, hH, cat⟩ := hC
  have sB : s'+2 ≤ c₀*(s+2) := by
    calc s'+2 ≤ s*c₀ + c₀*2 := Nat.add_le_add (Nat.mul_le_mul_left s hc) (by omega)
      _ = _ := by ring
  have base : ∀ k, ∃ (d' : ℕ) (Λ : Matrix (Fin s') (Fin d') ℚ), Tame (s'+2) (2*s') Λ ∧
      LinearMap.range Λ.mulVecLin = nameSpace (H k) := by
    intro k
    set h := (H k).map (Int.cast : ℤ → ℚ) with hh
    have hle : h.rank ≤ s' := by have := h.rank_le_width; exact this
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨Λ, a1, a2, a3⟩ := tame_basis (B := s'+2) (by omega) h
      (fun i j => ⟨H k i j, rfl, (hH k i j).trans (by push_cast; omega)⟩) hd'.symm
    refine ⟨d', Λ, a3, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
    · rintro _ ⟨x, rfl⟩
      change h.mulVecLin (Λ.mulVecLin x) = 0
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, a2, Matrix.zero_mulVec]
    · have h1 := LinearMap.finrank_range_add_finrank_ker h.mulVecLin
      rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin] at h1
      rw [Matrix.finrank_range_mulVecLin, a1]
      change d' = Module.finrank ℚ (LinearMap.ker h.mulVecLin)
      omega
  choose d' Λ tΛ rΛ using base
  let D : ∀ k, Matrix (Fin s) (Fin (d' k)) K := fun k => decode Γ φ * (Λ k).map (algebraMap ℚ K)
  have hD : ∀ k (w : Fin (d' k) → ℚ), (D k).mulVec (fun j => algebraMap ℚ K (w j)) = dec φ ((Λ k).mulVec w) := by
    intro k w
    change (decode Γ φ * (Λ k).map (algebraMap ℚ K)).mulVec _ = (decode Γ φ).mulVec _
    rw [← Matrix.mulVec_mulVec]
    congr 1
    ext i
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
  have rD : ∀ k, LinearMap.range (D k).mulVecLin = Submodule.span K (dec φ '' (nameSpace (H k))) := by
    intro k
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rw [Matrix.range_mulVecLin, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Submodule.subset_span ⟨(Λ k).mulVec (Pi.single j 1), ?_, ?_⟩
      · rw [SetLike.mem_coe, ← rΛ]; exact ⟨_, rfl⟩
      · rw [← hD]
        have : (fun i => algebraMap ℚ K ((Pi.single j (1:ℚ) : Fin (d' k) → ℚ) i)) = Pi.single j 1 := by
          ext i; by_cases h : i = j
          · subst h; simp
          · simp [h]
        rw [this, Matrix.mulVec_single_one]
    · rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, ← rΛ] at hv
      obtain ⟨w, rfl⟩ := hv
      exact ⟨_, hD k w⟩
  choose μ J rk ran using fun k => independent_columns (D k)
  have tD : ∀ k, TameK b (c₀*(s+2)) (n₀*s) (D k) := by
    intro k
    have i1 : IntK b (c₀*(s+2)) (decode Γ φ) := by
      intro i j
      by_cases h : (φ j).1 = i
      · rw [show decode Γ φ i j = Γ.val (φ j).2 from if_pos h]
        exact (hΓ.1 _).mono (Nat.le_mul_of_pos_right _ (by omega))
      · rw [show decode Γ φ i j = 0 from if_neg h]; exact intB_reg_zero _
    have t := i1.tame.mul (Nat.mul_pos c1 (by omega)) (tameK_rat (b := b) (Nat.mul_pos c1 (by omega)) ((tΛ k).mono sB le_rfl))
    refine t.mono le_rfl ?_
    rw [Fintype.card_fin]
    calc 0 + 2*s'*l + s'*l = (3*Γ.size*l)*s := by rw [hs']; ring
      _ ≤ _ := Nat.mul_le_mul_right s hn
  refine ⟨μ, fun k => (D k).submatrix id (J k), fun k => ⟨rk k, (tD k).submatrix _ _⟩, fun P hP => ?_⟩
  obtain ⟨k, Y', hY', nY', cY', dY', eY'⟩ := cat (P.image (code φ)) (hP.image _)
  rw [card_image_of_injective _ (code_inj φ)] at cY'
  let Y := P.filter fun x => code φ x ∈ Y'
  have hY : Y.image (code φ) = Y' := by
    ext y
    constructor
    · intro h; obtain ⟨x, hx, rfl⟩ := mem_image.1 h; exact (mem_filter.1 hx).2
    · intro h
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (hY' h)
      exact mem_image.2 ⟨x, mem_filter.2 ⟨hx, h⟩, rfl⟩
  have cY : Y.card = Y'.card := by rw [← hY, card_image_of_injective _ (code_inj φ)]
  have dY : diffs Γ Y = Submodule.span K (dec φ '' (SymmCount.diffs Y')) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      refine Submodule.subset_span ⟨SymmCount.value (code φ x) - SymmCount.value (code φ y),
        Submodule.subset_span ⟨_, (mem_filter.1 hx).2, _, (mem_filter.1 hy).2, rfl⟩, ?_⟩
      rw [map_sub, dec_code, dec_code]
    · rintro _ ⟨v, hv, rfl⟩
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨x', hx, y', hy, rfl⟩ := hv
        rw [← hY] at hx hy
        obtain ⟨x, hx1, rfl⟩ := mem_image.1 hx
        obtain ⟨y, hy1, rfl⟩ := mem_image.1 hy
        rw [map_sub, dec_code, dec_code]
        exact Submodule.subset_span ⟨x, hx1, y, hy1, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add v w _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
      | smul t v _ h =>
        rw [map_smul, ← algebraMap_smul K t]
        exact Submodule.smul_mem _ _ h
  refine ⟨k, Y, filter_subset _ _, ?_, by rw [cY]; exact cY', ?_, ?_⟩
  · rw [← hY] at nY'; exact image_nonempty.1 nY'
  · rw [ran, rD, dY]; exact Submodule.span_mono (Set.image_mono dY')
  · rw [← rk k, ← Matrix.finrank_range_mulVecLin, ran, rD, dY]
    exact excess_image (dec φ) _ _ dY' e eY'

end FiniteMath.SymmGrid
