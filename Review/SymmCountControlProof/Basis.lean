module

public import Review.SymmCountControlProof.Tame

@[expose] public section

/-! # A tame basis of the kernel of a small integer matrix -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix
open scoped Classical

/-- The kernel of a bounded integer matrix has a tame basis. -/
theorem tame_basis {m s d B : ℕ} (hB : 1 ≤ B) (H : Matrix (Fin m) (Fin s) ℚ) (hH : IntB B H)
    (hr : H.rank + d = s) :
    ∃ Λ : Matrix (Fin s) (Fin d) ℚ, Λ.rank = d ∧ H * Λ = 0 ∧ Tame B (2*s) Λ := by
  let v : Fin m ⊕ Fin s → (Fin s → ℚ) := Sum.elim (fun i => H i) (fun i => Pi.single i 1)
  have hv : ∀ i j, ∃ z : ℤ, v i j = z ∧ |z| ≤ B := by
    rintro (i | i) j
    · exact hH i j
    · obtain ⟨z, h1, h2⟩ := IntB.one hB (X := Fin s) i j
      refine ⟨z, ?_, h2⟩
      rw [← h1]; simp only [v, Sum.elim_inr, Pi.single_apply, Matrix.one_apply, eq_comm]
  obtain ⟨b₀, hb₀, -, sp₀, li₀⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ v) (Set.empty_subset (Set.range Sum.inl))
  obtain ⟨b, -, hbb, sp, li⟩ := exists_linearIndepOn_extension li₀ (Set.subset_univ b₀)
  have top : Submodule.span ℚ (v '' b) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have : x = ∑ i, x i • v (Sum.inr i) := by
      ext j; simp [v, Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (sp ⟨_, Set.mem_univ _, rfl⟩)
  have cb : b.toFinset.card = s := by
    have h1 := finrank_span_eq_card li.linearIndependent
    have : Set.range (fun x : b => v x) = v '' b := by ext; simp
    rw [this, top, finrank_top, Module.finrank_fin_fun] at h1
    rw [Set.toFinset_card]; exact h1.symm
  have cb₀ : b₀.toFinset.card = H.rank := by
    have h1 := finrank_span_eq_card li₀.linearIndependent
    have e1 : Set.range (fun x : b₀ => v x) = v '' b₀ := by ext; simp
    rw [e1] at h1
    rw [Set.toFinset_card, ← h1, Matrix.rank_eq_finrank_span_row]
    have e2 : Submodule.span ℚ (v '' b₀) = Submodule.span ℚ (Set.range H.row) := by
      refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨i, hi, rfl⟩
        obtain ⟨j, rfl⟩ := hb₀ hi
        exact ⟨j, rfl⟩
      · rintro _ ⟨j, rfl⟩
        exact sp₀ ⟨Sum.inl j, ⟨j, rfl⟩, rfl⟩
    rw [e2]
  -- the square matrix and the free columns
  obtain ⟨e⟩ : Nonempty (Fin s ≃ b) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_fin, ← Set.toFinset_card, cb]
  obtain ⟨f⟩ : Nonempty (Fin d ≃ ↥(b.toFinset \ b₀.toFinset)) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_fin, Fintype.card_coe, card_sdiff_of_subset (Set.toFinset_subset_toFinset.2 hbb),
      cb, cb₀]; omega
  have hf : ∀ j, (f j).1 ∈ b ∧ (f j).1 ∉ b₀ := fun j => by
    have := (f j).2
    rw [Finset.mem_sdiff, Set.mem_toFinset, Set.mem_toFinset] at this
    exact this
  let g : Fin d → Fin s := fun j => e.symm ⟨(f j).1, (hf j).1⟩
  have hg : Function.Injective g := by
    intro i j h
    have := e.symm.injective h
    exact f.injective (Subtype.ext (Subtype.mk.inj this))
  let N : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun i => v (e i)
  have hN : IsUnit N := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact li.linearIndependent.comp e e.injective
  have hN1 : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hN)
  let J : Matrix (Fin s) (Fin d) ℚ := Matrix.of fun i j => if i = g j then 1 else 0
  have tN : Tame B 0 N := IntB.tame fun i j => hv (e i) j
  have tJ : Tame B 0 J := IntB.tame (IntB.bool hB fun i j => i = g j)
  have hNL : N * (N⁻¹ * J) = J := by rw [← Matrix.mul_assoc, hN1, Matrix.one_mul]
  refine ⟨N⁻¹ * J, ?_, ?_, ?_⟩
  · refine le_antisymm ((Matrix.rank_le_width _)) ?_
    have h1 : Jᵀ * (N * (N⁻¹ * J)) = 1 := by
      rw [hNL]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply, ite_mul, one_mul,
        zero_mul, sum_ite_eq', mem_univ, ite_true, Matrix.one_apply]
      simp [hg.eq_iff]
    have h2 := (Matrix.rank_mul_le_right Jᵀ (N * (N⁻¹ * J))).trans (Matrix.rank_mul_le_right N (N⁻¹ * J))
    rwa [h1, Matrix.rank_one, Fintype.card_fin] at h2
  · ext i j
    -- the row lies in the span of the chosen independent rows
    let φ : (Fin s → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun x => x ⬝ᵥ (fun k => (N⁻¹ * J) k j)
        map_add' := fun x y => add_dotProduct _ _ _
        map_smul' := fun t x => smul_dotProduct _ _ _ }
    have key : Submodule.span ℚ (v '' b₀) ≤ LinearMap.ker φ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      change v i ⬝ᵥ (fun k => (N⁻¹ * J) k j) = 0
      have h1 : v i ⬝ᵥ (fun k => (N⁻¹ * J) k j) = (N * (N⁻¹ * J)) (e.symm ⟨i, hbb hi⟩) j := by
        rw [Matrix.mul_apply]
        simp only [N, Matrix.of_apply, Equiv.apply_symm_apply]; rfl
      rw [h1, hNL]
      simp only [J, Matrix.of_apply, ite_eq_right_iff]
      intro h
      have := congrArg Subtype.val (e.symm.injective h)
      exact absurd (this ▸ hi) (hf j).2
    exact key (sp₀ ⟨Sum.inl i, ⟨i, rfl⟩, rfl⟩)
  · have h1 := (tN.inv hB hN1).mul hB tJ
    rw [Fintype.card_fin] at h1
    exact h1.mono le_rfl (by omega)

/-- Two bases of the same kernel: the first is expressed in the second. -/
theorem basis_change {m s d : ℕ} (H : Matrix (Fin m) (Fin s) ℚ) (hr : H.rank + d = s)
    (Λ Λ' : Matrix (Fin s) (Fin d) ℚ) (h : H * Λ = 0) (h' : H * Λ' = 0) (hΛ' : Λ'.rank = d) :
    ∃ G : Matrix (Fin d) (Fin d) ℚ, Λ = Λ' * G := by
  have le : ∀ Λ : Matrix (Fin s) (Fin d) ℚ, H * Λ = 0 →
      LinearMap.range Λ.mulVecLin ≤ LinearMap.ker H.mulVecLin := by
    rintro Λ h _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h,
      Matrix.zero_mulVec]
  have e : LinearMap.range Λ'.mulVecLin = LinearMap.ker H.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq (le Λ' h') ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    rw [Module.finrank_fin_fun] at h1
    rw [Matrix.finrank_range_mulVecLin] at h1 ⊢
    omega
  have : ∀ j, ∃ x, Λ'.mulVec x = fun i => Λ i j := by
    intro j
    have h1 : (fun i => Λ i j) ∈ LinearMap.range Λ.mulVecLin :=
      ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
    have h2 := le Λ h h1
    rw [← e] at h2
    exact h2
  choose x hx using this
  refine ⟨Matrix.of fun i j => x j i, ?_⟩
  ext i j
  exact (congrFun (hx j) i).symm

end FiniteMath.SymmCount
