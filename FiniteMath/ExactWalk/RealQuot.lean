module

public import FiniteMath.ExactWalk.RealQuotRank
public import FiniteMath.ExactWalk.RealQuotBases
public import FiniteMath.ExactWalk.Cond

@[expose] public section

/-!
# The real affine system on the visible signs

Eliminate the residual coordinates over the rationals. A nonzero
determinant remains nonzero on extending scalars to the reals.
All positive-mass patterns satisfy the same projected equations.
-/

noncomputable section
namespace LazyWalk.Exact
open Finset Matrix
open scoped Classical

variable {I J N : Type} {k r n t : ℕ}

private lemma basis_real (D : Matrix (Fin t) J ℚ) (u : Fin t ↪ J)
    (h : LinearIndependent ℚ (D.col ∘ u)) :
    goodBasis (D.map (Rat.castHom ℝ)) u := by
  have hi : IsUnit (D.submatrix id u) :=
    Matrix.linearIndependent_col_iff_isUnit.mp h
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hi
  have hr := (hdet.map (Rat.castHom ℝ)).ne_zero
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hr
  exact hr

private lemma full_real_rank [Fintype J] (C : Matrix (Fin t) J ℝ)
    (u : Fin t ↪ J) (hu : goodBasis C u) : C.rank = t := by
  have hs := Matrix.rank_submatrix_le C id u
  rw [Matrix.rank_of_det_ne_zero hu,Fintype.card_fin] at hs
  exact le_antisymm (by simpa using C.rank_le_card_height) hs

private lemma project_mulVec [Fintype J] (A : Matrix N J ℚ)
    (L : (N → ℚ) →ₗ[ℚ] (Fin t → ℚ)) (x : J → ℚ) :
    (Matrix.of fun i j => L (A.col j) i) *ᵥ x = L (A *ᵥ x) := by
  rw [Matrix.mulVec_eq_sum, Matrix.mulVec_eq_sum, map_sum]
  simp only [op_smul_eq_smul, map_smul]
  rfl

private lemma project_hits [Fintype I] (A : Matrix N I ℚ) (b : N → ℚ)
    (e : Split I k r n) (L : (N → ℚ) →ₗ[ℚ] (Fin t → ℚ))
    (hker : Submodule.span ℚ (Set.range (residual A e).col) ≤ LinearMap.ker L)
    (x : I → Bit) (hx : hits A b x) :
    (Matrix.of fun i j => L (A.col (index e j)) i) *ᵥ
      (fun j => (sign (x (index e j)) : ℚ)) = L b := by
  have hR : remainingTarget A b e (x ∘ index e) ∈
      Submodule.span ℚ (Set.range (residual A e).col) := by
    rw [← Matrix.range_mulVecLin]
    exact ⟨_,(hits_residual_iff A b e x).mp hx⟩
  have h := hker hR
  rw [LinearMap.mem_ker, remainingTarget, map_sub, sub_eq_zero] at h
  exact (project_mulVec (A.submatrix id (index e)) L _).trans h.symm

private lemma sign_cast [Fintype J] (D : Matrix (Fin t) J ℚ) (w : J → Bit)
    (z : Fin t → ℚ) (h : D *ᵥ (fun i => (sign (w i) : ℚ)) = z) :
    D.map (Rat.castHom ℝ) *ᵥ vec w = fun i => (z i : ℝ) := by
  have he : vec w = Rat.castHom ℝ ∘ (fun i => (sign (w i) : ℚ)) := by
    funext i
    simp [vec]
  funext i
  rw [he, ← RingHom.map_mulVec, h]
  rfl

/-- Project away the residual block. The visible signs lie in a common
affine system with t independent real equations. Its two column bases
differ on at least twice the number of middle dimensions retained. -/
theorem real_quotient [Fintype I] [Fintype N] (A : Matrix N I ℚ) (b : N → ℚ)
    (e : Split I k r n) (μ : (Visible k r → Bit) → ℝ) (hk : A.rank = k)
    (hE : LinearIndependent ℚ (fun i : Fin k => A.col (index e (.inl i))))
    (hF : LinearIndependent ℚ (fun i : Fin r => A.col (index e (.inr i))))
    (hs : supported A b e μ) :
    ∃ (t : ℕ) (C : Matrix (Fin t) (Visible k r) ℝ) (u v : Fin t ↪ Visible k r),
      t + (residual A e).rank = k ∧ C.rank = t ∧ goodBasis C u ∧ goodBasis C v ∧
      2*r ≤ (exposed u v).card + 2*(residual A e).rank ∧
      ∃ z, ∀ w, 0 < μ w → C *ᵥ vec w = z := by
  obtain ⟨t,L,ht,hker,h₁,h₂⟩ := projected_dimensions A e hk hE hF
  let E := Set.range (Sum.inl : Fin k → Visible k r)
  let F := Set.range (Sum.inr : Fin r → Visible k r)
  let D : Matrix (Fin t) (Visible k r) ℚ :=
    Matrix.of fun i j => L (A.col (index e j)) i
  have hdis : Disjoint E F := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
    cases hj
  have hleft : Submodule.span ℚ (D.col '' E) = ⊤ := by
    rw [show E = Set.range (Sum.inl : Fin k → Visible k r) from rfl, ← Set.range_comp]
    exact h₁
  have hright : r ≤ Module.finrank ℚ (Submodule.span ℚ (D.col '' F)) + (residual A e).rank := by
    rw [show F = Set.range (Sum.inr : Fin r → Visible k r) from rfl, ← Set.range_comp]
    exact h₂
  obtain ⟨u,v,hu,hv,hex⟩ := separated_rational_bases D.col E F hdis hleft hright
  have hu' := basis_real D u hu
  refine ⟨t,D.map (Rat.castHom ℝ),u,v,ht,full_real_rank _ u hu',hu',basis_real D v hv,
    hex,fun i => (L b i : ℝ),?_⟩
  intro w hw
  obtain ⟨x,hx,rfl⟩ := hs w hw
  exact sign_cast D (x ∘ index e) (L b) (project_hits A b e L hker x hx)

end LazyWalk.Exact
