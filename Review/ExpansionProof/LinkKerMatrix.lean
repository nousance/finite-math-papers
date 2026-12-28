module

public import Review.LazyWalk.Solution
public import Review.ExpansionProof.ExpansionDefs

@[expose] public section

/-!
# Matrix and subspace presentations of a lazy return

The quotient map supplies a full row rank matrix for every real
subspace. A zero column is exactly an inactive coordinate of its
kernel. Reindexing the sign words and the three possible jumps
preserves both the event and each assignment's weight.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Module Finset Function Expansion
open scoped Classical Matrix

variable {m k : ℕ} {N : Type*}

/-- Rank plus the dimension of the allowed space is the number of labels. -/
theorem rank_kernel (A : Matrix N (Fin m) ℝ) :
    finrank ℝ (LinearMap.ker A.mulVecLin) + A.rank = m := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.range_mulVecLin,Matrix.finrank_span_range_col,finrank_pi,Fintype.card_fin] at h
  exact (add_comm ..).trans h

/-- The active labels are precisely the indices with nonzero columns. -/
theorem active_kernel (A : Matrix N (Fin m) ℝ) :
    active (LinearMap.ker A.mulVecLin) = univ.filter (fun j => A.col j ≠ 0) := by
  ext j
  simp only [mem_active,LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVec_single_one,
    mem_filter,mem_univ,true_and]

/-- Coordinates in the quotient by V give a defining matrix, with
one independent equation for each unit of codimension. -/
theorem matrix_of_space (V : Core.Space m) (hd : finrank ℝ V + k = m) :
    ∃ A : Matrix (Fin k) (Fin m) ℝ, LinearMap.ker A.mulVecLin = V ∧ A.rank = k := by
  have hq := V.finrank_quotient_add_finrank
  rw [finrank_pi,Fintype.card_fin] at hq
  let e : ((Fin m → ℝ) ⧸ V) ≃ₗ[ℝ] (Fin k → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi,Fintype.card_fin]; omega)
  let A := LinearMap.toMatrix' (e.toLinearMap.comp V.mkQ)
  have hker : LinearMap.ker A.mulVecLin = V := by
    ext x
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,LinearMap.toMatrix'_mulVec,
      LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,map_eq_zero_iff _ e.injective,
      Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  have h := rank_kernel A
  rw [hker] at h
  exact ⟨A,hker,by omega⟩

private def bitEquiv : Bool ≃ Review.LazyWalk.Bit where
  toFun b := if b then 1 else 0
  invFun a := decide (a = 1)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def stepEquiv : Fin 3 ≃ Review.LazyWalk.Step where
  toFun := ![none,some 1,some 0]
  invFun
    | none => 0
    | some a => if a = 1 then 1 else 2
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem bit_value (b : Bool) :
    (Review.LazyWalk.sign (bitEquiv b) : ℝ) = Core.sign b := by
  have h : Review.LazyWalk.sign (bitEquiv b) = if b then 1 else -1 := by
    cases b <;> decide +kernel
  rw [h]
  cases b <;> norm_num [Core.sign,Review.ExpansionGeometry.sign]

private theorem jump_value : ∀ a : Fin 3, Review.LazyWalk.jump (stepEquiv a) = letter a := by
  decide +kernel

private theorem step_weight (p : ℝ) (a : Fin 3) :
    Review.LazyWalk.weight p (stepEquiv a) = ![1-2*p,p,p] a := by
  fin_cases a <;> rfl

/-- The Boolean signs in the allowed-space count and the two residues
in the sign walk index precisely the same assignments. -/
theorem sign_mass_kernel (A : Matrix N (Fin m) ℝ) :
    Review.LazyWalk.realSignMass A 0 = fair (LinearMap.ker A.mulVecLin) := by
  let e : (Fin m → Bool) ≃ (Fin m → Review.LazyWalk.Bit) :=
    Equiv.piCongrRight fun _ => bitEquiv
  rw [Review.LazyWalk.realSignMass,fair,Fintype.card_fin,Core.accepted,← sum_boole]
  congr 1
  symm
  apply Finset.sum_equiv e (by intro x; simp)
  intro x _
  have he : (fun i => (Review.LazyWalk.sign (e x i) : ℝ)) = Core.signs x :=
    funext fun i => bit_value (x i)
  rw [he,LinearMap.mem_ker,Matrix.mulVecLin_apply]

/-- Identify a stay and the two possible jumps with the three word
letters. The equality holds even at a degenerate law. -/
theorem lazy_mass_kernel (p : ℝ) (A : Matrix N (Fin m) ℝ) :
    Review.LazyWalk.realLazyMass p A = actual (1-2*p) p p (LinearMap.ker A.mulVecLin) := by
  let e : Word m ≃ (Fin m → Review.LazyWalk.Step) := Equiv.piCongrRight fun _ => stepEquiv
  rw [Review.LazyWalk.realLazyMass,actual]
  symm
  apply Finset.sum_equiv e (by intro y; simp)
  intro y _
  have he : (fun i => (Review.LazyWalk.jump (e y i) : ℝ)) = wordVec y :=
    funext fun i => congrArg (Int.cast : ℤ → ℝ) (jump_value (y i))
  have hw : (∏ i, Review.LazyWalk.weight p (e y i)) = colMass (1-2*p) p p y :=
    prod_congr rfl fun i _ => step_weight p (y i)
  rw [he,hw,LinearMap.mem_ker,Matrix.mulVecLin_apply,mul_ite,mul_one,mul_zero]

/-- The matrix comparison expressed directly for allowed subspaces. -/
theorem intrinsic_comparison {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/32) (V : Core.Space m)
    (hd : finrank ℝ V + k = m) :
    (2 * (1-4*p+6*p^2))^k * fair V ≤ actual (1-2*p) p p V := by
  obtain ⟨A,hA,hr⟩ := matrix_of_space V hd
  have h := Review.LazyWalk.real_comparison hp hp' A 0
  rwa [hr,sign_mass_kernel,lazy_mass_kernel,hA] at h

end FiniteMath.Boundary.Links
end
