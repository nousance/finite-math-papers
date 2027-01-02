module

public import Review.NearFair.CopyPartitionOverlap

@[expose] public section

/-!
# Intersections of arbitrary fixed-rank relation families

Distinct k-dimensional spaces cost k+1 constraints per column. Row and
column spaces together determine 2kn-k² entries. The index types may
depend on the canonical label; the dimension is the only shared input.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

def relationSpace {ι κ : Type*} (u : κ → ι → ℝ) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ (Set.range u)

def joinHigherRelations {ι κ τ : Type*} (u : κ → ι → ℝ) (v : τ → ι → ℝ) :
    Matrix (κ ⊕ τ) ι ℝ := Sum.elim u v

theorem rank_joinHigherRelations_ge {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    {k : ℕ} (u : κ → ι → ℝ) (v : τ → ι → ℝ)
    (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v)
    (hκ : Fintype.card κ = k) (hτ : Fintype.card τ = k)
    (hne : relationSpace u ≠ relationSpace v) :
    k + 1 ≤ (joinHigherRelations u v).rank := by
  have hrange : Set.range (joinHigherRelations u v).row = Set.range u ∪ Set.range v := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr i => exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  have hdim : (joinHigherRelations u v).rank =
      Module.finrank ℝ (relationSpace u ⊔ relationSpace v : Submodule ℝ (ι → ℝ)) := by
    rw [← Matrix.finrank_span_range_row, hrange, Submodule.span_union]
    rfl
  have hdu : Module.finrank ℝ (relationSpace u) = k := by
    rw [relationSpace, finrank_span_eq_card hu, hκ]
  have hdv : Module.finrank ℝ (relationSpace v) = k := by
    rw [relationSpace, finrank_span_eq_card hv, hτ]
  by_contra hlt
  have hb : Module.finrank ℝ (relationSpace u ⊔ relationSpace v : Submodule ℝ (ι → ℝ)) ≤ k := by omega
  have he : relationSpace u = relationSpace u ⊔ relationSpace v :=
    Submodule.eq_of_le_of_finrank_le le_sup_left (hb.trans_eq hdu.symm)
  have he' : relationSpace v = relationSpace u ⊔ relationSpace v :=
    Submodule.eq_of_le_of_finrank_le le_sup_right (hb.trans_eq hdv.symm)
  exact hne (he.trans he'.symm)

theorem higherRelation_inter_mass_le {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    [DecidableEq ι] {k : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (u : κ → ι → ℝ) (v : τ → ι → ℝ)
    (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v)
    (hκ : Fintype.card κ = k) (hτ : Fintype.card τ = k)
    (hne : relationSpace u ≠ relationSpace v) :
    columnMass p (fun x => relationPattern u x ∧ relationPattern v x) ≤ h ^ (k + 1) := by
  have himp (x : ι → Bool) (hx : relationPattern u x ∧ relationPattern v x) :
      joinHigherRelations u v *ᵥ (fun i => if x i then (1 : ℝ) else -1) = 0 := by
    funext i
    cases i with
    | inl i => exact hx.1 i
    | inr i => exact hx.2 i
  exact (prob_mono (isLaw_bernVec hp0 hp1 ι).nonneg himp).trans
    ((sign_affine_mass_le_rank hp0 hp1 hh hp hpc (joinHigherRelations u v) 0).trans
      (pow_le_pow_of_le_one hh hh1 (rank_joinHigherRelations_ge u v hu hv hκ hτ hne)))

def higherRelationCrossEvent {n : ℕ} {κ τ : Type*}
    (u : κ → Fin n → ℝ) (v : τ → Fin n → ℝ) (M : Fin n → Fin n → Bool) : Prop :=
  columnEvent (relationPattern u) M ∧ columnEvent (relationPattern v) (fun i j => M j i)

theorem prob_higherRelationCross_le {n k : ℕ} {κ τ : Type*} [Fintype κ] [Fintype τ]
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (u : κ → Fin n → ℝ) (v : τ → Fin n → ℝ)
    (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v)
    (hκ : Fintype.card κ = k) (hτ : Fintype.card τ = k) :
    prob (bernMat p (Fin n) (Fin n)) (higherRelationCrossEvent u v) ≤ h ^ (2 * k * n - k * k) := by
  obtain ⟨D, hD, hDu⟩ := exists_linear_fiber_coordinates (u : Matrix κ (Fin n) ℝ)
  obtain ⟨E, hE, hEv⟩ := exists_linear_fiber_coordinates (v : Matrix τ (Fin n) ℝ)
  have hru : Matrix.rank (u : Matrix κ (Fin n) ℝ) = k :=
    (LinearIndependent.rank_matrix (M := u) hu).trans hκ
  have hrv : Matrix.rank (v : Matrix τ (Fin n) ℝ) = k :=
    (LinearIndependent.rank_matrix (M := v) hv).trans hτ
  rw [hru] at hD
  rw [hrv] at hE
  rw [← prob_bernVec_curry]
  have hc := card_cross_deleted_general D E hD hE
  rw [← hc]
  apply columnMass_le_of_unique_fibers hp0 hp1 hh hp hpc
    (fun z : Fin n × Fin n => z.1 ∈ D ∨ z.2 ∈ E)
  intro x y hx hy hkeep
  have hrows (i : Fin n) (hi : i ∉ D) :
      (fun j => if x (i, j) then (1 : ℝ) else -1) =
        (fun j => if y (i, j) then (1 : ℝ) else -1) := by
    apply hEv
    · funext t
      exact (hx.2 i t).trans (hy.2 i t).symm
    · intro j hj
      rw [hkeep (i, j) (by simp [hi, hj])]
  have hcols (j : Fin n) :
      (fun i => if x (i, j) then (1 : ℝ) else -1) =
        (fun i => if y (i, j) then (1 : ℝ) else -1) := by
    apply hDu
    · funext t
      exact (hx.1 j t).trans (hy.1 j t).symm
    · intro i hi
      exact congrFun (hrows i hi) j
  funext z
  exact signBool_injective (congrFun (hcols z.2) z.1)

end

end NearFair
