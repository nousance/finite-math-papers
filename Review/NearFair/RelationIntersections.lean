module

public import Review.NearFair.SubspaceMass
public import Review.NearFair.CopyCross

@[expose] public section

/-!
# Intersection bounds for genuine two-relation spaces

Two different two-dimensional row-relation spaces impose at least three
independent scalar constraints in every column. A row space together with
a column space determines `4*n-4` entries. These bounds apply to every
motif family once its canonical relation spaces have been identified.
-/

namespace NearFair

open Finset Matrix Tikhomirov

noncomputable section

def twoRelationSpace {ι : Type*} (u : Fin 2 → ι → ℝ) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ (Set.range u)

def joinRelations {ι : Type*} (u v : Fin 2 → ι → ℝ) : Matrix (Fin 2 ⊕ Fin 2) ι ℝ :=
  Sum.elim u v

theorem rank_joinRelations_ge_three {ι : Type*} [Fintype ι]
    (u v : Fin 2 → ι → ℝ) (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v)
    (hne : twoRelationSpace u ≠ twoRelationSpace v) :
    3 ≤ (joinRelations u v).rank := by
  have hrange : Set.range (joinRelations u v).row = Set.range u ∪ Set.range v := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr i => exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  have hdim : (joinRelations u v).rank = Module.finrank ℝ (twoRelationSpace u ⊔ twoRelationSpace v : Submodule ℝ (ι → ℝ)) := by
    rw [← Matrix.finrank_span_range_row, hrange, Submodule.span_union]
    rfl
  have hdu : Module.finrank ℝ (twoRelationSpace u) = 2 := by
    change Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 2
    rw [finrank_span_eq_card hu, Fintype.card_fin]
  have hdv : Module.finrank ℝ (twoRelationSpace v) = 2 := by
    change Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = 2
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  by_contra hlt
  have hbound : Module.finrank ℝ (twoRelationSpace u ⊔ twoRelationSpace v : Submodule ℝ (ι → ℝ)) ≤ 2 := by omega
  have heu : twoRelationSpace u = twoRelationSpace u ⊔ twoRelationSpace v :=
    Submodule.eq_of_le_of_finrank_le le_sup_left (hbound.trans_eq hdu.symm)
  have hev : twoRelationSpace v = twoRelationSpace u ⊔ twoRelationSpace v :=
    Submodule.eq_of_le_of_finrank_le le_sup_right (hbound.trans_eq hdv.symm)
  exact hne (heu.trans hev.symm)

theorem twoRelation_inter_mass_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (u v : Fin 2 → ι → ℝ) (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v)
    (hne : twoRelationSpace u ≠ twoRelationSpace v) :
    columnMass p (fun x => relationPattern u x ∧ relationPattern v x) ≤ h ^ 3 := by
  have himp (x : ι → Bool) (hx : relationPattern u x ∧ relationPattern v x) :
      joinRelations u v *ᵥ (fun i => if x i then (1 : ℝ) else -1) = 0 := by
    funext i
    cases i with
    | inl i => exact hx.1 i
    | inr i => exact hx.2 i
  have hmono := prob_mono (isLaw_bernVec hp0 hp1 ι).nonneg himp
  exact hmono.trans ((sign_affine_mass_le_rank hp0 hp1 hh hp hpc (joinRelations u v) 0).trans
    (pow_le_pow_of_le_one hh hh1 (rank_joinRelations_ge_three u v hu hv hne)))

def twoRelationCrossEvent {n : ℕ} (u v : Fin 2 → Fin n → ℝ)
    (M : Fin n → Fin n → Bool) : Prop :=
  columnEvent (relationPattern u) M ∧ columnEvent (relationPattern v) (fun i j => M j i)

/-- The row/column bound is uniform over every pair of independent
two-relation families, including arbitrary supports and coefficients. -/
theorem prob_twoRelationCross_le {n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (u v : Fin 2 → Fin n → ℝ) (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v) :
    prob (bernMat p (Fin n) (Fin n)) (twoRelationCrossEvent u v) ≤ h ^ (4 * n - 4) := by
  classical
  obtain ⟨D, hD, hDu⟩ := exists_linear_fiber_coordinates (u : Matrix (Fin 2) (Fin n) ℝ)
  obtain ⟨E, hE, hEv⟩ := exists_linear_fiber_coordinates (v : Matrix (Fin 2) (Fin n) ℝ)
  have hru : Matrix.rank (u : Matrix (Fin 2) (Fin n) ℝ) = 2 := by
    simpa only [Fintype.card_fin] using (LinearIndependent.rank_matrix (M := u) hu)
  have hrv : Matrix.rank (v : Matrix (Fin 2) (Fin n) ℝ) = 2 := by
    simpa only [Fintype.card_fin] using (LinearIndependent.rank_matrix (M := v) hv)
  rw [hru] at hD
  rw [hrv] at hE
  rw [← prob_bernVec_curry]
  have hc := card_cross_deleted D E hD hE
  rw [← hc]
  apply columnMass_le_of_unique_fibers hp0 hp1 hh hp hpc
    (fun z : Fin n × Fin n => z.1 ∈ D ∨ z.2 ∈ E)
  intro x y hx hy hkeep
  have hrows (i : Fin n) (hi : i ∉ D) :
      (fun j => if x (i, j) then (1 : ℝ) else -1) = (fun j => if y (i, j) then (1 : ℝ) else -1) := by
    apply hEv
    · funext t
      exact (hx.2 i t).trans (hy.2 i t).symm
    · intro j hj
      rw [hkeep (i, j) (by simp [hi, hj])]
  have hcols (j : Fin n) :
      (fun i => if x (i, j) then (1 : ℝ) else -1) = (fun i => if y (i, j) then (1 : ℝ) else -1) := by
    apply hDu
    · funext t
      exact (hx.1 j t).trans (hy.1 j t).symm
    · intro i hi
      exact congrFun (hrows i hi) j
  funext z
  exact signBool_injective (congrFun (hcols z.2) z.1)

end

end NearFair
