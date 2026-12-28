module

public import Review.NearFair.Structured
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Relation labels imply the asserted rank defect

This is the deterministic-to-probabilistic connection common to all three
scale expansions. A family of `k` independent row relations forces rank at
most `number of rows - k`; its matrix probability is exactly its single-column
mass raised to the number of columns. Finite families then give a Bonferroni
lower bound for the actual rank-defect event.
-/

namespace NearFair

open Finset Matrix Tikhomirov

noncomputable section

theorem rank_add_card_le_of_relations {K : Type*} [Field K]
    {ι κ Λ : Type*} [Fintype ι] [Fintype κ] [Fintype Λ]
    (A : Matrix ι κ K) (u : Λ → ι → K) (hu : LinearIndependent K u)
    (hrel : ∀ l, u l ᵥ* A = 0) :
    A.rank + Fintype.card Λ ≤ Fintype.card ι := by
  have hs : Submodule.span K (Set.range u) ≤ LinearMap.ker A.transpose.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    change A.transpose *ᵥ u l = 0
    rw [mulVec_transpose]
    exact hrel l
  have hdim := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hu] at hdim
  have hnull := LinearMap.finrank_range_add_finrank_ker A.transpose.mulVecLin
  rw [finrank_range_mulVecLin, rank_transpose, Module.finrank_pi] at hnull
  omega

def signMatrixRect {ι κ : Type*} (M : ι → κ → Bool) : Matrix ι κ ℝ :=
  fun i j => if M i j then 1 else -1

def relationPattern {ι Λ : Type*} [Fintype ι] (u : Λ → ι → ℝ)
    (x : ι → Bool) : Prop :=
  ∀ l, ∑ i, u l i * (if x i then (1 : ℝ) else -1) = 0

theorem columnEvent_relations_iff {ι κ Λ : Type*} [Fintype ι]
    (u : Λ → ι → ℝ) (M : ι → κ → Bool) :
    columnEvent (relationPattern u) M ↔ ∀ l, u l ᵥ* signMatrixRect M = 0 := by
  constructor
  · intro h l
    funext j
    exact h j l
  · intro h j l
    exact congrFun (h l) j

theorem columnEvent_forces_rank_defect {ι κ Λ : Type*}
    [Fintype ι] [Fintype κ] [Fintype Λ]
    (u : Λ → ι → ℝ) (hu : LinearIndependent ℝ u) (M : ι → κ → Bool)
    (hM : columnEvent (relationPattern u) M) :
    (signMatrixRect M).rank + Fintype.card Λ ≤ Fintype.card ι :=
  rank_add_card_le_of_relations (signMatrixRect M) u hu
    ((columnEvent_relations_iff u M).mp hM)

/-- Any fixed independent family of row relations gives an exact finite-n
lower bound, for every bias in `[0,1]`. -/
theorem relation_mass_pow_le_rank_defect {ι κ Λ : Type*}
    [Fintype ι] [Fintype κ] [Fintype Λ] [DecidableEq ι] [DecidableEq κ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : Λ → ι → ℝ) (hu : LinearIndependent ℝ u) :
    columnMass p (relationPattern u) ^ Fintype.card κ ≤
      prob (bernMat p ι κ)
        (fun M => (signMatrixRect M).rank + Fintype.card Λ ≤ Fintype.card ι) := by
  rw [← prob_columnEvent (κ := κ)]
  exact prob_mono (isLaw_bernMat hp0 hp1 ι κ).nonneg
    (columnEvent_forces_rank_defect u hu)

/-- Bonferroni lower bound for the actual rank event. Its hypotheses are only
the linear independence of each displayed relation family; the intersection
term is an explicit probability, with no asymptotic estimate hidden in it. -/
theorem relation_firstMoment_le_rank_defect_add_overlap {ι κ Λ L : Type*}
    [Fintype ι] [Fintype κ] [Fintype Λ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq L]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset L) (u : L → Λ → ι → ℝ)
    (hu : ∀ l ∈ s, LinearIndependent ℝ (u l)) :
    (∑ l ∈ s, columnMass p (relationPattern (u l)) ^ Fintype.card κ) ≤
      prob (bernMat p ι κ)
        (fun M => (signMatrixRect M).rank + Fintype.card Λ ≤ Fintype.card ι) +
      ∑ l ∈ s, ∑ l' ∈ s.erase l,
        columnMass p (fun x => relationPattern (u l) x ∧ relationPattern (u l') x) ^
          Fintype.card κ := by
  have herror := structured_firstMoment_error (κ := κ) hp0 hp1 s
    (fun l => relationPattern (u l))
  have hmono : prob (bernMat p ι κ)
      (fun M => ∃ l ∈ s, columnEvent (relationPattern (u l)) M) ≤
      prob (bernMat p ι κ)
        (fun M => (signMatrixRect M).rank + Fintype.card Λ ≤ Fintype.card ι) := by
    apply prob_mono (isLaw_bernMat hp0 hp1 ι κ).nonneg
    rintro M ⟨l, hl, hM⟩
    exact columnEvent_forces_rank_defect (u l) (hu l hl) M hM
  have hlower := (abs_le.mp herror).1
  linarith

end

end NearFair
