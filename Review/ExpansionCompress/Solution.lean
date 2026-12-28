module

public import Review.ExpansionProof.Compress
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-! # One vector

Lemma 6 of the paper. A block `X` has `R` rows and `N` columns with independent entries from
`{0,1,-1}`, and `V` is a fixed subspace of `ℝ^N`. If a compressible unit vector `x` satisfies
`Xᵀx ∈ V`, then, outside an event of arbitrarily small base, this is seen on boundedly many rows. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionCompress

open Finset Module
open scoped Classical

variable {R N : ℕ}

/-- The letter in row `i` and column `j`. The values 0, 1, 2 stand for the entries 0, 1, -1. -/
abbrev Block (R N : ℕ) := Fin R → Fin N → Fin 3

def letter : Fin 3 → ℝ := ![0, 1, -1]

/-- The probability of `E` when `P(0) = ρ` and `P(±1) = (1-ρ)(1/2 ± δ)`. -/
def pr (ρ δ : ℝ) (E : Block R N → Prop) : ℝ :=
  ∑ x : Block R N, if E x then ∏ i, ∏ j, ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)] (x i j) else 0

/-- Within Euclidean distance `ν` of a vector with at most `α R` nonzero coordinates. -/
def Compressible (α ν : ℝ) (x : EuclideanSpace ℝ (Fin R)) : Prop :=
  ∃ y : EuclideanSpace ℝ (Fin R), ((univ.filter fun i => y i ≠ 0).card : ℝ) ≤ α * R ∧ ‖x - y‖ ≤ ν

/-- Some compressible unit vector `x` satisfies `Xᵀx ∈ V`. -/
def Hit (α ν : ℝ) (V : Submodule ℝ (Fin N → ℝ)) (X : Block R N) : Prop :=
  ∃ x : EuclideanSpace ℝ (Fin R), ‖x‖ = 1 ∧ Compressible α ν x ∧
    (fun j => ∑ i, letter (X i j) * x i) ∈ V

/-- `E` depends only on the rows with index in `I`. -/
def DeterminedBy (I : Finset (Fin R)) (E : Block R N → Prop) : Prop :=
  ∀ X Y : Block R N, (∀ i ∈ I, X i = Y i) → (E X ↔ E Y)

theorem pr_eq (ρ δ : ℝ) (E : Block R N → Prop) :
    pr ρ δ E = Boundary.prob ρ (Boundary.pos ρ δ) (Boundary.neg ρ δ)
      (fun x : Boundary.Sample R N => E fun i j => x j i) := by
  unfold pr Boundary.prob
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ => Fin 3) _ _ fun x => ?_
  refine if_congr Iff.rfl ?_ rfl
  exact prod_comm

theorem letter_eq (a : Fin 3) : letter a = (Boundary.letter a : ℝ) := by
  fin_cases a <;> norm_num [letter, Boundary.letter]

theorem compressible_iff (α ν : ℝ) (x : EuclideanSpace ℝ (Fin R)) (hx : ‖x‖ = 1) :
    Compressible α ν x ↔ ¬ Review.ExpansionProjection.incompressible α ν x.ofLp := by
  have h1 : ∑ i, x i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
  constructor
  · rintro ⟨y, hy, hd⟩ ⟨-, h⟩
    refine (h y.ofLp hy).not_ge (le_trans (le_of_eq ?_) hd)
    rw [EuclideanSpace.norm_eq]
    simp
  · intro h
    by_contra hn
    refine h ⟨h1, fun y hy => ?_⟩
    by_contra hd
    refine hn ⟨WithLp.toLp 2 y, hy, le_trans (le_of_eq ?_) (not_lt.mp hd)⟩
    rw [EuclideanSpace.norm_eq]
    simp

/-- Lemma 6. The constants `α`, `ν` and `H` depend only on `c`, `ζ` and the bias budget `T`. The
bound `J` on the offset of the dimensions and the bound `k` on `dim V` come later and affect only
the size `n₀` from which the estimates hold. The estimates are uniform in `V`, in `I` and in the
entry law, also for zeros of positive density up to `1/4`. -/
theorem one_vector (T c ζ : ℝ) (hT : 0 ≤ T) (hc : 1/2 < c) (hζ : 0 < ζ) :
    ∃ α ν : ℝ, ∃ H : ℕ, 0 < α ∧ α ≤ 1/2 ∧ 0 < ν ∧ ν ≤ 1 ∧
      ∀ J k : ℕ, ∃ n₀ : ℕ, ∀ R N : ℕ, n₀ ≤ R → R ≤ N + J → N ≤ R + J →
        ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1/4 → |δ| ≤ 1/2 → R * δ^2 ≤ T →
          ∀ V : Submodule ℝ (Fin N → ℝ), finrank ℝ V ≤ k →
            ∃ (F : Block R N → Prop) (E : Finset (Fin R) → Block R N → Prop),
              pr ρ δ F ≤ ζ^R ∧
              (∀ I, I.card ≤ H → DeterminedBy I (E I) ∧ pr ρ δ (E I) ≤ c^R) ∧
              ∀ X, Hit α ν V X → F X ∨ ∃ I, I.card ≤ H ∧ E I X := by
  obtain ⟨α, ν, H, hα, hα', hν, hν', h⟩ := Boundary.localization_target T c ζ hT hc hζ
  refine ⟨α, ν, H, hα, hα', hν, hν', fun J k => ?_⟩
  obtain ⟨n₀, hn⟩ := h J k
  refine ⟨n₀, fun R N hR h1 h2 ρ δ hρ hρ' hδ ht V hV => ?_⟩
  let e := (WithLp.linearEquiv 2 ℝ (Fin N → ℝ))
  have hd : finrank ℝ (V.comap e.toLinearMap) ≤ k := by
    rw [show V.comap e.toLinearMap = V.map e.symm.toLinearMap from
      (Submodule.map_equiv_eq_comap_symm e.symm V).symm]
    exact (LinearEquiv.finrank_map_eq e.symm V).le.trans hV
  obtain ⟨E, hE, hF⟩ := hn R N hR h1 h2 ρ δ hρ hρ' hδ ht _ hd
  refine ⟨fun X => Boundary.Compressible α ν (V.comap e.toLinearMap) (fun j i => X i j) ∧
      ¬ ∃ I, I.card ≤ H ∧ E I (fun j i => X i j), fun I X => E I (fun j i => X i j), ?_, ?_, ?_⟩
  · rw [pr_eq]
    exact hF
  · intro I hI
    refine ⟨fun X Y hXY => ?_, ?_⟩
    · constructor
      · exact (hE I hI).2 _ _ fun j i hi => congrFun (hXY i hi) j
      · exact (hE I hI).2 _ _ fun j i hi => (congrFun (hXY i hi) j).symm
    · rw [pr_eq]
      exact (hE I hI).1
  · rintro X ⟨x, hx, hc, hv⟩
    by_cases hI : ∃ I, I.card ≤ H ∧ E I (fun j i => X i j)
    · exact Or.inr hI
    refine Or.inl ⟨⟨x.ofLp, ?_, (compressible_iff α ν x hx).mp hc, ?_⟩, hI⟩
    · rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
    · have he : e (WithLp.toLp 2 fun j => ∑ i, (Boundary.vector (fun i => X i j) i : ℝ) * x.ofLp i) =
          fun j => ∑ i, letter (X i j) * x i :=
        funext fun j => by
          change ∑ i, (Boundary.letter (X i j) : ℝ) * x.ofLp i = _
          exact sum_congr rfl fun i _ => by rw [letter_eq]
      rw [← he] at hv
      exact hv

#print axioms one_vector

end FiniteMath.Verification.ExpansionCompress
end
