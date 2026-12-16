module

public import FiniteMath.FiniteLaw.JSSProductModel

@[expose] public section

/-!
# Endpoint and one-atom checks

These identities are proved from the product model alone. Full corank
requires every entry to be zero. A matrix of constant entries has rank
at most one, including when the constant is zero.
-/

noncomputable section
open MeasureTheory Filter Finset Matrix
open scoped Classical
namespace JSSClient

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem tail_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    tail μ n 0 = 1 := by
  have h : deficient n 0 = Set.univ := Set.eq_univ_of_forall fun _ => Nat.zero_le _
  rw [tail, h, Measure.real_def, measure_univ, ENNReal.toReal_one]

theorem tail_over_size (μ : Measure ℝ) [IsProbabilityMeasure μ] {n k : ℕ} (hk : n < k) :
    tail μ n k = 0 := by
  have h : deficient n k = ∅ := by
    ext x
    change (k ≤ Module.finrank ℝ (LinearMap.ker (matrix x).mulVecLin)) ↔ False
    rw [rank_nullity, iff_false]
    omega
  rw [tail, h, Measure.real_def, measure_empty, ENNReal.toReal_zero]

theorem tail_full (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    tail μ n n = μ.real {0} ^ (n*n) := by
  have he : deficient n n = {fun _ => 0} := by
    ext x
    rw [deficient, Set.mem_ofPred, rank_nullity, Set.mem_singleton_iff]
    constructor
    · intro h
      have hz : (matrix x).rank = 0 := by omega
      rw [← Matrix.finrank_span_range_col, Submodule.finrank_eq_zero,
        Submodule.span_eq_bot] at hz
      funext p
      exact congrFun (hz _ ⟨p.2,rfl⟩) p.1
    · rintro rfl
      change (0 : Matrix (Fin n) (Fin n) ℝ).rank + n ≤ n
      simp
  rw [tail, he, point, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin]

private lemma full_atom {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {x : Ω} {E : Set Ω}
    (hp : P.real {x} = 1) (h : x ∈ E) : P.real E = 1 := by
  apply (ENNReal.toReal_eq_one_iff _).mpr
  refine le_antisymm ((measure_mono (Set.subset_univ E)).trans_eq measure_univ) ?_
  exact ((ENNReal.toReal_eq_one_iff _).mp hp).symm.le.trans
    (measure_mono (Set.singleton_subset_iff.mpr h))

theorem one_point {c : ℝ} (hc : μ.real {c} = 1) {n k : ℕ} (hkn : k < n) :
    FiniteLaw μ ∧ collision μ k = 1 ∧ tail μ n k = 1 := by
  refine ⟨⟨{c},by simpa using hc⟩,?_,?_⟩
  · apply full_atom _ (x := fun _ => c)
    · rw [point]
      simp [hc]
    · exact fun _ _ => rfl
  · apply full_atom _ (x := fun _ => c)
    · rw [point]
      simp [hc]
    · rw [deficient, Set.mem_ofPred, rank_nullity]
      have he : matrix (n := n) (fun _ => c) =
          vecMulVec (fun _ => c) (fun _ => (1:ℝ)) := by
        ext i j
        simp [matrix, Matrix.vecMulVec_apply]
      rw [he]
      have hr := Matrix.rank_vecMulVec_le (fun _ : Fin n => c) (fun _ : Fin n => (1:ℝ))
      omega

theorem dirac_check (c : ℝ) {n k : ℕ} (hkn : k < n) :
    FiniteLaw (Measure.dirac c) ∧ collision (Measure.dirac c) k = 1 ∧
      tail (Measure.dirac c) n k = 1 := by
  apply one_point (c := c) _ hkn
  rw [Measure.real_def, Measure.dirac_apply_of_mem (Set.mem_singleton c), ENNReal.toReal_one]

end JSSClient
