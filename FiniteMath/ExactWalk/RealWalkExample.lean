module

public import FiniteMath.ExactWalk.RealWalk

@[expose] public section

/-!
# When the two comparisons differ

The row with two copies each of 1 and an irrational real number t has
two independent directions over the rationals and just one over the
reals. At zero it attains the rational bound strictly below the real one.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

/-- The family 1, 1, t, t. -/
def twoCopies (t : ℝ) : Matrix Unit (Fin 2 × Bool) ℝ :=
  Matrix.of fun _ i => if i.1 = 0 then 1 else t

private lemma twoCopies_independent {t : ℝ} (ht : ∀ q : ℚ, (q : ℝ) ≠ t) :
    LinearIndependent ℚ (fun i => (twoCopies t).col (i, false)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  have h : (c 0 : ℝ) + (c 1 : ℝ) * t = 0 := by
    have h₀ := congrFun hc ()
    simpa [Fin.sum_univ_two, Pi.smul_apply, ← Rat.cast_smul_eq_qsmul ℝ, twoCopies] using h₀
  have h₁ : c 1 = 0 := by
    by_contra hne
    apply ht (-(c 0) / c 1)
    rw [Rat.cast_div, Rat.cast_neg, div_eq_iff (by exact_mod_cast hne : (c 1 : ℝ) ≠ 0)]
    linarith
  have h₀ : c 0 = 0 := by simpa [h₁] using h
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

/-- The same matrix is an extremizer over the rational column span
and is strict for the ordinary real rank. -/
theorem twoCopies_gap {t p : ℝ} (ht : ∀ q : ℚ, (q : ℝ) ≠ t)
    (hp : 0 < p) (hle : p ≤ 1 / 32) :
    let A := twoCopies t
    A.rank = 1 ∧ Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) = 2 ∧
    (2 * (1 - 4*p + 6*p^2)) ^ 2 * realSignMass A 0 = realLazyMass p A ∧
    (2 * (1 - 4*p + 6*p^2)) * realSignMass A 0 < realLazyMass p A := by
  let A := twoCopies t
  have hi := twoCopies_independent ht
  have hs : SignedPairs ℚ A.col :=
    ⟨2, Function.Embedding.refl _, hi, fun _ => Or.inl rfl, fun j hj => (hj ⟨j, rfl⟩).elim⟩
  have hr : A.rank = 1 := by
    have hu : A.rank ≤ 1 := by simpa using A.rank_le_card_height
    by_contra hn
    have hz : A.rank = 0 := by omega
    have hmem : A.col (0, false) ∈ Submodule.span ℝ (Set.range A.col) :=
      Submodule.subset_span ⟨_, rfl⟩
    rw [Submodule.finrank_eq_zero.mp (A.finrank_span_range_col.trans hz),
      Submodule.mem_bot] at hmem
    exact hi.ne_zero 0 hmem
  have hq : Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) = 2 := by
    have he : Set.range A.col = Set.range (fun i => (twoCopies t).col (i, false)) := by
      ext x
      constructor
      · rintro ⟨⟨i, _⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨(i, false), rfl⟩
    rw [he, finrank_span_eq_card hi, Fintype.card_fin]
  refine ⟨hr, hq, ?_, ?_⟩
  · have he := (real_comparison_rat_eq_iff hp hle A 0).mpr ⟨rfl, hs⟩
    rwa [hq] at he
  · have hl := real_comparison_strict_of_rank_lt hp.le hle A 0 (by omega)
    rwa [hr, pow_one] at hl

end LazyWalk.Exact
