module

public import Review.ExpansionProof.LinkPair

@[expose] public section

/-!
# Detecting maximal sign sections by lazy equality

Rational coordinates on the column span preserve all walks with integer
steps. Real independence of the pair representatives keeps the rational
dimension equal to the real rank. This lets us use the two product
formulas for a paired rational matrix.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset
open Review.LazyWalk (realSignMass realLazyMass SignedPairs)
open scoped Classical

variable {N : Type*} {m : ℕ}

/-- A paired real matrix attains the pivot bound and its lazy return
weight factors for every real parameter. -/
theorem paired_masses (A : Matrix N (Fin m) ℝ) (hp : SignedPairs ℝ A.col) :
    realSignMass A 0 = (1/2 : ℝ)^A.rank ∧
      ∀ p : ℝ, realLazyMass p A = (1 - 4*p + 6*p^2)^A.rank := by
  obtain ⟨hQ,hR⟩ := (LazyWalk.Exact.signedPairs_iff_rat ℝ A.col).mp hp
  obtain ⟨_,B,z,hk,hs,hl,hz,hb⟩ := LazyWalk.Exact.exists_walk_coordinates A.col 0
  have he : B.rank = A.rank := hk.trans (hR.symm.trans A.finrank_span_range_col)
  have hB := hb.mpr hQ
  rw [hz.mpr rfl] at hs
  constructor
  · change LazyWalk.Exact.realSignMass A 0 = _
    rw [LazyWalk.Exact.realSignMass_eq,← hs,hB.signMass_eq,he]
  · intro p
    change LazyWalk.Exact.realLazyMass p A = _
    rw [LazyWalk.Exact.realLazyMass_eq,← hl,hB.lazyMass_eq,he]

/-- An intrinsic test for independent signed pairs using both the number
of fair hits and the number of nonzero columns. -/
theorem signedPairs_iff_maximal_support (A : Matrix N (Fin m) ℝ) :
    SignedPairs ℝ A.col ↔ realSignMass A 0 = (1/2 : ℝ)^A.rank ∧
      (univ.filter fun i => A.col i ≠ 0).card = 2 * A.rank :=
  ⟨fun h => ⟨(paired_masses A h).1,support_eq_of_signedPairs A h⟩,
    fun h => (signedPairs_iff_support A h.1).mpr h.2⟩

/-- Equality at one positive parameter in the sharp interval detects
maximal sign mass and exactly two nonzero columns per rank unit. -/
theorem real_equality_iff_maximal_support {p : ℝ} (hp : 0 < p) (hle : p ≤ 1/32)
    (A : Matrix N (Fin m) ℝ) :
    (2 * (1 - 4*p + 6*p^2))^A.rank * realSignMass A 0 = realLazyMass p A ↔
      realSignMass A 0 = (1/2 : ℝ)^A.rank ∧
        (univ.filter fun i => A.col i ≠ 0).card = 2 * A.rank := by
  rw [Review.LazyWalk.real_equality_iff hp hle, and_iff_right rfl, signedPairs_iff_maximal_support]

/-- For an arbitrary target one must additionally require that it vanish. -/
theorem target_equality_iff_maximal_support {p : ℝ} (hp : 0 < p) (hle : p ≤ 1/32)
    (A : Matrix N (Fin m) ℝ) (b : N → ℝ) :
    (2 * (1 - 4*p + 6*p^2))^A.rank * realSignMass A b = realLazyMass p A ↔
      b = 0 ∧ realSignMass A b = (1/2 : ℝ)^A.rank ∧
        (univ.filter fun i => A.col i ≠ 0).card = 2 * A.rank := by
  rw [Review.LazyWalk.real_equality_iff hp hle, signedPairs_iff_maximal_support]
  exact and_congr_right fun hb => by rw [hb]

/-- At parameter zero all steps stay put. -/
theorem realLazyMass_zero {I : Type} [Fintype I] (A : Matrix N I ℝ) : realLazyMass 0 A = 1 := by
  rw [realLazyMass,Fintype.sum_eq_single (fun _ => none)]
  · have hz : A.mulVec (fun _ => 0) = 0 := Matrix.mulVec_zero A
    simp [Review.LazyWalk.weight, Review.LazyWalk.jump, hz]
  · intro y hy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    have hw : Review.LazyWalk.weight 0 (y i) = 0 := by
      cases he : y i with
      | none => exact (hi he).elim
      | some _ => rfl
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) hw) _

/-- At parameter zero the sole criterion at any target is maximal sign
mass. Singleton blocks and larger blocks may all occur. -/
theorem zero_equality_iff_maximal (A : Matrix N (Fin m) ℝ) (b : N → ℝ) :
    (2 * (1 - 4*0 + 6*0^2))^A.rank * realSignMass A b = realLazyMass 0 A ↔
      realSignMass A b = (1/2 : ℝ)^A.rank := by
  rw [realLazyMass_zero,div_pow,one_pow,eq_div_iff (by positivity)]
  norm_num [mul_comm]

end FiniteMath.Boundary.Links
end
