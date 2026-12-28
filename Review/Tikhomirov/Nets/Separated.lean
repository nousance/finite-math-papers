module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separated sets in a ball are small (volumetric bound)

Deterministic input (N1) for the net arguments of Tikhomirov, "Singularity of
random Bernoulli matrices" (Annals of Mathematics 191 (2020)). Nothing here is
probabilistic.

* `Tikhomirov.Nets.card_le_of_separated`: in a finite-dimensional real normed
  space `E` (any norm), a finite set of points of norm at most `R` whose mutual
  distances are at least `ε > 0` has at most `(1 + 2 R / ε) ^ finrank ℝ E`
  elements.
* `Tikhomirov.Nets.card_le_of_separated_of_mem`: the same bound with the
  exponent `finrank ℝ W` when the points lie in a finite-dimensional subspace
  `W` of an arbitrary real normed space `E`.

The proof is the one of `Besicovitch.card_le_of_separated` in
`Mathlib/MeasureTheory/Covering/BesicovitchVectorSpace.lean` (which is the case
`R = 2`, `ε = 1`), with general radii: the open balls of radius `ε / 2` about
the points are pairwise disjoint and lie in the open ball of radius
`R + ε / 2` about `0`; compare Haar measures.
-/

namespace Tikhomirov.Nets

open Metric Set Module MeasureTheory

open scoped ENNReal

open scoped Function in
/-- **Separated sets are small.** In a finite-dimensional real normed space, a
finite set `s` contained in the closed ball of radius `R` whose distinct points
are at distance at least `ε > 0` has at most `(1 + 2 R / ε) ^ dim` points. -/
theorem card_le_of_separated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) (s : Finset E)
    (hs : ∀ c ∈ s, ‖c‖ ≤ R) (h : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → ε ≤ ‖c - d‖) :
    (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have δpos : 0 < ε / 2 := half_pos hε
  have ρpos : 0 < R + ε / 2 := by linarith
  set A := ⋃ c ∈ s, ball (c : E) (ε / 2) with hA
  have D : Set.Pairwise (s : Set E) (Disjoint on fun c => ball (c : E) (ε / 2)) := by
    rintro c hc d hd hcd
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    have := h c hc d hd hcd
    linarith
  have A_subset : A ⊆ ball (0 : E) (R + ε / 2) := by
    refine iUnion₂_subset fun x hx => ?_
    apply ball_subset_ball'
    rw [dist_zero_right]
    have := hs x hx
    linarith
  have I :
    (s.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 2) ^ finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal ((R + ε / 2) ^ finrank ℝ E) * μ (ball 0 1) :=
    calc
      (s.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 2) ^ finrank ℝ E) * μ (ball 0 1) = μ A := by
        rw [hA, measure_biUnion_finset D fun c _ => measurableSet_ball]
        simp only [μ.addHaar_ball_of_pos _ δpos]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) (R + ε / 2)) := measure_mono A_subset
      _ = ENNReal.ofReal ((R + ε / 2) ^ finrank ℝ E) * μ (ball 0 1) := by
        simp only [μ.addHaar_ball_of_pos _ ρpos]
  have J : (s.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 2) ^ finrank ℝ E) ≤
      ENNReal.ofReal ((R + ε / 2) ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne).1 I
  have K : (s.card : ℝ) * (ε / 2) ^ finrank ℝ E ≤ (R + ε / 2) ^ finrank ℝ E := by
    have := ENNReal.toReal_le_of_le_ofReal (pow_nonneg ρpos.le _) J
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg δpos.le _)] at this
  have e : R + ε / 2 = (1 + 2 * R / ε) * (ε / 2) := by
    have := hε.ne'
    field_simp
    ring
  rw [e, mul_pow] at K
  exact le_of_mul_le_mul_right K (pow_pos δpos _)

/-- **Separated sets are small, relative to a subspace.** If the points of the
separated set lie in a finite-dimensional subspace `W` (of a real normed space
that need not be finite-dimensional), the exponent is the dimension of `W`. -/
theorem card_le_of_separated_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (s : Finset E) (hW : ∀ c ∈ s, c ∈ W) (hs : ∀ c ∈ s, ‖c‖ ≤ R)
    (h : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → ε ≤ ‖c - d‖) :
    (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ finrank ℝ W := by
  classical
  have hcard : (s.subtype (· ∈ W)).card = s.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hW]
  rw [← hcard]
  refine card_le_of_separated hε hR _ (fun c hc => ?_) (fun c hc d hd hcd => ?_)
  · exact hs c (Finset.mem_subtype.1 hc)
  · exact h c (Finset.mem_subtype.1 hc) d (Finset.mem_subtype.1 hd) (fun e => hcd (Subtype.ext e))

end Tikhomirov.Nets
