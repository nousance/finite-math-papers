module

public import Review.Tikhomirov.TheoremA.Deterministic
public import Review.Tikhomirov.TheoremA.Params
public import Review.Tikhomirov.Threshold

@[expose] public section

/-!
# Proof of Theorem A: reduction to the dyadic levels

TeX 1924-1981, for the matrix `B_{n+1}(p) + s 1 1ᵀ` of size `n + 1` and the
unit normal `Y = unitNormal s W` to its first `n` columns `W`
(`Reduction.unitNormal`). The matrix `B^1` is an `n × (n+1)` Bernoulli matrix.

`prob_smin_le_levels`: if

* `q` bounds the probability that `‖(B^1 + s 1 1ᵀ) x‖₂ ≤ γ √(n+1)` for some
  `x ∈ Comp(δ_c, ν)` (Proposition 3.6), with `δ ≤ δ_c`;
* `T_p(x, L) ≤ T₀` for all `x ∈ Incomp(δ, ν)` (Lemma 5.1), `L ≥ 1`;
* `b` bounds the probability of `LevelEvent` at each level `T₀/2^j`, `j ≤ J`,

then for `0 < t ≤ γ (n+1)`

`P{s_min ≤ t/√(n+1)} ≤ q + δ⁻¹ (q + L T₀/2^{J+1} + L t/ν + (J+1) b)`.

The terms: `q` for compressible `x` (first rows of the matrix, TeX 1932-1936);
`δ⁻¹ q` for a compressible normal (TeX 1941-1943: "applying Proposition 3.6
the second time", here to the transposed matrix of the first `n` columns);
`δ⁻¹ L max(T₀/2^{J+1}, t/ν)` for an incompressible normal with threshold at
most `T₀/2^{J+1}` (TeX 1960-1970, in one application of
`Reduction.prob_lastCol_inner_le` and `bernLevy_le_of_threshold_le` instead of
a series over `j > J`); `δ⁻¹ b` for each level `j ≤ J`.
-/

namespace Tikhomirov.TheoremA

open Finset

noncomputable section

/-- The level event for the unit normal to the columns of `W`: it is
incompressible and its threshold is in `[T/2, T]`. -/
def NormalLevel (p s L δ ν T : ℝ) {n : ℕ} (W : Fin (n + 1) → Fin n → Bool) : Prop :=
  Reduction.unitNormal s W ∈ Incomp (n + 1) δ ν
    ∧ T / 2 ≤ threshold p (Reduction.unitNormal s W) L
    ∧ threshold p (Reduction.unitNormal s W) L ≤ T

/-- The event that the normal is at level `T` is, after transposition, inside
the level event of the `n × (n+1)` matrix (TeX 2036-2040). -/
theorem prob_normalLevel_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s L δ ν T : ℝ) {n : ℕ} :
    prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => NormalLevel p s L δ ν T (Reduction.firstCols M))
      ≤ prob (bernMat p (Fin n) (Fin (n + 1))) (LevelEvent p s L δ ν T) := by
  calc prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => NormalLevel p s L δ ν T (Reduction.firstCols M))
      = prob (bernMat p (Fin (n + 1)) (Fin n)) (NormalLevel p s L δ ν T) :=
        Reduction.prob_bernMat_firstCols p _
    _ ≤ prob (bernMat p (Fin (n + 1)) (Fin n))
          (fun W => LevelEvent p s L δ ν T fun j i => W i j) :=
        prob_mono (isLaw_bernMat hp0 hp1 _ _).nonneg fun W hW =>
          ⟨Reduction.unitNormal s W, hW.1, mulVec_transpose_unitNormal s W, hW.2.1, hW.2.2⟩
    _ = prob (bernMat p (Fin n) (Fin (n + 1))) (LevelEvent p s L δ ν T) :=
        Reduction.prob_bernMat_swap p _

/-- TeX 1941-1943: the probability that the unit normal is compressible is at
most the probability that the transposed matrix of the first `n` columns
(an `n × (n+1)` Bernoulli matrix) nearly annihilates a compressible vector. -/
theorem prob_normalComp_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) {δ δc ν γ : ℝ}
    (hδc : δ ≤ δc) (hγ : 0 ≤ γ) {n : ℕ} :
    prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => Reduction.unitNormal s (Reduction.firstCols M) ∈ Comp (n + 1) δ ν)
      ≤ prob (bernMat p (Fin n) (Fin (n + 1)))
          (fun N => ∃ x ∈ Comp (n + 1) δc ν,
            l2norm ((shiftMat s N).mulVec x) ≤ γ * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
  calc prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => Reduction.unitNormal s (Reduction.firstCols M) ∈ Comp (n + 1) δ ν)
      = prob (bernMat p (Fin (n + 1)) (Fin n))
          (fun W => Reduction.unitNormal s W ∈ Comp (n + 1) δ ν) :=
        Reduction.prob_bernMat_firstCols p
          (fun W : Fin (n + 1) → Fin n → Bool => Reduction.unitNormal s W ∈ Comp (n + 1) δ ν)
    _ ≤ prob (bernMat p (Fin (n + 1)) (Fin n))
          (fun W => (fun N : Fin n → Fin (n + 1) → Bool => ∃ x ∈ Comp (n + 1) δc ν,
            l2norm ((shiftMat s N).mulVec x) ≤ γ * Real.sqrt ((n + 1 : ℕ) : ℝ))
              fun j i => W i j) :=
        prob_mono (isLaw_bernMat hp0 hp1 _ _).nonneg fun W hW => by
          refine ⟨Reduction.unitNormal s W, comp_mono hδc hW, ?_⟩
          rw [mulVec_transpose_unitNormal, l2norm_zero]
          exact mul_nonneg hγ (Real.sqrt_nonneg _)
    _ = prob (bernMat p (Fin n) (Fin (n + 1)))
          (fun N => ∃ x ∈ Comp (n + 1) δc ν,
            l2norm ((shiftMat s N).mulVec x) ≤ γ * Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
        Reduction.prob_bernMat_swap p
          (fun N : Fin n → Fin (n + 1) → Bool => ∃ x ∈ Comp (n + 1) δc ν,
            l2norm ((shiftMat s N).mulVec x) ≤ γ * Real.sqrt ((n + 1 : ℕ) : ℝ))

/-- TeX 1932-1936: the compressible term of formula (3.1) for the square
matrix is bounded through its first `n` rows, when `t/√(n+1) ≤ γ √(n+1)`. -/
theorem prob_comp_square_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) {δ δc ν γ τ : ℝ}
    (hδc : δ ≤ δc) {n : ℕ} (hτ : τ ≤ γ * Real.sqrt ((n + 1 : ℕ) : ℝ)) :
    prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => ∃ x ∈ Comp (n + 1) δ ν, l2norm ((shiftMat s M).mulVec x) ≤ τ)
      ≤ prob (bernMat p (Fin n) (Fin (n + 1)))
          (fun N => ∃ x ∈ Comp (n + 1) δc ν,
            l2norm ((shiftMat s N).mulVec x) ≤ γ * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
  refine le_trans (prob_mono (isLaw_bernMat hp0 hp1 _ _).nonneg fun M hM => ?_)
    (prob_bernMat_firstRows p (fun N : Fin n → Fin (n + 1) → Bool => ∃ x ∈ Comp (n + 1) δc ν,
      l2norm ((shiftMat s N).mulVec x) ≤ γ * Real.sqrt ((n + 1 : ℕ) : ℝ))).le
  obtain ⟨x, hx, hxle⟩ := hM
  exact ⟨x, comp_mono hδc hx, (l2norm_firstRows_le s M x).trans (hxle.trans hτ)⟩

/-- **Reduction of Theorem A to the dyadic levels** (TeX 1924-1981). -/
theorem prob_smin_le_levels {p s γ δ δc ν L T0 q b t : ℝ} {n J : ℕ} (hp0 : 0 < p)
    (hp1 : p ≤ 1 / 2) (hδ : 0 < δ) (hδc : δ ≤ δc) (hν : 0 < ν) (hγ : 0 < γ) (hL : 1 ≤ L)
    (hT0 : 0 ≤ T0)
    (hcomp : prob (bernMat p (Fin n) (Fin (n + 1)))
        (fun N => ∃ x ∈ Comp (n + 1) δc ν,
          l2norm ((shiftMat s N).mulVec x) ≤ γ * Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤ q)
    (hthr : ∀ x ∈ Incomp (n + 1) δ ν, threshold p x L ≤ T0)
    (hlev : ∀ j ∈ Finset.range (J + 1),
      prob (bernMat p (Fin n) (Fin (n + 1))) (LevelEvent p s L δ ν (T0 / 2 ^ j)) ≤ b)
    (ht : 0 < t) (htγ : t ≤ γ * ((n + 1 : ℕ) : ℝ)) :
    prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => smin (shiftMat s M) ≤ t / Real.sqrt ((n + 1 : ℕ) : ℝ))
      ≤ q + δ⁻¹ * (q + L * (T0 / 2 ^ (J + 1)) + L * (t / ν) + ((J : ℝ) + 1) * b) := by
  have hp1' : p ≤ 1 := by linarith
  have hlaw := isLaw_bernMat hp0.le hp1' (Fin (n + 1)) (Fin (n + 1))
  have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := (Nat.cast_succ n).symm
  have hsm : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  have hδi : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  -- formula (3.1)
  have h31 := Reduction.prob_smin_shiftMat_le_unitNormal hp0.le hp1' s (n := n) hδ hν t
  rw [hcast] at h31
  -- the compressible term
  have hτ : t / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ γ * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hsm, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact htγ
  have hA := (prob_comp_square_le hp0.le hp1' s (δ := δ) (ν := ν) hδc hτ).trans hcomp
  -- the normal is compressible
  have hB1 := (prob_normalComp_le hp0.le hp1' s (δ := δ) (ν := ν) hδc hγ.le (n := n)).trans hcomp
  -- small threshold
  have ha0 : 0 ≤ T0 / 2 ^ (J + 1) := div_nonneg hT0 (by positivity)
  have hb0 : 0 ≤ t / ν := (div_pos ht hν).le
  have hB2 : prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => threshold p (Reduction.unitNormal s (Reduction.firstCols M)) L
            ≤ T0 / 2 ^ (J + 1)
          ∧ |∑ i, shiftMat s M i (Fin.last n)
              * Reduction.unitNormal s (Reduction.firstCols M) i| ≤ t / ν)
      ≤ L * (T0 / 2 ^ (J + 1)) + L * (t / ν) := by
    have hc : ∀ W : Fin (n + 1) → Fin n → Bool,
        threshold p (Reduction.unitNormal s W) L ≤ T0 / 2 ^ (J + 1) →
        bernLevy p (Reduction.unitNormal s W) (t / ν)
          ≤ L * max (T0 / 2 ^ (J + 1)) (t / ν) := fun W hW =>
      (bernLevy_mono hp0.le hp1' _ (le_max_right _ _)).trans
        (bernLevy_le_of_threshold_le hp0.le hp1' hL _ (hW.trans (le_max_left _ _)))
    have h1 := Reduction.prob_lastCol_inner_le hp0.le hp1' s (Reduction.unitNormal s)
      (fun W : Fin (n + 1) → Fin n → Bool =>
        threshold p (Reduction.unitNormal s W) L ≤ T0 / 2 ^ (J + 1)) hc
    have hc0 : 0 ≤ L * max (T0 / 2 ^ (J + 1)) (t / ν) :=
      mul_nonneg (by linarith) (ha0.trans (le_max_left _ _))
    have h2 : L * max (T0 / 2 ^ (J + 1)) (t / ν)
          * prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
            (fun M => threshold p (Reduction.unitNormal s (Reduction.firstCols M)) L
              ≤ T0 / 2 ^ (J + 1))
        ≤ L * max (T0 / 2 ^ (J + 1)) (t / ν) * 1 :=
      mul_le_mul_of_nonneg_left (hlaw.prob_le_one _) hc0
    have h3 : L * max (T0 / 2 ^ (J + 1)) (t / ν)
        ≤ L * (T0 / 2 ^ (J + 1)) + L * (t / ν) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (max_le_add_of_nonneg ha0 hb0) (by linarith)
    linarith
  -- the levels
  have hB3 : prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => ∃ j ∈ Finset.range (J + 1),
          NormalLevel p s L δ ν (T0 / 2 ^ j) (Reduction.firstCols M))
      ≤ ((J : ℝ) + 1) * b := by
    refine (prob_exists_le hlaw.nonneg (Finset.range (J + 1))
      (fun j M => NormalLevel p s L δ ν (T0 / 2 ^ j) (Reduction.firstCols M))).trans ?_
    refine (Finset.sum_le_sum fun j hj =>
      (prob_normalLevel_le hp0.le hp1' s L δ ν (T0 / 2 ^ j)).trans (hlev j hj)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact le_rfl
  -- the second term of formula (3.1) is inside the union
  have hincl : ∀ M : Fin (n + 1) → Fin (n + 1) → Bool,
      |∑ i, shiftMat s M i (Fin.last n)
          * Reduction.unitNormal s (Reduction.firstCols M) i| ≤ t / ν →
      Reduction.unitNormal s (Reduction.firstCols M) ∈ Comp (n + 1) δ ν
      ∨ ((threshold p (Reduction.unitNormal s (Reduction.firstCols M)) L ≤ T0 / 2 ^ (J + 1)
          ∧ |∑ i, shiftMat s M i (Fin.last n)
              * Reduction.unitNormal s (Reduction.firstCols M) i| ≤ t / ν)
        ∨ ∃ j ∈ Finset.range (J + 1),
            NormalLevel p s L δ ν (T0 / 2 ^ j) (Reduction.firstCols M)) := by
    intro M hM
    rcases Reduction.comp_or_incomp δ ν
      (Reduction.unitNormal_mem_sphere s (Reduction.firstCols M)) with hc | hi
    · exact Or.inl hc
    · rcases dyadic_cases (hthr _ hi) J with h1 | ⟨j, hj, h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, hM⟩)
      · exact Or.inr (Or.inr ⟨j, hj, hi, h2, h3⟩)
  have hB := (prob_mono hlaw.nonneg hincl).trans
    ((prob_or_le hlaw.nonneg _ _).trans
      (add_le_add le_rfl (prob_or_le hlaw.nonneg _ _)))
  have hBsum : prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => |∑ i, shiftMat s M i (Fin.last n)
          * Reduction.unitNormal s (Reduction.firstCols M) i| ≤ t / ν)
      ≤ q + L * (T0 / 2 ^ (J + 1)) + L * (t / ν) + ((J : ℝ) + 1) * b := by
    linarith
  have hfin := mul_le_mul_of_nonneg_left hBsum hδi
  linarith

end

end Tikhomirov.TheoremA
