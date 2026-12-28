module

public import Review.Tikhomirov.Lattice5.Admissible

@[expose] public section

/-!
# Two remarks on the use of Section 5's lattice lemmas

1. **Corollary 5.5 is not a consequence of the two displayed bounds of
   Lemma 5.4 alone** (`lemma_bounds_do_not_give_membership`). The paper says
   "Lemma 5.4 immediately implies" the corollary (TeX 1886). The two bounds of
   Lemma 5.4 (TeX 1816-1819) say nothing from above about the first coordinate:
   the upper bounds are for `i > 2^{-j} δ n` with `2^j ≤ δ n`, hence for
   `i ≥ 2`. For `n = 2`, `δ = 1/2`, `ν = T = T₀ = 1` the integer vector
   `(10, 0)` satisfies both bounds (with `T₀` in the place of `T_p(x, L)`) and
   is not in `𝒜(n, δ, ν, T)`, whose first factor is contained in `[-4, 4]`.
   The corollary itself is true (`permutationsCorollaryWith_holds`); its proof
   uses, for the first coordinate, the first property of `Y(p, x, L, s)` and
   `|x_i| ≤ 1` (`first_coordinate_le`).

2. **The comparison of `T` with `ν/N` in the proof of Theorem A** (TeX 2003):
   with `N = ⌊ν/T⌋ - 1` the paper writes `(c/2) L T ≥ c L ν / (4N)`, that is
   `T/2 ≥ ν/(4N)`. Under the assumption in force there (`ν/T ≥ 2`, from
   `√n ≥ 2K/ν`, TeX 1921) this fails when `2 < ν/T < 3`, where `N = 1`
   (`not_half_threshold_ge_literal`: `ν = 1`, `T = 2/5`). What holds:
   `T/2 ≥ ν/(6N)` whenever `ν/T ≥ 2` (`half_threshold_ge`), and
   `T/2 ≥ ν/(4N)` whenever `ν/T ≥ 3` (`half_threshold_ge_of_three`). So the
   paper's inequality needs `√n ≥ 3K/ν` in the place of `√n ≥ 2K/ν`, or the
   constant `6` in the place of `4`.
-/

namespace Tikhomirov.Lattice5

open Finset

noncomputable section

/-! ## Corollary 5.5 needs more than the bounds of Lemma 5.4 -/

/-- The integer vector `(10, 0)`. -/
def badY : Fin 2 → ℤ := fun i => if (i : ℕ) = 0 then 10 else 0

/-- The implication "the two bounds of Lemma 5.4 give membership in
`𝒜(n, δ, ν, T)`", for integer vectors, is false. -/
theorem lemma_bounds_do_not_give_membership :
    ¬ ∀ (n : ℕ) (δ ν T T₀ : ℝ) (y : Fin n → ℤ), 2 ≤ n → 1 / (n : ℝ) ≤ δ → δ ≤ 1 / 2 →
      0 < ν → ν ≤ 1 → 0 < T → T / 2 ≤ T₀ → T₀ ≤ T →
      (∀ i : Fin n, (i : ℝ) + 1 ≤ δ * n → ν / T₀ - 1 < |(y i : ℝ)|) →
      (∀ j : ℕ, (j : ℝ) ≤ Real.logb 2 (δ * n) →
        ∀ i : Fin n, (2 : ℝ) ^ (-(j : ℝ)) * δ * n < (i : ℝ) + 1 →
          |(y i : ℝ)| ≤ (2 : ℝ) ^ (((j : ℝ) + 1) / 2) / (Real.sqrt δ * T₀) + 1) →
      ∀ i : Fin n, y i ∈ boxA n δ ν T i := by
  intro h
  have hδn : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  have key := h 2 (1 / 2) 1 1 1 badY le_rfl (by norm_num) le_rfl one_pos le_rfl one_pos
    (by norm_num) le_rfl
  rw [hδn] at key
  refine absurd (key ?_ ?_ 0) ?_
  · -- the lower bound, for the first coordinate only
    intro i hi
    have hi0 : (i : ℕ) = 0 := by
      have h1 : ((i : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.le_zero.mp (Nat.cast_le.mp h1)
    have hy : badY i = 10 := by
      unfold badY
      rw [ite_eq_left hi0]
    have h10 : (0 : ℝ) < |((10 : ℤ) : ℝ)| := abs_pos.mpr (by norm_num)
    rw [hy]
    linarith
  · -- the upper bounds: none for the first coordinate
    intro j hj i hi
    by_cases hi0 : (i : ℕ) = 0
    · exfalso
      rw [Real.logb_one] at hj
      have hj0 : j = 0 := Nat.le_zero.mp (by exact_mod_cast hj)
      subst hj0
      have hi0' : ((i : ℕ) : ℝ) = 0 := by exact_mod_cast hi0
      rw [hi0', Nat.cast_zero, neg_zero, Real.rpow_zero] at hi
      norm_num at hi
    · have hy : badY i = 0 := by
        unfold badY
        rw [ite_eq_right hi0]
      rw [hy, Int.cast_zero, abs_zero]
      have h0 : 0 ≤ (2 : ℝ) ^ (((j : ℝ) + 1) / 2) / (Real.sqrt (1 / 2) * 1) := by
        positivity
      linarith
  · -- `(10, 0)` is not in the box
    intro hmem
    have hy : badY 0 = 10 := by
      unfold badY
      rw [ite_eq_left (Fin.val_zero 2)]
    unfold boxA at hmem
    rw [ite_eq_left (Fin.val_zero 2), hy] at hmem
    have h1 := (mem_sdiff.mp hmem).1
    unfold boxRange at h1
    rw [mem_Icc] at h1
    have h8 : (8 : ℤ) < ⌈2 * Real.sqrt ((2 : ℕ) : ℝ) / 1⌉ := by omega
    have h8' := Int.lt_ceil.mp h8
    have hs : Real.sqrt ((2 : ℕ) : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    rw [div_one, Int.cast_ofNat] at h8'
    linarith

/-! ## The comparison of `T` with `ν/N` (TeX 2003) -/

/-- For `T ∈ (0, ν/2]` and `N = ⌊ν/T⌋ - 1`: `T/2 ≥ ν/(6N)`. -/
theorem half_threshold_ge {ν T : ℝ} (hT : 0 < T) (hT2 : T ≤ ν / 2) :
    ν / (6 * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ≤ T / 2 := by
  obtain ⟨N, hN, hN1, -, -, hNlt⟩ := floor_facts hT hT2
  rw [hN]
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  rw [div_le_iff₀ (by linarith)]
  rw [div_lt_iff₀ hT] at hNlt
  have h := mul_le_mul_of_nonneg_right (show (N : ℝ) + 2 ≤ 3 * N by linarith) hT.le
  linarith

/-- For `T ∈ (0, ν/3]` and `N = ⌊ν/T⌋ - 1`: `T/2 ≥ ν/(4N)`, the inequality of
TeX 2003. -/
theorem half_threshold_ge_of_three {ν T : ℝ} (hT : 0 < T) (hT3 : T ≤ ν / 3) :
    ν / (4 * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ≤ T / 2 := by
  have hT2 : T ≤ ν / 2 := by linarith
  obtain ⟨N, hN, hN1, -, hNle, hNlt⟩ := floor_facts hT hT2
  rw [hN]
  have hq : 3 ≤ ν / T := by
    rw [le_div_iff₀ hT]
    linarith
  have hN2 : (2 : ℝ) ≤ N := by
    have h : ((1 : ℕ) : ℝ) < (N : ℝ) := by
      push_cast
      linarith
    have h' : 2 ≤ N := Nat.succ_le_of_lt (Nat.cast_lt.mp h)
    exact_mod_cast h'
  rw [div_le_iff₀ (by linarith)]
  rw [div_lt_iff₀ hT] at hNlt
  have h := mul_le_mul_of_nonneg_right (show (N : ℝ) + 2 ≤ 2 * N by linarith) hT.le
  linarith

/-- The inequality `T/2 ≥ ν/(4N)` of TeX 2003 fails under `ν/T ≥ 2` alone:
`ν = 1`, `T = 2/5`, `N = 1`. -/
theorem not_half_threshold_ge_literal :
    ¬ ∀ ν T : ℝ, 0 < ν → ν ≤ 1 → 0 < T → T ≤ ν / 2 →
      ν / (4 * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ≤ T / 2 := by
  intro h
  have hfl : ⌊(1 : ℝ) / (2 / 5)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have h1 := h 1 (2 / 5) one_pos le_rfl (by norm_num) (by norm_num)
  rw [hfl] at h1
  norm_num at h1

end

end Tikhomirov.Lattice5
