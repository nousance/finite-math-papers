module

public import Review.Tikhomirov.Lattice5.Admissible

@[expose] public section

/-!
# The smaller coordinate cap required by thinning

The original lattice boxes are admissible in dimension `n`.  After thinning,
the selected dimension is smaller.  This proves the additional `n*N/2`
coordinate bound needed to keep the selected box admissible, with an explicit
dimension cutoff.
-/

namespace NearFair

open Tikhomirov Tikhomirov.Lattice5 Finset

noncomputable section

theorem boxA_max_le_half {δ ν T : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hn : 400 * (1 / (Real.sqrt δ * ν)) ^ 2 ≤ n)
    (hT : 0 < T) (hT2 : T ≤ ν / 2) :
    ∀ i : Fin n, ∀ z ∈ boxA n δ ν T i,
      (z : ℝ) ≤ (n : ℝ) * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ) / 2 := by
  let D : ℝ := 1 / (Real.sqrt δ * ν)
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsδ1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsν : 0 < Real.sqrt δ * ν := mul_pos hsδ hν
  have hD : 0 < D := div_pos one_pos hsν
  have hDeq : D * (Real.sqrt δ * ν) = 1 := one_div_mul_cancel hsν.ne'
  have hDδ : 1 ≤ D * Real.sqrt δ := by
    have h := mul_le_mul_of_nonneg_left hν1 (mul_pos hD hsδ).le
    linarith
  have hD1 : 1 ≤ D := by
    have h := mul_le_mul_of_nonneg_left hsδ1 hD.le
    linarith
  have hδD : 1 ≤ δ * D ^ 2 := by
    have h := mul_le_mul hDδ hDδ zero_le_one (mul_pos hD hsδ).le
    have he : D * Real.sqrt δ * (D * Real.sqrt δ) =
        (Real.sqrt δ * Real.sqrt δ) * D ^ 2 := by ring
    rw [he, Real.mul_self_sqrt hδ.le] at h
    linarith
  have hδn : 1 ≤ δ * n := by
    have h := mul_le_mul_of_nonneg_left hn hδ.le
    change δ * (400 * D ^ 2) ≤ δ * n at h
    linarith
  have hsn0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hmul : Real.sqrt (n : ℝ) * Real.sqrt n = n :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hsn20 : 20 * D ≤ Real.sqrt n := by
    by_contra hc
    have h := mul_self_lt_mul_self hsn0 (not_le.mp hc)
    rw [hmul] at h
    change 400 * D ^ 2 ≤ n at hn
    nlinarith
  have hsn1 : 1 ≤ Real.sqrt n := by linarith
  obtain ⟨N, hN, hN1, _, _, hNlt⟩ := floor_facts hT hT2
  rw [hN]
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  intro i z hz
  obtain ⟨ρ, hρ1, _, hρ3, h⟩ := boxA_cases hδ hδ1 hδn ν T i
  have hρ0 : 0 ≤ ρ := by linarith
  have hz' : z ∈ boxRange (ρ / T) := by
    rcases h with h | h
    · rwa [h.2] at hz
    · rw [h.2.2] at hz
      exact (mem_sdiff.mp hz).1
  have h1 := lt_of_mem_boxRange hz'
  have hr := ratio_le hρ0 hν hN1 hNlt
  have h2 : 3 * ρ * N / ν ≤ 9 * D * Real.sqrt n * N := by
    have h5 : 3 * ρ * N / ν ≤ 3 * (3 * Real.sqrt n / Real.sqrt δ) * N / ν :=
      (div_le_div_iff_of_pos_right hν).mpr
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ3 (by norm_num)) (by linarith))
    have he : 3 * (3 * Real.sqrt n / Real.sqrt δ) * N / ν =
        9 * D * Real.sqrt n * N := by dsimp [D]; ring
    rwa [he] at h5
  have h3 : 9 * D * Real.sqrt n * N + 2 ≤ n * N / 2 := by
    have hA : 20 * D * Real.sqrt n ≤ n := by
      have h := mul_le_mul_of_nonneg_right hsn20 hsn0
      rwa [hmul] at h
    have hB : 2 ≤ D * Real.sqrt n := by nlinarith
    have hC := mul_le_mul_of_nonneg_right hA (show (0 : ℝ) ≤ N by positivity)
    have hE := mul_le_mul hB hN1' zero_le_one (show 0 ≤ D * Real.sqrt n by positivity)
    nlinarith
  linarith

end

end NearFair
