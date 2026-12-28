module

public import Review.Tikhomirov.Lattice
public import Review.Tikhomirov.Lattice5.Permutations

@[expose] public section

/-!
# Corollary 5.5: the permuted vector lies in `𝒜(n, δ, ν, T)`

`permutationsCorollaryWith_holds`: Corollary 5.5 of Tikhomirov's paper
(TeX 1887-1894) in the form `Statements.permutationsCorollaryWith C₅₃ c₅₃ 16`,
with the same set of permutations (`sortPerms n`) and the same constant `16`
as in Lemma 5.4.

The paper says that Lemma 5.4 "immediately implies" the corollary (TeX 1886).
The membership `Y_{σ(i)} ∈ A_i` is checked here coordinate by coordinate:

* `i > δ n` (TeX 1874-1877): the bound of Lemma 5.4 with `j = 0` and
  `T_p(x, L) ≥ T/2`, since `2 · 2^{1/2} = √8`.
* `2^{-j} δ n < i ≤ 2^{-j+1} δ n`, `i ≥ 2` (TeX 1869-1872): the bound of
  Lemma 5.4 with the same `j` (which satisfies `2^j ≤ δ n` because `i ≥ 2`),
  `T_p(x, L) ≥ T/2` and `2 · 2^{(j+1)/2} = 2^{(j+3)/2}`; the lower bound of
  Lemma 5.4 with `T_p(x, L) ≤ T` keeps the coordinate out of the removed
  interval.
* `i = 1` (TeX 1880-1882): the lower bound as before (`1 ≤ δ n`). The upper
  bound `|Y_{σ(1)}| ≤ ⌈2√n/T⌉ + 1` is **not** among the conclusions of
  Lemma 5.4, whose upper bounds concern `i > 2^{-j} δ n` with `2^j ≤ δ n`, so
  never `i = 1`. It follows from the first property of `Y`
  (`‖(√n/T_p) x - Y‖_∞ ≤ 1`, TeX 1791), `|x_i| ≤ 1` and `T_p(x, L) ≥ T/2`
  (`first_coordinate_le`).

The statement is for every `T > 0`, as in TeX 1890; neither `T ≤ 1` nor
`ν/T ≥ 2` (the range in which the paper defines `𝒜(n, δ, ν, T)`, TeX 1862-1863)
is needed for the membership.
-/

namespace Tikhomirov.Lattice5

open Finset

noncomputable section

variable {n : ℕ}

/-- Passing from `T_p(x, L) ≥ T/2` to `T`: `R/(s T₀) ≤ 2R/(s T)`. -/
theorem div_threshold_le {R s T T₀ : ℝ} (hR : 0 ≤ R) (hs : 0 < s) (hT : 0 < T)
    (h : T / 2 ≤ T₀) : R / (s * T₀) ≤ 2 * R / (s * T) := by
  have hT0 : 0 < T₀ := by linarith
  rw [div_le_div_iff₀ (mul_pos hs hT0) (mul_pos hs hT)]
  have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg hR hs.le)
  linarith

/-- The bound for the first coordinate (the set `A_1`, TeX 1880-1882), which
holds for every coordinate of a unit vector: `|Y_k| ≤ 2√n/T + 1` when
`|(√n/T₀) x_k - Y_k| ≤ 1` and `T/2 ≤ T₀`. -/
theorem first_coordinate_le {x : Fin n → ℝ} (hx : x ∈ sphere n) {T T₀ : ℝ} (hT : 0 < T)
    (h : T / 2 ≤ T₀) (k : Fin n) {yk : ℝ}
    (hclose : |Real.sqrt n / T₀ * x k - yk| ≤ 1) :
    |yk| ≤ 2 * Real.sqrt n / T + 1 := by
  have hT0 : 0 < T₀ := by linarith
  have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hc0 : 0 ≤ Real.sqrt n / T₀ := div_nonneg hsn hT0.le
  have hx' : ∑ i, x i ^ 2 = 1 := hx
  have hxk : x k ^ 2 ≤ ∑ i, x i ^ 2 :=
    Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg (x i)) (mem_univ k)
  have hx1 : |x k| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    exact hxk.trans_eq hx'
  have h3 := abs_spv_le hc0 hclose
  have h4 : Real.sqrt n / T₀ * |x k| ≤ Real.sqrt n / T₀ * 1 :=
    mul_le_mul_of_nonneg_left hx1 hc0
  have h5 : Real.sqrt n / T₀ ≤ 2 * Real.sqrt n / T := by
    rw [div_le_div_iff₀ hT0 hT]
    have h6 := mul_le_mul_of_nonneg_left h hsn
    linarith
  linarith

/-- **Corollary 5.5** (TeX 1887-1894) with the constant `16` of Lemma 5.4, for
any values of the constants of Lemma 5.3. -/
theorem permutationsCorollaryWith_holds (C₅₃ c₅₃ : ℝ) :
    Statements.permutationsCorollaryWith C₅₃ c₅₃ 16 := by
  intro n hn
  refine ⟨sortPerms n, ?_, ?_⟩
  · have h := card_sortPerms_le n
    exact_mod_cast h
  intro p δ s ν L T hp0 hp1 hδn hδ1 _ _ hν _ hL hT x hx hT2 hT1 Y hY
  have hn0 : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hδ : 0 < δ := lt_of_lt_of_le (div_pos one_pos hnpos) hδn
  have hδn0 : 0 < δ * n := mul_pos hδ hnpos
  have h1δn : 1 ≤ δ * n := by
    rw [div_le_iff₀ hnpos] at hδn
    exact hδn
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hx' : x ∈ sphere n ∧ x ∉ Comp n δ ν := hx
  obtain ⟨σ, hσmem, hlow, hup⟩ :=
    specialPermutations_aux hn hp0 hp1 hδ (by linarith) hν hL hx hY
  have hclose := hY.close
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, threshold p x L = T₀ := ⟨_, rfl⟩
  rw [hT₀] at hT2 hT1 hlow hup hclose
  have hT0 : 0 < T₀ := by linarith
  have hνT : ν / T ≤ ν / T₀ := by
    rw [div_le_div_iff₀ hT hT0]
    exact mul_le_mul_of_nonneg_left hT1 hν.le
  refine ⟨σ, hσmem, fun i => ?_⟩
  unfold boxA
  split_ifs with h0 h1
  · -- the first coordinate
    have hi0 : (i : ℝ) = 0 := by exact_mod_cast h0
    rw [mem_sdiff]
    refine ⟨mem_boxRange ?_, not_mem_boxHole ?_⟩
    · exact first_coordinate_le hx'.1 hT hT2 (σ i) (hclose (σ i))
    · have h := hlow i (by rw [hi0]; linarith)
      linarith
  · -- `i > δ n`
    have h := hup 0 (by rw [Nat.cast_zero]; exact Real.logb_nonneg (by norm_num) h1δn) i
      (by rw [Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul]; exact h1)
    rw [Nat.cast_zero, zero_add] at h
    refine mem_boxRange ?_
    have h2 := div_threshold_le (R := (2 : ℝ) ^ ((1 : ℝ) / 2))
      (Real.rpow_pos_of_pos (by norm_num) _).le hsδ hT hT2
    rw [← sqrt_eight] at h2
    linarith
  · -- the blocks `2^{-j} δ n < i ≤ 2^{-j+1} δ n`
    have h1' : (i : ℝ) + 1 ≤ δ * n := not_lt.mp h1
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hspec := blockIndex_spec (δ := δ) (n := n) (i := (i : ℕ) + 1) (Nat.succ_pos _)
      (by push_cast; exact h1')
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, blockIndex δ n ((i : ℕ) + 1) = J + 1 := ⟨_, rfl⟩
    rw [hJ]
    rw [hJ, Nat.add_sub_cancel] at hspec
    push_cast at hspec
    obtain ⟨hs1, hs2⟩ := hspec
    have hP : (0 : ℝ) < 2 ^ J := by positivity
    have h2J : (2 : ℝ) ^ (J + 1) ≤ δ * n := by
      have h := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ (i : ℝ) + 1 by linarith) hP.le
      rw [pow_succ]
      linarith
    have hlog : ((J + 1 : ℕ) : ℝ) ≤ Real.logb 2 (δ * n) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hδn0, Real.rpow_natCast]
      exact h2J
    have hidx : (2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ)) * δ * n < (i : ℝ) + 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      have hP' : (0 : ℝ) < 2 ^ (J + 1) := by positivity
      calc ((2 : ℝ) ^ (J + 1))⁻¹ * δ * n = δ * n / 2 ^ (J + 1) := by ring
        _ < (i : ℝ) + 1 := by
            rw [div_lt_iff₀ hP']
            linarith
    have hupJ := hup (J + 1) hlog i hidx
    rw [mem_sdiff]
    refine ⟨mem_boxRange ?_, not_mem_boxHole ?_⟩
    · have h2 := div_threshold_le (R := (2 : ℝ) ^ ((((J + 1 : ℕ) : ℝ) + 1) / 2))
        (Real.rpow_pos_of_pos (by norm_num) _).le hsδ hT hT2
      rw [two_mul_rpow_half] at h2
      linarith
    · have h := hlow i h1'
      linarith

end

end Tikhomirov.Lattice5
