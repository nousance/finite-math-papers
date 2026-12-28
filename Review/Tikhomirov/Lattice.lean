module

public import Review.Tikhomirov.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The block index in the definition of `𝒜(n, δ, ν, T)`

`boxA` (TeX 1862-1884) uses `blockIndex δ n i = ⌊log₂(δ n / i)⌋ + 1` for the
integer `j` of TeX 1869. `blockIndex_spec` checks that this is the `j` of the
paper: for a 1-based index `1 ≤ i ≤ δ n`, with `j = blockIndex δ n i`,
`2^{-j} δ n < i ≤ 2^{-j+1} δ n`, written without negative exponents as
`δ n < 2^j i` and `2^{j-1} i ≤ δ n`; and `j ≥ 1`.
-/

namespace Tikhomirov

noncomputable section

theorem one_le_blockIndex (δ : ℝ) (n i : ℕ) : 1 ≤ blockIndex δ n i :=
  Nat.le_add_left 1 _

theorem blockIndex_spec {δ : ℝ} {n i : ℕ} (hi : 0 < i) (hle : (i : ℝ) ≤ δ * n) :
    δ * n < (2 : ℝ) ^ blockIndex δ n i * i ∧
      (2 : ℝ) ^ (blockIndex δ n i - 1) * i ≤ δ * n := by
  have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  unfold blockIndex
  rw [Nat.add_sub_cancel]
  set u := δ * n / i with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hipos]; linarith
  have hupos : 0 < u := by linarith
  have hlog : 0 ≤ Real.logb 2 u := Real.logb_nonneg (by norm_num) hu1
  have h1 : ((⌊Real.logb 2 u⌋₊ : ℕ) : ℝ) ≤ Real.logb 2 u := Nat.floor_le hlog
  have h2 : Real.logb 2 u < ((⌊Real.logb 2 u⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  have h3 : (2 : ℝ) ^ ⌊Real.logb 2 u⌋₊ ≤ u := by
    rw [← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le (by norm_num) hupos).mp h1
  have h4 : u < (2 : ℝ) ^ (⌊Real.logb 2 u⌋₊ + 1) := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_lt_iff_lt_rpow (by norm_num) hupos).mp h2
  exact ⟨(div_lt_iff₀ hipos).mp h4, (le_div_iff₀ hipos).mp h3⟩

end

end Tikhomirov
