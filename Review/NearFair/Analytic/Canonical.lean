module

public import Review.NearFair.Analytic.LatticeCount

@[expose] public section

/-!
# Canonical integer budgets for Lemma A

The floor/ceiling bookkeeping is proved explicitly. In particular the
integer budgets of `lattice_count_selected` are consequences, not extra
assumptions, for the choices made in the near-fair argument.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Finset

noncomputable section

theorem canonical_counts {δ ε : ℝ} {n : ℕ}
    (hδ : δ ≤ 1 / 2) (hε : 0 < ε) (hεsmall : ε < 1 / 12)
    (hεδ : 2 * ε ≤ δ) (hlarge : 2 ≤ ε * n) (hsize : 1 ≤ 6 * ε ^ 2 * n) :
    let r := ⌈ε * n⌉₊
    let b := n - ⌊δ * n⌋₊ - r
    let a := splitCount (δ - 2 * ε) b
    ε * (n : ℝ) ≤ r ∧
      ⌊(δ - 2 * ε) * (a + b)⌋₊ = a ∧
      a + r ≤ ⌊δ * n⌋₊ ∧ b + r ≤ n - ⌊δ * n⌋₊ ∧
      (1 - 6 * ε) * n ≤ ((a + b : ℕ) : ℝ) ∧ a + b ≤ n ∧ n < 2 * (a + b) := by
  let r := ⌈ε * n⌉₊
  let D := ⌊δ * n⌋₊
  let b := n - D - r
  let a := splitCount (δ - 2 * ε) b
  change ε * (n : ℝ) ≤ r ∧ ⌊(δ - 2 * ε) * ((a : ℝ) + b)⌋₊ = a ∧
    a + r ≤ D ∧ b + r ≤ n - D ∧
    (1 - 6 * ε) * n ≤ ((a + b : ℕ) : ℝ) ∧ a + b ≤ n ∧ n < 2 * (a + b)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hn : (0 : ℝ) < n := by nlinarith only [hlarge, hε, hn0]
  have hδ0 : 0 ≤ δ := by linarith only [hεδ, hε]
  have hδn : 0 ≤ δ * n := mul_nonneg hδ0 hn0
  have hεn : 0 ≤ ε * n := mul_nonneg hε.le hn0
  have hDlo : (D : ℝ) ≤ δ * n := Nat.floor_le hδn
  have hDhi : δ * n < (D : ℝ) + 1 := Nat.lt_floor_add_one _
  have hRlo : ε * n ≤ (r : ℝ) := Nat.le_ceil _
  have hRhi : (r : ℝ) < ε * n + 1 := Nat.ceil_lt_add_one hεn
  have hεbound : ε * n < (n : ℝ) / 12 := by
    have h := mul_lt_mul_of_pos_right hεsmall hn
    nlinarith only [h]
  have hn24 : (24 : ℝ) < n := by linarith only [hεbound, hlarge]
  have hδbound : δ * n ≤ (n : ℝ) / 2 := by
    have h := mul_le_mul_of_nonneg_right hδ hn0
    nlinarith only [h]
  have hDRreal : ((D : ℝ) + r) ≤ n := by linarith only [hDlo, hRhi, hεbound, hδbound, hn24]
  have hDR : D + r ≤ n := by exact_mod_cast hDRreal
  have hbeq : b + D + r = n := by dsimp [b]; omega
  have hbeqR : (b : ℝ) + D + r = n := by exact_mod_cast hbeq
  have hblo : (1 - δ - ε) * n - 1 ≤ (b : ℝ) := by nlinarith only [hDlo, hRhi, hbeqR]
  have hbhi : (b : ℝ) ≤ (1 - δ - ε) * n + 1 := by nlinarith only [hDhi, hRlo, hbeqR]
  have hd0 : 0 ≤ δ - 2 * ε := by linarith only [hεδ]
  have hd1 : δ - 2 * ε < 1 := by linarith only [hδ, hε]
  have hbcap : (b : ℝ) ≤ (1 - (δ - 2 * ε)) * n := by nlinarith only [hbhi, hlarge]
  have hdim : a + b ≤ n := restrictedDim_le hd0 hd1 hbcap
  have hfix : ⌊(δ - 2 * ε) * ((a : ℝ) + b)⌋₊ = a := by
    simpa only [restrictedDim, Nat.cast_add] using splitCount_fixed hd0 hd1 b
  have hafloor : (a : ℝ) ≤ (δ - 2 * ε) * ((a : ℝ) + b) := by
    have h := Nat.floor_le (mul_nonneg hd0 (add_nonneg
      (Nat.cast_nonneg a : (0 : ℝ) ≤ a) (Nat.cast_nonneg b)))
    simpa only [hfix] using h
  have hdimR : (a : ℝ) + b ≤ n := by exact_mod_cast hdim
  have hacap : (a : ℝ) ≤ (δ - 2 * ε) * n :=
    hafloor.trans (mul_le_mul_of_nonneg_left hdimR hd0)
  have hasplit : a + r ≤ D := by
    apply (Nat.le_floor_iff hδn).2
    push_cast
    nlinarith only [hacap, hRhi, hlarge]
  have hbinterval : b + r ≤ n - D := by omega
  have hnear : (1 - 6 * ε) * n ≤ ((a + b : ℕ) : ℝ) :=
    restrictedDim_near_full hδ hε hεδ hsize hblo
  have hhalf : n < 2 * (a + b) :=
    restrictedDim_more_than_half hδ hε hεsmall hεδ hsize hblo
  exact ⟨hRlo, hfix, hasplit, hbinterval, hnear, hdim, hhalf⟩

end

end FiniteMath.NearFair.Analytic
