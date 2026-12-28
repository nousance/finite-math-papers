module

public import Review.Tikhomirov.TheoremA.Level
public import Review.Tikhomirov.TheoremA.Reduce
public import Review.Tikhomirov.Unconditional
public import Review.Tikhomirov.Rounding.Magic
public import Review.Tikhomirov.Lattice5.Corollary
public import Review.Tikhomirov.Corollary43.Main

@[expose] public section

/-!
# Theorem A from Corollary 4.3

`theoremA_of_anticoncentration`: Theorem A of Tikhomirov's paper
(`Statements.theoremA`, TeX 108-118; proof TeX 1919-2109) from the body of
Corollary 4.3 (`Corollary43.AnticoncentrationAt`) for `δ ∈ (0, 1/2]`. All
other ingredients are proved in this directory: Proposition 3.6
(`compressible_holds`), formula (3.1) (`Reduction/`), Lemma 3.2 (1)
(`tensorization_one_holds`), the norm bound (`Compressible.spectral_event_plain`),
Lemma 5.1 (`thresholdBound_holds`), the vector `Y(p, x, L, s)`
(`Rounding.spvExists_holds`), Corollary 5.5
(`Lattice5.permutationsCorollaryWith_holds`), Lemma 5.6
(`Lattice5.admissibilityOfA_holds`).

`theoremA_of_statement : Statements.anticoncentration → Statements.theoremA`.

## The order in which the constants are chosen

Given `p ∈ (0, 1/2]` and `ε > 0`:

1. `C₃₂` (Lemma 3.2 (1)); `C₅₃ = 20`, `c₅₃ = 1/8`; `C₅₄ = 16`; `12` (norm).
   `G := 2 C₃₂ C₅₃ (1 + C₅₃)(12 + C₅₃)` (`gconst`). Universal.
2. `e := min(ε, p)/2`, the parameter of the dyadic levels (`e ≤ p/2`, `e < ε`).
3. `n₃₆, γ, δ_c, ν` from Proposition 3.6 at `(e, p)`; `δ := min(δ_c, 1/2)`.
4. `K₅₁, L₅₁` from Lemma 5.1 at `(p, δ, ν)`.
5. `n₅₆, K₅₆` from Lemma 5.6 at `(δ, ν)`.
6. `L₄₃` from Corollary 4.3 at `(δ, e/2, p, K₅₆)`: before `M`.
7. `L := max(L₅₁, 48 L₄₃/ν)` (so `6 L₄₃ ≤ c₅₃ L ν`).
8. `M ≥ 1` with `e^M ≥ 4 C₅₄ K₅₆ ν G L`: depends on `L`, hence on `L₄₃`.
9. `n₄₃` from Corollary 4.3 at `M`.
10. `n₆`: `(ν/K₅₁)(n+1)² (1-p+e/2)^n ≤ (1-p+e)^n` for `n ≥ n₆`;
    `n₇`: `B (n+1)² (1-p+e)^n ≤ (1-p+ε)^n` for `n ≥ n₇`, with
    `B = 1 + δ⁻¹(2 + L K₅₁ + 1/(G L K₅₁))`.
11. `n₀ := n₃₆ + n₅₆ + n₄₃ + n₆ + n₇ + ⌈1/δ⌉ + ⌈(2K₅₁/ν)²⌉ + 2`,
    `C := max(L/(δ ν), 1/γ)`.

There is no circularity: `L₄₃` (step 6) does not depend on `M` (step 8); this
is the order of the quantifiers in `AnticoncentrationAt`.
-/

namespace Tikhomirov.TheoremA

open Finset

noncomputable section

/-- **Theorem A at one dimension**, with every constant and every restriction
on the dimension as a hypothesis. The dimension is `n + 1`. `e` is the
parameter of the dyadic levels and `e/2` the parameter with which
Corollary 4.3 (`h43`) is used; `h6` is the restriction on `n` that makes
`N ≤ (1-p+e/2)^{-(n+1)}` at all levels and `h7` the one that absorbs the
polynomial factors. -/
theorem bound_at {Ct C3 c3 C4 p e ε γ δ δc ν K1 K6 L L43 M : ℝ} {n : ℕ} (hCt : 0 < Ct)
    (htens : TensWith Ct) (hC3 : 0 < C3) (hc3 : 0 ≤ c3) (hC4 : 0 < C4)
    (hspv : Statements.spvExists C3 c3)
    (hperm : Statements.permutationsCorollaryWith C3 c3 C4)
    (hn : 1 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (he0 : 0 < e) (hep : e ≤ p) (hγ : 0 < γ)
    (hδ0 : 0 < δ) (hδc : δ ≤ δc) (hδ2 : δ ≤ 1 / 2) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hK1 : 0 < K1) (hK6 : 0 < K6) (hL : 1 ≤ L) (hL43 : 6 * L43 ≤ c3 * L * ν)
    (hM : 4 * (C4 * K6 * ν * gconst Ct C3 * L) ≤ Real.exp M)
    (h36 : ∀ s : ℝ, prob (bernMat p (Fin n) (Fin (n + 1)))
        (fun N => ∃ x ∈ Comp (n + 1) δc ν,
          l2norm ((shiftMat s N).mulVec x) ≤ γ * Real.sqrt ((n + 1 : ℕ) : ℝ))
      ≤ (1 - p + e) ^ (n + 1))
    (h51 : ∀ x ∈ Incomp (n + 1) δ ν, threshold p x L ≤ K1 / Real.sqrt ((n + 1 : ℕ) : ℝ))
    (h56 : ∀ T : ℝ, 0 < T → T ≤ ν / 2 →
      Admissible (⌊ν / T⌋₊ - 1) (n + 1) K6 δ (boxA (n + 1) δ ν T))
    (h43 : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ ((1 - p + e / 2) ^ (n + 1))⁻¹ →
      ∀ A : Fin (n + 1) → Finset ℤ, Admissible N (n + 1) K6 δ A →
        ((setD p L43 (n + 1) N A).card : ℝ)
          ≤ Real.exp (-(M * ((n + 1 : ℕ) : ℝ))) * ((Fintype.piFinset A).card : ℝ))
    (hδn : 1 / ((n + 1 : ℕ) : ℝ) ≤ δ)
    (hT0 : K1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ ν / 2)
    (h6 : ν / K1 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (1 - p + e / 2) ^ (n + 1)
      ≤ (1 - p + e) ^ (n + 1))
    (h7 : (1 + δ⁻¹ * (2 + L * K1 + 1 / (gconst Ct C3 * L * K1)))
        * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (1 - p + e) ^ (n + 1)
      ≤ (1 - p + ε) ^ (n + 1))
    {s t : ℝ} (hs0 : -1 ≤ s) (hs1 : s ≤ 0) (ht : 0 < t)
    (htγ : t ≤ γ * ((n + 1 : ℕ) : ℝ)) :
    prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => smin (shiftMat s M) ≤ t / Real.sqrt ((n + 1 : ℕ) : ℝ))
      ≤ (1 - p + ε) ^ (n + 1) + L / (δ * ν) * t := by
  have hLpos : 0 < L := by linarith
  have hGpos := gconst_pos hCt hC3
  have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hsm1 : 1 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
    (Real.le_sqrt' one_pos).mpr (by rw [one_pow]; exact hm1)
  have hsm0 : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := by linarith
  have hT0pos : 0 < K1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := div_pos hK1 hsm0
  have ha12 : 1 / 2 ≤ 1 - p + e := by linarith
  have ha1 : 1 - p + e ≤ 1 := by linarith
  have ha0 : 0 < 1 - p + e := by linarith
  have ha40 : 0 < 1 - p + e / 2 := by linarith
  have hw1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by linarith
  have hsmw : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 :=
    sqrt_le_add_one (by linarith)
  have hww : ((n + 1 : ℕ) : ℝ) + 1 ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
  -- the last level
  obtain ⟨J, hJm, hJ1, hJ2⟩ := exists_level ha12 ha1 (n + 1)
  -- every level `j ≤ J`
  have hlev : ∀ j ∈ Finset.range (J + 1),
      prob (bernMat p (Fin n) (Fin (n + 1)))
          (LevelEvent p s L δ ν (K1 / Real.sqrt ((n + 1 : ℕ) : ℝ) / 2 ^ j))
        ≤ (1 / 2) ^ (n + 1)
          + (1 / 2) ^ (n + 1)
            / (gconst Ct C3 * L * (K1 / Real.sqrt ((n + 1 : ℕ) : ℝ))) := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hT : 0 < K1 / Real.sqrt ((n + 1 : ℕ) : ℝ) / 2 ^ j :=
      div_pos hT0pos (by positivity)
    have hT2 : K1 / Real.sqrt ((n + 1 : ℕ) : ℝ) / 2 ^ j ≤ ν / 2 :=
      (div_le_self hT0pos.le h2j).trans hT0
    have hadm := h56 _ hT hT2
    obtain ⟨N0, hN0, hN1, -, hNle, -⟩ := Lattice5.floor_facts (ν := ν) hT hT2
    -- `N ≤ (1 - p + e/2)^{-(n+1)}`: Corollary 4.3 applies with `e/2`
    have hNX : (N0 : ℝ) ≤ ((1 - p + e / 2) ^ (n + 1))⁻¹ := by
      refine card_bound_le hν0 hK1 hsm0 hjJ (by linarith) hJ1 (hsmw.trans hww) ?_
      exact mul_inv_le_inv (pow_pos ha0 _) (pow_pos ha40 _) h6
    have hadm' : Admissible N0 (n + 1) K6 δ
        (boxA (n + 1) δ ν (K1 / Real.sqrt ((n + 1 : ℕ) : ℝ) / 2 ^ j)) := by
      rw [← hN0]
      exact hadm
    have hanti := h43 N0 hN1 hNX _ hadm'
    have hlevel := prob_levelEvent_le hCt htens hC3 hc3 hC4.le hspv hperm hn hp0 hp1 hs0 hs1
      hL hδn hδ2 hν0 hν1 hT hT2 hL43 (K := K6) (M := M) hadm (by rw [hN0]; exact hanti)
    rw [hN0] at hlevel
    have hterm := level_term_le (C4 := C4) (K := K6) (ν := ν) (G := gconst Ct C3) (L := L)
      (T := K1 / Real.sqrt ((n + 1 : ℕ) : ℝ) / 2 ^ j)
      (T0 := K1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) (M := M) (N := (N0 : ℝ)) (n := n) (j := j)
      hC4 hK6 hν0 hGpos hLpos hT0pos rfl (hjJ.trans hJm) (Nat.cast_nonneg _) (by linarith) hM
    linarith
  have hmain := prob_smin_le_levels (J := J) hp0 hp1 hδ0 hδc hν0 hγ hL hT0pos.le (h36 s)
    h51 hlev ht htγ
  refine hmain.trans ?_
  have hhm : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 - p + e) ^ (n + 1) :=
    pow_le_pow_left₀ (by norm_num) ha12 _
  have hJw : (J : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
    have h : (J : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hJm
    linarith
  exact assemble hδ0 hLpos hK1 hGpos hν0 (by positivity) hhm hsm1 hsmw hJw (by positivity)
    hJ2.le h7

/-- **Theorem A from Corollary 4.3** (TeX 1919-2109). The hypothesis is the
body of Corollary 4.3 at every `δ ∈ (0, 1/2]`, `ε ∈ (0, 1]`, `p ∈ (0, 1/2]`,
`K ≥ 1`; it is used once, at `(δ, e/2, p, K₅₆)`. -/
theorem theoremA_of_anticoncentration
    (h : ∀ δ ε p K : ℝ, 0 < δ → δ ≤ 1 / 2 → 0 < ε → ε ≤ 1 → 0 < p → p ≤ 1 / 2 → 1 ≤ K →
      Corollary43.AnticoncentrationAt δ ε p K) : Statements.theoremA := by
  intro p ε hp0 hp1 hε
  have hp1' : p ≤ 1 := by linarith
  -- 1. universal constants
  obtain ⟨Ct, hCt, htens⟩ := exists_tensWith
  -- 2. the parameter of the levels
  obtain ⟨e, he0, hep, heε⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ p / 2 ∧ e < ε :=
    ⟨min ε p / 2, half_pos (lt_min hε hp0),
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num),
      lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        (half_lt_self hε)⟩
  -- 3. Proposition 3.6
  obtain ⟨n36, γ, δc, ν, hγ, hδc0, -, hν0, hν1, h36⟩ :=
    compressible_holds e p he0 (by linarith) hp0 hp1
  obtain ⟨δ, hδ0, hδc, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δc ∧ δ ≤ 1 / 2 :=
    ⟨min δc (1 / 2), lt_min hδc0 (by norm_num), min_le_left _ _, min_le_right _ _⟩
  -- 4. Lemma 5.1
  obtain ⟨K1, L1, hK1, hL1, h51⟩ :=
    thresholdBound_holds p δ ν hp0 hp1 hδ0 (by linarith) hν0 hν1.le
  -- 5. Lemma 5.6
  obtain ⟨n56, K6, -, hK6, h56⟩ := Lattice5.admissibilityOfA_holds δ ν hδ0 hδ2 hν0 hν1.le
  -- 6. Corollary 4.3 with `e/2`: the constant `L₄₃`, before `M`
  obtain ⟨L43, -, h43⟩ := h δ (e / 2) p K6 hδ0 hδ2 (half_pos he0) (by linarith) hp0 hp1 hK6
  -- 7. `L`
  obtain ⟨L, hLL1, hLL43⟩ : ∃ L : ℝ, L1 ≤ L ∧ 6 * L43 ≤ 1 / 8 * L * ν := by
    refine ⟨max L1 (48 * L43 / ν), le_max_left _ _, ?_⟩
    have h1 : 48 * L43 / ν ≤ max L1 (48 * L43 / ν) := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hν0.le
    rw [div_mul_cancel₀ _ hν0.ne'] at h2
    linarith
  have hL : 1 ≤ L := hL1.trans hLL1
  -- 8. `M`, after `L`
  obtain ⟨M, hM1, hM⟩ := exists_exp_ge (4 * (16 * K6 * ν * gconst Ct 20 * L))
  -- 9. the threshold of Corollary 4.3 for this `M`
  obtain ⟨n43, -, h43'⟩ := h43 M hM1
  -- 10. the two "for all sufficiently large `n`"
  obtain ⟨n6, hn6⟩ := exists_poly_mul_pow_le (a := 1 - p + e / 2) (b := 1 - p + e)
    (by linarith) (by linarith) (ν / K1)
  obtain ⟨n7, hn7⟩ := exists_poly_mul_pow_le (a := 1 - p + e) (b := 1 - p + ε)
    (by linarith) (by linarith) (1 + δ⁻¹ * (2 + L * K1 + 1 / (gconst Ct 20 * L * K1)))
  -- 11. `n₀` and `C`
  refine ⟨n36 + n56 + n43 + n6 + n7 + ⌈1 / δ⌉₊ + ⌈(2 * K1 / ν) ^ 2⌉₊ + 2,
    max (L / (δ * ν)) (1 / γ), by omega, ?_, ?_⟩
  · exact lt_of_lt_of_le (one_div_pos.mpr hγ) (le_max_right _ _)
  intro n hn s hs0 hs1 t ht
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hlaw := isLaw_bernMat hp0.le hp1' (Fin (k + 1)) (Fin (k + 1))
  have hbpos : 0 ≤ (1 - p + ε) ^ (k + 1) := pow_nonneg (by linarith) _
  have hmpos : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  by_cases htγ : t ≤ γ * ((k + 1 : ℕ) : ℝ)
  · -- the range `t ≤ γ n` of TeX 1933
    have hb := bound_at (ε := ε) hCt htens (by norm_num : (0 : ℝ) < 20)
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (0 : ℝ) < 16)
      Rounding.spvExists_holds (Lattice5.permutationsCorollaryWith_holds 20 (1 / 8)) hk1
      hp0 hp1 he0 (by linarith) hγ hδ0 hδc hδ2 hν0 hν1.le hK1 (by linarith) hL hLL43 hM
      (fun s => h36 (k + 1) (by omega) s)
      (h51 (k + 1) (by omega) L hLL1)
      (h56 (k + 1) (by omega))
      (fun N hN hNle A hA => h43' (k + 1) N (by omega) hN hNle A hA)
      (one_div_cast_le hδ0 (Nat.succ_pos k) (by omega))
      (div_sqrt_le_half hK1 hν0 (by omega))
      (hn6 (k + 1) (by omega))
      (hn7 (k + 1) (by omega))
      hs0 hs1 ht htγ
    exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le))
  · -- `t > γ n`: the bound `C t` exceeds `1`
    rw [not_le] at htγ
    have h1 : (1 : ℝ) ≤ 1 / γ * t := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hγ, one_mul]
      have h3 := mul_le_mul_of_nonneg_left hmpos hγ.le
      linarith
    have h0 := hlaw.prob_le_one (fun M : Fin (k + 1) → Fin (k + 1) → Bool =>
      smin (shiftMat s M) ≤ t / Real.sqrt ((k + 1 : ℕ) : ℝ))
    have h2 : 1 / γ * t ≤ max (L / (δ * ν)) (1 / γ) * t :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le
    linarith

/-- **Theorem A follows from Corollary 4.3** as stated in `Statements.lean`. -/
theorem theoremA_of_statement (h : Statements.anticoncentration) : Statements.theoremA :=
  theoremA_of_anticoncentration fun δ ε p K hδ0 hδ2 hε0 hε1 hp0 hp1 hK =>
    h δ ε p K hδ0 (by linarith) hε0 hε1 hp0 hp1 hK

end

end Tikhomirov.TheoremA
