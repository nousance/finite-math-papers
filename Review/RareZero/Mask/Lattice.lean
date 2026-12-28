module

public import Review.RareZero.Mask.LatticeCount
public import Review.NearFair.Analytic.Canonical

@[expose] public section

/-!
# Rare-zero Lemma A_Z with all inputs discharged

This endpoint is the lattice-count theorem of §2 of the rare-zero proof.
The constant `L` is independent of both the saving exponent `M` and the
zero density `ρ`. Only the dimension cutoff depends on `M`. The cap on
coordinates is the strengthened cap required by admissible selection.

`zeroWindow ε = ε * exp(-1-(2*log 2)/ε)` is twice the near-fair thinning
window. The real-power lattice cutoff is written as the reciprocal of a
natural power, exactly as in the inherited checked theorem.
-/

namespace RareZero

open Tikhomirov Finset
open FiniteMath.NearFair.Analytic

noncomputable section

open Classical in
/-- **Lemma A_Z.** Uniform lattice anticoncentration for the actual ternary
law on a fixed positive zero-density window. The constant is chosen before
the arbitrary saving exponent and before the entry-law parameter. -/
theorem lattice_count {δ ε ε₁ K : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) (hεsmall : ε < 1 / 12)
    (hεδ : 2 * ε < δ) (hε₁ : 0 < ε₁) (hε₁small : ε₁ < 1 / 2) (hK : 1 ≤ K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ M : ℝ, 1 ≤ M →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n N : ℕ, n₀ ≤ n → 1 ≤ N →
        (N : ℝ) ≤ ((((1 / 2 : ℝ) + ε₁) ^ (1 - 6 * ε)) ^ n)⁻¹ →
        ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ zeroWindow ε →
        ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
        (∀ i : Fin n, ∀ z ∈ A i, (z : ℝ) ≤ (n : ℝ) * N / 2) →
        (((Fintype.piFinset A).filter (fun x : Fin n → ℤ =>
          5 * L / N ≤ ternaryLevy ρ (fun i => (x i : ℝ)) (Real.sqrt n))).card : ℝ) ≤
            Real.exp (-((M * (1 - 6 * ε) - 1) * n)) *
              ((Fintype.piFinset A).card : ℝ) := by
  have hd : 0 < δ - 2 * ε := by linarith only [hεδ]
  have hd1 : δ - 2 * ε ≤ 1 := by linarith only [hδ1, hε]
  obtain ⟨L, hL, hA⟩ := RareZero.lattice_count_selected hd hd1 hε₁
    (show ε₁ ≤ 1 by linarith only [hε₁small]) hK
  refine ⟨L, hL, ?_⟩
  intro M hM
  obtain ⟨m₀, hm₀, hCount⟩ := hA M hM
  let n₀ : ℕ := max (2 * m₀ + 1) (max ⌈2 / ε⌉₊ ⌈1 / (6 * ε ^ 2)⌉₊)
  have hn₀ : 1 ≤ n₀ := (by omega : 1 ≤ 2 * m₀ + 1).trans (le_max_left _ _)
  refine ⟨n₀, hn₀, ?_⟩
  intro n N hn hN hNcap ρ hρ0 hρ A hAd hmax
  have hρ1 : ρ ≤ 1 := hρ.trans ((zeroWindow_le hε).trans (by linarith only [hεsmall]))
  have hnbase : 2 * m₀ + 1 ≤ n := (le_max_left _ _).trans hn
  have hnε : ⌈2 / ε⌉₊ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnε₂ : ⌈1 / (6 * ε ^ 2)⌉₊ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hlarge : 2 ≤ ε * (n : ℝ) := by
    have hc : 2 / ε ≤ (n : ℝ) := (Nat.le_ceil (2 / ε)).trans (by exact_mod_cast hnε)
    have h := (div_le_iff₀ hε).1 hc
    nlinarith only [h]
  have hε₂ : 0 < 6 * ε ^ 2 := by positivity
  have hsize : 1 ≤ 6 * ε ^ 2 * (n : ℝ) := by
    have hc : 1 / (6 * ε ^ 2) ≤ (n : ℝ) :=
      (Nat.le_ceil (1 / (6 * ε ^ 2))).trans (by exact_mod_cast hnε₂)
    have h := (div_le_iff₀ hε₂).1 hc
    nlinarith only [h]
  let r := ⌈ε * n⌉₊
  let b := n - ⌊δ * n⌋₊ - r
  let a := splitCount (δ - 2 * ε) b
  obtain ⟨hr, hfloor, ha, hb, hnear, hle, hhalf⟩ :=
    canonical_counts hδ1 hε hεsmall hεδ.le hlarge hsize
  change n < 2 * (a + b) at hhalf
  have hm : m₀ ≤ a + b := by omega
  let q : ℝ := 1 / 2 + ε₁
  let c : ℝ := q ^ (1 - 6 * ε)
  have hq0 : 0 < q := by dsimp [q]; linarith only [hε₁]
  have hq1 : q ≤ 1 := by dsimp [q]; linarith only [hε₁small]
  have hpowers : q ^ (a + b) ≤ c ^ n := by
    calc q ^ (a + b) = q ^ (((a + b : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
      _ ≤ q ^ ((1 - 6 * ε) * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hnear
      _ = c ^ n := Real.rpow_mul_natCast hq0.le _ n
  have hNcap' : (N : ℝ) ≤ (q ^ (a + b))⁻¹ := hNcap.trans (inv_anti₀ (pow_pos hq0 _) hpowers)
  have hqc : q ≤ c := by
    calc q = q ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ q ^ (1 - 6 * ε) := Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith only [hε])
  have hhalf_c : (1 / 2 : ℝ) ≤ c := (by dsimp [q]; linarith only [hε₁] : (1 / 2 : ℝ) ≤ q).trans hqc
  have hN2 : (N : ℝ) ≤ (2 : ℝ) ^ n := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf_c n
    have hi := inv_anti₀ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n) hpow
    have hi' : (c ^ n)⁻¹ ≤ (2 : ℝ) ^ n := by simpa [inv_pow] using hi
    exact hNcap.trans hi'
  have hc := hCount n N a b r δ ε ρ hm hN hNcap' hN2 hδ.le
    (show δ ≤ 1 by linarith only [hδ1]) hε hr hfloor ha hb hhalf hρ0 hρ1 hρ A hAd hmax
  have hexp : (2 : ℝ) ^ n * Real.exp (-(M * (a + b))) ≤
      Real.exp (-((M * (1 - 6 * ε) - 1) * n)) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      norm_num at h
      exact h
    have h2n : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
      calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2 n
        _ = Real.exp (n : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
    calc (2 : ℝ) ^ n * Real.exp (-(M * (a + b)))
        ≤ Real.exp (n : ℝ) * Real.exp (-(M * (a + b))) :=
          mul_le_mul_of_nonneg_right h2n (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) - M * (a + b)) := by rw [← Real.exp_add]; congr 1
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_left hnear (show 0 ≤ M by linarith only [hM])
        push_cast at h
        nlinarith only [h])
  exact hc.trans (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _))


end

end RareZero
