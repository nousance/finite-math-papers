module

public import Review.RareZero.Net

@[expose] public section

/-! # Probability of one dyadic level for the actual ternary law -/

namespace RareZero

open Finset Tikhomirov Tikhomirov.TheoremA

noncomputable section

def tensorBase (K : ℝ) : ℝ := 120 * Real.exp 1 * K

theorem tensorBase_pos {K : ℝ} (hK : 0 < K) : 0 < tensorBase K := by
  unfold tensorBase
  positivity

theorem prob_goodPair_le {ρ κ B : ℝ} {m n : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hn : 1 ≤ n) (hn4 : n ≤ 4 * m)
    (hκ : 0 < κ) (hB : 1 ≤ B) (σ : Equiv.Perm (Fin n)) (y : Fin n → ℤ) :
    prob (ternaryMat ρ m n) (GoodPair ρ κ (B * n) σ y) ≤
      (6 * Real.exp 1 * B * κ * Real.sqrt n) ^ m := by
  by_cases hsmall : SmallBall ρ κ (zvec σ y)
  · have ht := FiniteMath.RareZero.row_tensorization
      (isLaw_ternaryVec hρ0 hρ1 (Fin n)) (ternarySum (zvec σ y)) hn hn4 hB hκ hsmall
    have hm : prob (ternaryMat ρ m n) (GoodPair ρ κ (B * n) σ y) ≤
        prob (ternaryMat ρ m n)
          (fun M => l2norm ((ternaryRealMat M).mulVec (zvec σ y)) ≤ B * n) :=
      prob_mono (isLaw_ternaryMat hρ0 hρ1 m n).nonneg (fun M hM => hM.2)
    exact hm.trans ht
  · rw [Tikhomirov.Rounding.prob_eq_zero _ (fun M hM => hsmall hM.1)]
    positivity

/-- Every probability input is proved; the cardinality premise concerns
the explicitly defined lattice net and is supplied by Lemma A_Z. -/
theorem prob_levelEvent_le {ρ L δ ν T L₄ K M Knorm : ℝ} {m n : ℕ}
    (hn : 2 ≤ n) (hn4 : n ≤ 4 * m) (hKnorm : 1 ≤ Knorm)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L)
    (hδn : 1 / (n : ℝ) ≤ δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν)
    (hT : 0 < T) (hT2 : T ≤ ν / 2)
    (hL₄ : 6 * L₄ ≤ (1 / 8 : ℝ) * L * ν)
    (hadm : Admissible (⌊ν / T⌋₊ - 1) n K δ (boxA n δ ν T))
    (hanti : ((netD ρ L₄ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T)).card : ℝ) ≤
      Real.exp (-(M * n)) * ((Fintype.piFinset (boxA n δ ν T)).card : ℝ)) :
    prob (ternaryMat ρ m n) (LevelEvent ρ L δ ν T) ≤
      (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(Knorm ^ 2 * n / 16)) +
        16 ^ n * (Real.exp (-(M * n)) * (K * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n) *
          (tensorBase Knorm * L * T) ^ m := by
  classical
  let Perms := Lattice5.sortPerms n
  let D := netD ρ L₄ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T)
  have hlaw := isLaw_ternaryMat hρ0 hρ1 m n
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hcard : (Perms.card : ℝ) ≤ (16 : ℝ) ^ n := by
    exact_mod_cast Lattice5.card_sortPerms_le n
  have hspec := ternary_spectral_bad_le hρ0 hρ1 (show 0 ≤ Knorm by linarith) m n
  have hsub : ∀ A : Fin m → Fin n → Option Bool, LevelEvent ρ L δ ν T A →
      (¬ ∀ z, l2norm ((ternaryRealMat A).mulVec z) ≤ Knorm * Real.sqrt n * l2norm z) ∨
      ∃ σ ∈ Perms, ∃ y ∈ D, GoodPair ρ (20 * L * T / Real.sqrt n) (Knorm * n) σ y A := by
    intro A hA
    by_cases hnorm : ∀ z, l2norm ((ternaryRealMat A).mulVec z) ≤ Knorm * Real.sqrt n * l2norm z
    · exact Or.inr (exists_goodPair hn hρ0 hρ1 hL hδn hδ1 hν hT hT2
        (by linarith) hL₄ A hnorm hA)
    · exact Or.inl hnorm
  have h1 := (prob_mono hlaw.nonneg hsub).trans (prob_or_le hlaw.nonneg _ _)
  have hκ : 0 < 20 * L * T / Real.sqrt (n : ℝ) := by positivity
  have he : 6 * Real.exp 1 * Knorm * (20 * L * T / Real.sqrt (n : ℝ)) * Real.sqrt n =
      tensorBase Knorm * L * T := by unfold tensorBase; field_simp; ring
  have hpair (σ : Equiv.Perm (Fin n)) (y : Fin n → ℤ) :
      prob (ternaryMat ρ m n)
        (GoodPair ρ (20 * L * T / Real.sqrt n) (Knorm * n) σ y) ≤
          (tensorBase Knorm * L * T) ^ m := by
    have h := prob_goodPair_le hρ0 hρ1 (by omega) hn4 hκ hKnorm σ y
    rwa [he] at h
  have h3 : prob (ternaryMat ρ m n)
      (fun A => ∃ σ ∈ Perms, ∃ y ∈ D,
        GoodPair ρ (20 * L * T / Real.sqrt n) (Knorm * n) σ y A) ≤
      ∑ _σ ∈ Perms, ∑ _y ∈ D, (tensorBase Knorm * L * T) ^ m :=
    (prob_exists_le hlaw.nonneg Perms (fun σ A => ∃ y ∈ D,
      GoodPair ρ (20 * L * T / Real.sqrt n) (Knorm * n) σ y A)).trans
      (sum_le_sum (fun σ _ =>
        (prob_exists_le hlaw.nonneg D (fun y A =>
          GoodPair ρ (20 * L * T / Real.sqrt n) (Knorm * n) σ y A)).trans
            (sum_le_sum (fun y _ => hpair σ y))))
  have hbox : ((Fintype.piFinset (boxA n δ ν T)).card : ℝ) ≤
      (K * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact hadm.card_le
  have hD : (D.card : ℝ) ≤ Real.exp (-(M * n)) * (K * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n :=
    hanti.trans (mul_le_mul_of_nonneg_left hbox (Real.exp_pos _).le)
  have hsum : (∑ _σ ∈ Perms, ∑ _y ∈ D, (tensorBase Knorm * L * T) ^ m) =
      (Perms.card : ℝ) * ((D.card : ℝ) * (tensorBase Knorm * L * T) ^ m) := by
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hbase : 0 ≤ tensorBase Knorm * L * T := by
    exact mul_nonneg (mul_nonneg (tensorBase_pos (by linarith)).le (by linarith)) hT.le
  have hfinal : (Perms.card : ℝ) * ((D.card : ℝ) * (tensorBase Knorm * L * T) ^ m) ≤
      (16 : ℝ) ^ n * (Real.exp (-(M * n)) * (K * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n) *
        (tensorBase Knorm * L * T) ^ m := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hcard hD (Nat.cast_nonneg _) (by positivity)) (pow_nonneg hbase m)
  rw [hsum] at h3
  linarith

end
end RareZero
