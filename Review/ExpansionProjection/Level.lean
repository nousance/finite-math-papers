module

public import Review.ExpansionProjection.Cover

@[expose] public section

namespace RareZero.Projection

open Tikhomirov Tikhomirov.Compressible Tikhomirov.TheoremA Finset

noncomputable section

/-! # One dyadic level with a fixed subspace as target -/

theorem projected_level_le {ρ L δ ν T L₄ K M Knorm : ℝ} {m n : ℕ}
    (hn : 2 ≤ n) (hn4 : n ≤ 4 * m) (hKnorm : 1 ≤ Knorm)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L)
    (hδn : 1 / (n : ℝ) ≤ δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν)
    (hT : 0 < T) (hT2 : T ≤ ν / 2)
    (hL₄ : 6 * L₄ ≤ (1 / 8 : ℝ) * L * ν)
    (hadm : Admissible (⌊ν / T⌋₊ - 1) n K δ (boxA n δ ν T))
    {r : ℕ} (V : Target m) (hr : Module.finrank ℝ V ≤ r)
    (hbaseT : (1 / 2 : ℝ) ^ n ≤ T)
    (hanti : ((netD ρ L₄ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T)).card : ℝ) ≤
      Real.exp (-(M * n)) * ((Fintype.piFinset (boxA n δ ν T)).card : ℝ)) :
    prob (ternaryMat ρ m n) (ProjectedLevel V ρ L δ ν T) ≤
      (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(Knorm ^ 2 * n / 16)) +
        16 ^ n * (Real.exp (-(M * n)) * (K * 4 ^ r * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n) *
          (tensorBase Knorm * L * T) ^ m := by
  classical
  let Perms := Lattice5.sortPerms n
  let D := netD ρ L₄ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T)
  have hlaw := isLaw_ternaryMat hρ0 hρ1 m n
  have hcard : (Perms.card : ℝ) ≤ (16 : ℝ) ^ n := by
    exact_mod_cast Lattice5.card_sortPerms_le n
  have hspec := ternary_spectral_bad_le hρ0 hρ1 (show 0 ≤ Knorm by linarith) m n
  obtain ⟨Z, hZ, hnet⟩ := target_net (by omega : 1 ≤ n) hKnorm V hr
  let C := tensorBase Knorm * L * T
  let test (σ : Equiv.Perm (Fin n)) (y : Fin n → ℤ) (z : EuclideanSpace ℝ (Fin m)) :=
    Cell ρ (L * T / Real.sqrt n) Knorm (zvec σ y) z
  have hsub : ∀ A : Fin m → Fin n → Option Bool, ProjectedLevel V ρ L δ ν T A →
      (¬ ∀ z, l2norm ((ternaryRealMat A).mulVec z) ≤ Knorm * Real.sqrt n * l2norm z) ∨
      ∃ σ ∈ Perms, ∃ y ∈ D, ∃ z ∈ Z, test σ y z A := by
    intro A hA
    by_cases hnorm : ∀ z, l2norm ((ternaryRealMat A).mulVec z) ≤ Knorm * Real.sqrt n * l2norm z
    · exact Or.inr (exists_cell hn hρ0 hρ1 hL hδn hδ1 hν hT hT2
        (by linarith) hL₄ V Z hnet hbaseT A hnorm hA)
    · exact Or.inl hnorm
  have h1 := (prob_mono hlaw.nonneg hsub).trans (prob_or_le hlaw.nonneg _ _)
  have h3 : prob (ternaryMat ρ m n)
      (fun A => ∃ σ ∈ Perms, ∃ y ∈ D, ∃ z ∈ Z, test σ y z A) ≤
      ∑ _σ ∈ Perms, ∑ _y ∈ D, ∑ _z ∈ Z, C ^ m := by
    refine (prob_exists_le hlaw.nonneg Perms
      (fun σ A => ∃ y ∈ D, ∃ z ∈ Z, test σ y z A)).trans ?_
    refine sum_le_sum fun σ _ => (prob_exists_le hlaw.nonneg D
      (fun y A => ∃ z ∈ Z, test σ y z A)).trans ?_
    refine sum_le_sum fun y _ => (prob_exists_le hlaw.nonneg Z (test σ y)).trans ?_
    exact sum_le_sum fun z _ => prob_cell_le hρ0 hρ1 (by omega) hn4 hKnorm hL hT (zvec σ y) z
  have hbox : ((Fintype.piFinset (boxA n δ ν T)).card : ℝ) ≤
      (K * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact hadm.card_le
  have hD : (D.card : ℝ) ≤ Real.exp (-(M * n)) * (K * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n :=
    hanti.trans (mul_le_mul_of_nonneg_left hbox (Real.exp_pos _).le)
  have hDZ : (D.card : ℝ) * Z.card ≤
      Real.exp (-(M * n)) * (K * 4 ^ r * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n := by
    refine (mul_le_mul hD hZ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hD)).trans_eq ?_
    rw [mul_assoc, ← mul_pow]
    ring
  have hsum : (∑ _σ ∈ Perms, ∑ _y ∈ D, ∑ _z ∈ Z, C ^ m) =
      (Perms.card : ℝ) * ((D.card : ℝ) * Z.card) * C ^ m := by
    rw [sum_const, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hsum] at h3
  have hC : 0 ≤ C := by
    unfold C tensorBase
    positivity
  exact h1.trans (add_le_add hspec (h3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hcard hDZ (by positivity) (by positivity)) (pow_nonneg hC m))))

end

end RareZero.Projection
