module

public import Review.NearFair.Analytic.TwoSpareDeterministic

@[expose] public section

/-!
# The two-spare-column bound

The finite probability bound uses ordered deletions, with `n(n-1)` choices
in place of the paper's `choose(n,2)`. This harmless factor of two keeps
the selection and independence arguments explicit.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair

noncomputable section

/-- The finite two-row estimate, before inserting the kernel theorem. -/
theorem prob_incompKernel_le_two_spare {p L δ ν b : ℝ} {m : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL : 1 ≤ L) (hb : 0 ≤ b) :
    prob (bernMat p (Fin (m + 2)) (Fin (m + 1))) (HasIncompressibleKernel δ ν) ≤
      ((m : ℝ) + 2) * ((m : ℝ) + 1) *
        (prob (bernMat p (Fin m) (Fin (m + 1)))
          (Rectangular.BadThreshold p (-1 / 2) L δ ν b) + (L * b ^ (m + 1)) ^ 2) := by
  let Y : (Fin m → Fin (m + 1) → Bool) → Fin (m + 1) → ℝ := selectedIncomp δ ν
  let H : (Fin m → Fin (m + 1) → Bool) → Prop := HasIncompressibleKernel δ ν
  let B : (Fin m → Fin (m + 1) → Bool) → Prop :=
    Rectangular.BadThreshold p (-1 / 2) L δ ν b
  let E : (Fin (m + 2) × Fin (m + 1)) → (Fin (m + 2) → Fin (m + 1) → Bool) → Prop :=
    fun kl A => H (dropTwo kl.1 kl.2 A) ∧ TwoAtoms kl.1 kl.2 Y A
  have hgood : ∀ W, H W → ¬ B W → threshold p (Y W) L ≤ b ^ (m + 1) := by
    intro W hW hB
    have hsel := selectedIncomp_spec hW
    by_contra ht
    exact hB ⟨Y W, hsel.1, (sign_kernel_iff_shift W _).mp hsel.2, lt_of_not_ge ht⟩
  have hpoint (kl : Fin (m + 2) × Fin (m + 1)) :
      prob (bernMat p (Fin (m + 2)) (Fin (m + 1))) (E kl) ≤
        prob (bernMat p (Fin m) (Fin (m + 1))) B + (L * b ^ (m + 1)) ^ 2 := by
    have h := prob_twoAtoms_le hp0 hp1 hL (pow_nonneg hb _) kl.1 kl.2 Y H B hgood
    have hH := (isLaw_bernMat hp0 hp1 (Fin m) (Fin (m + 1))).prob_le_one H
    have hmul := mul_le_mul_of_nonneg_left hH (sq_nonneg (L * b ^ (m + 1)))
    exact h.trans (add_le_add le_rfl (by simpa only [mul_one] using hmul))
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 2)) (Fin (m + 1))
  have hcover : ∀ A, HasIncompressibleKernel δ ν A →
      ∃ kl ∈ (univ : Finset (Fin (m + 2) × Fin (m + 1))), E kl A := by
    intro A hA
    obtain ⟨k, l, hret, hatoms⟩ := incompKernel_selected_twoAtoms A hA
    exact ⟨(k, l), mem_univ _, hret, hatoms⟩
  have hu := (prob_mono hlaw.nonneg hcover).trans (prob_exists_le hlaw.nonneg univ E)
  have hs := hu.trans (sum_le_sum fun kl _ => hpoint kl)
  simpa only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, B] using hs

def HasIncompressibleLeftKernel (δ ν : ℝ) {m n : ℕ} (A : Fin m → Fin n → Bool) : Prop :=
  ∃ x ∈ Incomp m δ ν, x ᵥ* signMatrixRect A = 0

theorem leftKernel_iff_transpose {δ ν : ℝ} {m n : ℕ} (A : Fin m → Fin n → Bool) :
    HasIncompressibleLeftKernel δ ν A ↔
      HasIncompressibleKernel δ ν (transposeEquiv (Fin m) (Fin n) A) := by
  change (∃ x ∈ Incomp m δ ν, x ᵥ* signMatrixRect A = 0) ↔
    ∃ x ∈ Incomp m δ ν, (signMatrixRect A).transpose *ᵥ x = 0
  simp only [mulVec_transpose]

theorem prob_incompLeftKernel_transpose (p δ ν : ℝ) (m n : ℕ) :
    prob (bernMat p (Fin m) (Fin n)) (HasIncompressibleLeftKernel δ ν) =
      prob (bernMat p (Fin n) (Fin m)) (HasIncompressibleKernel δ ν) := by
  rw [prob_congr _ (fun A => leftKernel_iff_transpose A)]
  exact Reduction.prob_comp_equiv (transposeEquiv (Fin m) (Fin n))
    (bernMat_transpose p) (HasIncompressibleKernel δ ν)

/-- **Proposition 5.1.** There are two independent column exposures after
the incompressible normal is selected from the retained matrix. The error
base `ξ` may be chosen after the bias window and threshold constant. -/
theorem two_spare_columns {δ ν η : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1) (hη : 0 < η) :
    ∃ w L : ℝ, 0 < w ∧ w ≤ 1 / 4 ∧ 1 ≤ L ∧ ∀ ξ : ℝ, 0 < ξ →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ m : ℕ, n₀ ≤ m + 1 → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        prob (bernMat p (Fin (m + 1)) (Fin (m + 2))) (HasIncompressibleLeftKernel δ ν) ≤
          ((m : ℝ) + 2) * ((m : ℝ) + 1) *
            (ξ ^ (m + 1) + (L * (1 / 2 + η) ^ (m + 1)) ^ 2) := by
  obtain ⟨w, L, hw, hwcap, hL, hB⟩ := kernel_threshold_symmetric hδ hδ1 hν hν1 hη
  refine ⟨w, L, hw, hwcap, hL, ?_⟩
  intro ξ hξ
  obtain ⟨n₀, hn₀, hB⟩ := hB 1 ξ hξ
  refine ⟨n₀, hn₀, ?_⟩
  intro m hm p hp
  obtain ⟨hplo, hphi⟩ := abs_le.mp hp
  have hp0 : 0 ≤ p := by linarith only [hplo, hwcap]
  have hp1 : p ≤ 1 := by linarith only [hphi, hwcap]
  rw [prob_incompLeftKernel_transpose]
  have h := prob_incompKernel_le_two_spare hp0 hp1 hL
    (by linarith only [hη] : (0 : ℝ) ≤ 1 / 2 + η) (m := m) (δ := δ) (ν := ν)
  have hb := hB (m + 1) m hm (by omega) (by omega) p hp (-1 / 2) (by norm_num) (by norm_num)
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) (by positivity))

/-- A convenient closed exponential form for the first-scale rectangular
argument. It concerns the actual incompressible left-kernel event. -/
theorem two_spare_columns_two_fifths {δ ν : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 4 ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ m : ℕ, n₀ ≤ m + 1 → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        prob (bernMat p (Fin (m + 1)) (Fin (m + 2))) (HasIncompressibleLeftKernel δ ν) ≤
          (2 / 5 : ℝ) ^ (m + 1) := by
  obtain ⟨w, L, hw, hwcap, hL, hB⟩ := two_spare_columns
    hδ hδ1 hν hν1 (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨n₁, hn₁, hB⟩ := hB (1 / 8) (by norm_num)
  obtain ⟨n₂, hP⟩ := Tikhomirov.TheoremA.exists_poly_mul_pow_le
    (a := 25 / 64) (b := 2 / 5) (by norm_num) (by norm_num) (1 + L ^ 2)
  refine ⟨w, hw, hwcap, n₁ + n₂, by omega, ?_⟩
  intro m hm p hp
  have h := hB m (by omega) p hp
  have hbase : (1 / 8 : ℝ) ^ (m + 1) ≤ (25 / 64 : ℝ) ^ (m + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hpow : (L * ((1 / 2 : ℝ) + 1 / 8) ^ (m + 1)) ^ 2 =
      L ^ 2 * (25 / 64 : ℝ) ^ (m + 1) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm (m + 1) 2, pow_mul]
    norm_num
  rw [hpow] at h
  have hterm : (1 / 8 : ℝ) ^ (m + 1) + L ^ 2 * (25 / 64 : ℝ) ^ (m + 1) ≤
      (1 + L ^ 2) * (25 / 64 : ℝ) ^ (m + 1) := by nlinarith only [hbase]
  have hdim : ((m : ℝ) + 2) * ((m : ℝ) + 1) ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  have hb0 : 0 ≤ (1 + L ^ 2) * (25 / 64 : ℝ) ^ (m + 1) := by positivity
  calc _ ≤ ((m : ℝ) + 2) * ((m : ℝ) + 1) *
      ((1 + L ^ 2) * (25 / 64 : ℝ) ^ (m + 1)) :=
        h.trans (mul_le_mul_of_nonneg_left hterm (by positivity))
    _ ≤ ((((m + 1 : ℕ) : ℝ) + 1) ^ 2) *
        ((1 + L ^ 2) * (25 / 64 : ℝ) ^ (m + 1)) := mul_le_mul_of_nonneg_right hdim hb0
    _ = (1 + L ^ 2) * ((((m + 1 : ℕ) : ℝ) + 1) ^ 2) *
        (25 / 64 : ℝ) ^ (m + 1) := by ring
    _ ≤ _ := hP (m + 1) (by omega)

end

end FiniteMath.NearFair.Analytic
