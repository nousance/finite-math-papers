module

public import Review.NearFair.NearSparse.Cover

@[expose] public section

/-!
# Proposition 5.3: the closed nearly-two-sparse bound

The probability is for actual pairless sign rows with an actual unit left
kernel vector whose tail off at most two coordinates is small. The fixed-span
input is the proved `exists_fixed_span_bound`, not a hypothesis. The output
base `0.34` equals `2⁻¹ * 0.68` in the note.
-/

namespace NearFair.NearSparse

open Tikhomirov Finset Matrix Compressible TailSmallBall

noncomputable section

theorem entropy_times_coarse_le {p C : ℝ} (hp0 : (99 : ℝ) / 200 ≤ p)
    (hp1 : p ≤ (101 : ℝ) / 200) (hC : 0 ≤ C) (n : ℕ) :
    2 * (C * ((63 : ℝ) / 100) ^ n) * (((53 : ℝ) / 50) * max p (1 - p)) ^ n ≤
      2 * C * ((17 : ℝ) / 50) ^ n := by
  have hh : max p (1 - p) ≤ (101 : ℝ) / 200 := max_le hp1 (by linarith)
  have hh0 : 0 ≤ max p (1 - p) := le_trans (by linarith : (0 : ℝ) ≤ p) (le_max_left _ _)
  have hb : (63 : ℝ) / 100 * ((53 : ℝ) / 50 * max p (1 - p)) ≤ (17 : ℝ) / 50 := by
    nlinarith
  calc 2 * (C * ((63 : ℝ) / 100) ^ n) * (((53 : ℝ) / 50) * max p (1 - p)) ^ n
      = 2 * C * ((63 : ℝ) / 100 * ((53 : ℝ) / 50 * max p (1 - p))) ^ n := by simp only [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb n) (by positivity)

theorem prob_exists_finite_le {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (E : ι → Ω → Prop) (c : ℝ)
    (hE : ∀ i, prob μ (E i) ≤ c) :
    prob μ (fun ω => ∃ i, E i ω) ≤ (Fintype.card ι : ℝ) * c := by
  classical
  have h := (prob_exists_le hμ (univ : Finset ι) E).trans
    (sum_le_sum fun i _ => hE i)
  simpa only [mem_univ, true_and, sum_const, card_univ, nsmul_eq_mul] using h

/-- Closed near-sparse bound for `n-1` rows and `n≥4`. The choice of window
and the constant precedes all matrix dimensions and all allowed `K, κ`. -/
theorem exists_near_sparse_bound :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ m : ℕ, ∀ p K κ : ℝ, 1 / 2 - w ≤ p → p ≤ 1 / 2 → 64 ≤ K → κ ≤ 1 / (200 * K) →
        prob (bernMat p (Fin (m + 3)) (Fin (m + 4)))
          (fun W => Pairless W ∧ NearlyTwoSparseKernel κ W) ≤
        C * ((m : ℝ) + 4) ^ 2 * ((17 : ℝ) / 50) ^ (m + 4) := by
  obtain ⟨w, hw, hw200, hspan⟩ := exists_fixed_span_bound
  obtain ⟨C, hC, hspan⟩ := hspan 4
  refine ⟨w, 1 + 4 * C, hw, hw200, by positivity, ?_⟩
  intro m p K κ hp0 hp1 hK hκ
  have hplo : (99 : ℝ) / 200 ≤ p := by linarith
  have hphi : p ≤ (101 : ℝ) / 200 := by linarith
  have hp0' : 0 ≤ p := by linarith
  have hp1' : p ≤ 1 := by linarith
  let μ := bernMat p (Fin (m + 3)) (Fin (m + 4))
  have hlaw := isLaw_bernMat hp0' hp1' (Fin (m + 3)) (Fin (m + 4))
  let B : ℝ := 2 * C * ((17 : ℝ) / 50) ^ (m + 4)
  have hrow : ∀ k : Fin (m + 3), prob μ (RowEvent k) ≤ B := by
    intro k
    have hg : ∀ v ∈ nearConstant (m + 4),
        prob (bernMat p (Fin (m + 2)) (Fin (m + 4)))
          (fun W => AugmentedRelation (signMatrixRect W) (fixedOne v)) ≤
            C * ((63 : ℝ) / 100) ^ (m + 4) := by
      intro v _
      exact hspan (m + 4) (m + 1) 1 (by omega) (by omega) p hp0 hp1
        (fixedOne v) (fixedOne_independent (by omega) v)
    have h := prob_nearConstant_and_le hp0' hp1' (by positivity) k
      (fun v W => AugmentedRelation (signMatrixRect W) (fixedOne v)) hg
    exact h.trans (entropy_times_coarse_le hplo hphi hC.le (m + 4))
  have hpair : ∀ k : Fin (m + 3), ∀ l : Fin (m + 2), prob μ (PairEvent k l) ≤ B := by
    intro k l
    let G := fun a b (W : Fin (m + 1) → Fin (m + 4) → Bool) =>
      LinearIndependent ℝ (fixedPair a b) ∧ AugmentedRelation (signMatrixRect W) (fixedPair a b)
    have hg : ∀ a b, b ∈ nearPair a →
        prob (bernMat p (Fin (m + 1)) (Fin (m + 4))) (G a b) ≤
          C * ((63 : ℝ) / 100) ^ (m + 4) := by
      intro a b _
      by_cases hi : LinearIndependent ℝ (fixedPair a b)
      · have h := hspan (m + 4) m 2 (by omega) (by omega) p hp0 hp1 (fixedPair a b) hi
        simpa only [G, hi, true_and] using h
      · have he : prob (bernMat p (Fin (m + 1)) (Fin (m + 4))) (G a b) = 0 := by
          simp [G, hi, prob, ind]
        rw [he]
        positivity
    have h := prob_nearPair_and_le hp0' hp1' (by positivity) k l G hg
    exact h.trans (entropy_times_coarse_le hplo hphi hC.le (m + 4))
  have hnorm : prob μ (fun W => ¬CenteredNormEvent p K (fun j i => W i j)) ≤
      (1 / 4 : ℝ) ^ (m + 4) := by
    have he : prob μ (fun W => ¬CenteredNormEvent p K (fun j i => W i j)) =
        prob (bernMat p (Fin (m + 4)) (Fin (m + 3))) (fun V => ¬CenteredNormEvent p K V) :=
      Reduction.prob_comp_equiv (transposeEquiv (Fin (m + 3)) (Fin (m + 4)))
        (bernMat_transpose p) (fun V => ¬CenteredNormEvent p K V)
    rw [he]
    exact centeredNorm_failure_le_quarter_of_ge hp0' hp1' hK (m + 4) (m + 3) (by omega)
  have hcover : ∀ W : Fin (m + 3) → Fin (m + 4) → Bool,
      (Pairless W ∧ NearlyTwoSparseKernel κ W) →
        ¬CenteredNormEvent p K (fun j i => W i j) ∨
          ((∃ k : Fin (m + 3), RowEvent k W) ∨
            ∃ k : Fin (m + 3), ∃ l : Fin (m + 2), PairEvent k l W) := by
    intro W hW
    by_cases hnorm : CenteredNormEvent p K (fun j i => W i j)
    · exact Or.inr (near_sparse_cover (by linarith) hκ (by omega) W hW.1 hW.2 hnorm)
    · exact Or.inl hnorm
  have hrowU := prob_exists_finite_le μ hlaw.nonneg RowEvent B hrow
  have hpairU := prob_exists_finite_le μ hlaw.nonneg
    (fun k W => ∃ l : Fin (m + 2), PairEvent k l W) (((m : ℝ) + 2) * B)
    (fun k => by
      have h := prob_exists_finite_le μ hlaw.nonneg (PairEvent k) B (hpair k)
      simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
      convert h using 1
      ring)
  norm_num only [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hrowU hpairU
  have hu := (prob_mono hlaw.nonneg hcover).trans (prob_or_le hlaw.nonneg _ _)
  have hv := prob_or_le hlaw.nonneg
    (fun W => ∃ k : Fin (m + 3), RowEvent k W)
    (fun W => ∃ k : Fin (m + 3), ∃ l : Fin (m + 2), PairEvent k l W)
  have hprob : prob μ (fun W => Pairless W ∧ NearlyTwoSparseKernel κ W) ≤
      (1 / 4 : ℝ) ^ (m + 4) + ((m : ℝ) + 3) * B + ((m : ℝ) + 3) * (((m : ℝ) + 2) * B) := by
    nlinarith
  have hpow : (1 / 4 : ℝ) ^ (m + 4) ≤ ((17 : ℝ) / 50) ^ (m + 4) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht : 0 ≤ ((17 : ℝ) / 50) ^ (m + 4) := by positivity
  have hn2 : (1 : ℝ) ≤ ((m : ℝ) + 4) ^ 2 := by nlinarith
  have hr : (m : ℝ) + 3 ≤ ((m : ℝ) + 4) ^ 2 := by nlinarith
  have hrr : ((m : ℝ) + 3) * ((m : ℝ) + 2) ≤ ((m : ℝ) + 4) ^ 2 := by nlinarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hq := mul_le_mul_of_nonneg_right hn2 ht
  have hr' := mul_le_mul_of_nonneg_right hr hB
  have hrr' := mul_le_mul_of_nonneg_right hrr hB
  dsimp [B] at hprob hr' hrr'
  dsimp [μ] at hprob
  nlinarith

end

end NearFair.NearSparse
