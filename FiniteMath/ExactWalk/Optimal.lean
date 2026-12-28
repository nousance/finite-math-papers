module

public import FiniteMath.ExactWalk.RealQuotBlocks
public import FiniteMath.ExactWalk.Counting
public import FiniteMath.ExactWalk.PairEnergy
public import FiniteMath.ExactWalk.ConstantsBridge
public import FiniteMath.ExactWalk.Exchange

@[expose] public section

/-!
# Independent pairs are optimal for sparse signed walks

A change of parity basis forces an almost full second basis in any
candidate for equality or failure. Condition on the affine hit and
compare two independent draws of the visible signs. Counting possible
pairs gives an upper bound on their mean rank increase. Two column
bases of the projected linear equations give a competing lower bound
unless two signs have appreciable correlation. Merging this pair reduces
the number of columns.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I N : Type} [Fintype I] {k r n : ℕ} {p : ℝ}

private lemma column_return (A : Matrix N I ℚ) :
    returnMass p A.col = lazyMass p A := by
  refine sum_congr rfl fun x _ => ?_
  have he : stepSum A.col x = A.mulVec (fun i => (jump (x i) : ℚ)) := by
    funext j
    simp only [stepSum, Finset.sum_apply, zsmul_eq_mul, Matrix.col,
      Matrix.mulVec, dotProduct]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [he]

/-- Restoring both visible blocks by setting all their lazy steps to zero. -/
lemma residual_le (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (A : Matrix N I ℚ) (e : Split I k r n) :
    (1-2*p)^(k+r) * lazyMass p (residual A e) ≤ lazyMass p A := by
  have h := restore_mass hp hle A.col e
  rw [Fintype.card_fin, Fintype.card_fin, column_return] at h
  rw [← column_return (residual A e)]
  exact h

/-- With weak correlations the lower and upper bounds on the mean
rank increment are incompatible. -/
theorem incompatible {J : Type} [Fintype J] {l d t : ℕ}
    (hp : 0 < p) (hle : p ≤ 1 / 32) (hk : 0 < k) (hr : r ≤ k) (hl : l ≤ r)
    (hpow : (1-2*p)^(k+r-l) ≤ (mergeAlpha p)^k)
    (C : Matrix (Fin t) J ℝ) (u v : Fin t ↪ J) (μ : (J → Bit) → ℝ)
    (hcard : Fintype.card J = t + (r+d)) (hC : C.rank = t)
    (hu : goodBasis C u) (hv : goodBasis C v)
    (hdiff : 2*r ≤ (exposed u v).card + 2*d)
    (hn : ∀ x, 0 ≤ μ x) (hone : (∑ x, μ x) = 1)
    (hatom : ∀ x, μ x ≤ loss p k d / 2^(r+d))
    (haff : ∃ z, ∀ x, 0 < μ x → C *ᵥ vec x = z)
    (hmasks : (masks μ).card ≤ 2^(r+l))
    (hc : ∀ i j, i ≠ j → |corr μ i j| ≤ 14 / 100) : False := by
  have hcount := counting_bound C μ _ (loss_pos hp hle k d) hcard hC hn hone hatom haff hmasks
  have henergy := pair_energy C u v μ hu hv hn hone hc
  refine constants_contradiction hp hle hk hr hl hpow ?_ hcount
  have hd : 2 * (r : ℝ) ≤ (exposed u v).card + 2 * (d : ℝ) := by exact_mod_cast hdiff
  linarith only [henergy, hd]

/-- At positive rank any reverse weak comparison forces a correlated pair. -/
theorem large_pair [Fintype N] (hp : 0 < p) (hle : p ≤ 1 / 32) (b : N → ℚ) :
    HasLargePair p b := by
  intro I _ A hk hm hrev
  obtain ⟨a, r, n, e, D, hrel, hr, hE, hF, hD, _⟩ := relative_blocks A
  obtain ⟨s, hs⟩ := signMass_le_bitCount A a hrel b
  have hl := exchange_rank_le a e hF D hD
  have hq : 0 < 1-2*p := by linarith
  have hpow : (1-2*p)^(A.rank+r-parityRank a e) ≤ (mergeAlpha p)^A.rank := by
    have hu := exchange_comparison hp.le hle a e hE hF D hD s
    rw [← lazyMass_eq_return A a hrel] at hu
    exact rank_power_le ((mul_le_mul_of_nonneg_left hs (by positivity)).trans hu) hrev hm
  obtain ⟨t, C, u, v, _, hcard, hC, hu, hv, huv, haff⟩ :=
    law_quotient A b e a rfl hrel hE hF
  have hatom := fun w => atom_le_loss hp hle hr (law_le A b e hp.le hle hm w)
    (residual_le hp.le hle A e) hrev hm
  by_contra! hsmall
  apply incompatible hp hle hk hr hl hpow C u v (law A b e)
    hcard hC hu hv huv (law_nonneg A b e) (law_sum_classical A b e hm)
    hatom haff (card_masks_le hrel hE (law_supported A b e))
  intro i j hij
  rw [law_corr]
  exact hsmall _ _ ((index_inj e).ne hij)

/-- The optimal relative bound in each affine fiber, with no rank cutoff. -/
theorem comparison [Fintype N] (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (A : Matrix N I ℚ) (b : N → ℚ) :
    (2 * (1 - 4*p + 6*p^2)) ^ A.rank * signMass A b ≤ lazyMass p A :=
  exact_of_large_pair hp hle b (fun hp' => large_pair hp' hle b) A

/-- The least valid base, even when small ranks are excluded. -/
theorem sharp (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (k₀ : ℕ) :
    optimal p k₀ = 1 / (2 * (1 - 4*p + 6*p^2)) :=
  optimal_eq_of_large_pair hp hle (fun hp' _ _ b => large_pair hp' hle b) k₀

end LazyWalk.Exact
