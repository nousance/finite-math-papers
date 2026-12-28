module

public import FiniteMath.ExactWalk.PairEnergySharp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Review.WalkNextProof.Equal
public import Review.WalkNextProof.OneRow

@[expose] public section

/-!
# A stronger pair from the weaker comparison

Suppose Z ≤ (2α)^k M/c with c = α/q. The estimates of the first pair keep enough room for
a correlation above 1/4. Two small cases need their own argument: one equation on the
visible signs, and rank one with all parity vectors equal.
-/

noncomputable section
namespace FiniteMath.WalkNext

open Finset Matrix
open scoped Classical
open LazyWalk LazyWalk.Exact

variable {I N : Type} [Fintype I] {p : ℝ}

theorem log_facts (hp : 0 < p) (hle : p ≤ 1/32) :
    0 < -Real.log (1 - 2*p) ∧ -Real.log (1 - 2*p) ≤ 1/15 ∧
    Real.log (mergeAlpha p) + 2 * -Real.log (1 - 2*p) ≤ -Real.log (1 - 2*p) / 24 := by
  have hq : 0 < 1 - 2*p := by linarith
  have h1 := Real.log_le_sub_one_of_pos hq
  have h2 : -Real.log (1 - 2*p) ≤ 1/15 := by
    have hi : (1 - 2*p)⁻¹ ≤ 16/15 := by
      rw [← one_div, div_le_iff₀ hq]; linarith
    linarith [Real.one_sub_inv_le_log_of_pos hq]
  refine ⟨by linarith, h2, ?_⟩
  have h3 := Real.log_le_sub_one_of_pos (div_pos (mergeAlpha_pos p) (pow_pos hq 2))
  have h4 : mergeAlpha p / (1 - 2*p)^2 - 1 ≤ p/12 := by
    rw [sub_le_iff_le_add, div_le_iff₀ (pow_pos hq 2)]
    unfold mergeAlpha
    nlinarith [sq_nonneg p, mul_nonneg hp.le (sub_nonneg.mpr hle), mul_pos hp hp]
  rw [Real.log_div (mergeAlpha_pos p).ne' (pow_pos hq 2).ne', Real.log_pow, Nat.cast_ofNat] at h3
  linarith

/-- The two logarithmic consequences of the weaker reverse comparison. -/
theorem weak_logs [Fintype N] (hp : 0 < p) (hle : p ≤ 1/32) (A : Matrix N I ℚ) (b : N → ℚ)
    {r n : ℕ} (a : I → Fin A.rank → ℤ) (e : Split I A.rank r n) (D : Fin n → Fin r → Bit)
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (hr : r ≤ A.rank) (hE : LinearIndependent Bit (left e (residue 2 ∘ a)))
    (hF : LinearIndependent Bit (middle e (residue 2 ∘ a)))
    (hD : ∀ i, bitSum (middle e (residue 2 ∘ a)) (D i) = right e (residue 2 ∘ a) i)
    (hk : 0 < A.rank) (hm : 0 < signMass A b)
    (hrev : mergeAlpha p / (1 - 2*p) * lazyMass p A ≤ (2 * mergeAlpha p)^A.rank * signMass A b) :
    (A.rank:ℝ) - r + parityRank a e ≤ 1 + ((A.rank:ℝ) - 1) / 24 ∧
    ∃ S : ℝ, 0 < S ∧ (∀ w, law A b e w ≤ S / 2^(r + (residual A e).rank)) ∧
      Real.log S ≤ 1/15 + ((A.rank:ℝ) - 1) / 360 + 2 * (residual A e).rank / 15 := by
  have hq : 0 < 1 - 2*p := by linarith
  have ha := mergeAlpha_pos p
  let c := mergeAlpha p / (1 - 2*p)
  have hc : 0 < c := div_pos ha hq
  have hrev : c * lazyMass p A ≤ (2 * mergeAlpha p)^A.rank * signMass A b := hrev
  obtain ⟨hβ, hβ2, hlam⟩ := log_facts hp hle
  have hlogc : Real.log c = Real.log (mergeAlpha p) - Real.log (1 - 2*p) :=
    Real.log_div ha.ne' hq.ne'
  have hl := exchange_rank_le a e hF D hD
  have hk1 : (1:ℝ) ≤ A.rank := by exact_mod_cast hk
  constructor
  · obtain ⟨s, hs⟩ := signMass_le_bitCount A a hrel b
    have hu := exchange_comparison hp.le hle a e hE hF D hD s
    rw [← lazyMass_eq_return A a hrel] at hu
    have hu := (mul_le_mul_of_nonneg_left hs (by positivity :
      0 ≤ (1 - 2*p)^(A.rank + r - parityRank a e) * 2^A.rank)).trans hu
    have hpow := (mul_le_mul_of_nonneg_left hu hc.le).trans hrev
    have hpow : c * (1 - 2*p)^(A.rank + r - parityRank a e) ≤ (mergeAlpha p)^A.rank := by
      rw [mul_pow] at hpow
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2^A.rank * signMass A b)
      linarith
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow, Real.log_pow, hlogc,
      Nat.cast_sub (hl.trans (Nat.le_add_left r A.rank)), Nat.cast_add] at hlog
    refine le_of_mul_le_mul_right ?_ hβ
    have := mul_le_mul_of_nonneg_left hlam (sub_nonneg.mpr hk1)
    linarith
  · have hrev' : lazyMass p A ≤ (2 * mergeAlpha p)^A.rank * (signMass A b / c) := by
      rw [← mul_div_assoc, le_div_iff₀ hc, mul_comm]; exact hrev
    have hl0 := loss_pos hp hle A.rank (residual A e).rank
    refine ⟨loss p A.rank (residual A e).rank / c, div_pos hl0 hc, fun w => ?_, ?_⟩
    · have h := atom_le_loss (u := c * law A b e w) hp hle hr (by
        have := mul_le_mul_of_nonneg_left (law_le A b e hp.le hle hm w) hc.le
        refine this.trans (le_of_eq ?_)
        field_simp) (residual_le hp.le hle A e) hrev' (div_pos hm hc)
      rw [div_right_comm, le_div_iff₀ hc, mul_comm]
      exact h
    · rw [Real.log_div hl0.ne' hc.ne', hlogc, loss,
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_div ha.ne' (by positivity), Real.log_pow]
      push_cast
      have h1 := mul_le_mul_of_nonneg_left hlam (sub_nonneg.mpr hk1)
      have h2 := mul_le_mul_of_nonneg_left hβ2 (sub_nonneg.mpr hk1)
      have h3 := mul_le_mul_of_nonneg_left hβ2 (Nat.cast_nonneg (α := ℝ) (residual A e).rank)
      linarith

/-- All cases except rank one with equal parity vectors. -/
theorem main_cases [Fintype N] (hp : 0 < p) (hle : p ≤ 1/32) (A : Matrix N I ℚ) (b : N → ℚ)
    {r n : ℕ} (a : I → Fin A.rank → ℤ) (e : Split I A.rank r n) (D : Fin n → Fin r → Bit)
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (hr : r ≤ A.rank) (hE : LinearIndependent Bit (left e (residue 2 ∘ a)))
    (hF : LinearIndependent Bit (middle e (residue 2 ∘ a)))
    (hD : ∀ i, bitSum (middle e (residue 2 ∘ a)) (D i) = right e (residue 2 ∘ a) i)
    (hk : 0 < A.rank) (hm : 0 < signMass A b)
    (hrev : mergeAlpha p / (1 - 2*p) * lazyMass p A ≤ (2 * mergeAlpha p)^A.rank * signMass A b)
    (hsmall : ∀ i j, i ≠ j → |condPair A b i j| ≤ 1/4) :
    A.rank = 1 ∧ r = parityRank a e := by
  obtain ⟨h1, S, hS, hatom, hlogS⟩ := weak_logs hp hle A b a e D hrel hr hE hF hD hk hm hrev
  have hl := exchange_rank_le a e hF D hD
  have hd := parityRank_le_residual_rank hrel e
  obtain ⟨t, C, x, y, ht, hcard, hC, hx, hy, hxy, haff⟩ := law_quotient A b e a rfl hrel hE hF
  have hnn := law_nonneg A b e
  have hsum := law_sum_classical A b e hm
  have hcount := counting_bound C (law A b e) S hS hcard hC hnn
    hsum hatom haff (card_masks_le hrel hE (law_supported A b e))
  have hcorr : ∀ i j, i ≠ j → |corr (law A b e) i j| ≤ 1/4 := fun i j hij => by
    rw [law_corr]; exact hsmall _ _ ((index_inj e).ne hij)
  have henergy := pair_energy_sharp C x y (law A b e) hx hy hnn hsum (ρ := 1/4) (by norm_num)
    (by norm_num) hcorr
  obtain ⟨κ, henergy', hcount', hrow⟩ : ∃ κ : ℝ,
      (1 - (1/4:ℝ)^2) * ((exposed x y).card : ℝ) / 4 ≤ κ ∧
      Real.log 2 * κ + ((r + (residual A e).rank : ℕ) : ℝ) * Real.log 2 ≤
        2 * Real.log S + ((r + parityRank a e : ℕ) : ℝ) * Real.log 2 ∧
      (t = 1 → 2 ≤ (exposed x y).card → 5/8 ≤ κ) := by
    refine ⟨_, henergy, hcount, fun ht1 hex => ?_⟩
    subst ht1
    exact one_row C x y _ hx hy hex hnn hsum haff hcorr
  have hκ : 0 ≤ κ := le_trans (by positivity) henergy'
  clear hcount henergy
  generalize parityRank a e = l at *
  generalize (residual A e).rank = d at *
  generalize A.rank = k at *
  generalize (exposed x y).card = E at *
  have hlog2 : (2:ℝ)/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2' : (0.69314:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hxyR : 2 * (r:ℝ) ≤ E + 2 * d := by exact_mod_cast hxy
  have hdR : (l:ℝ) ≤ d := by exact_mod_cast hd
  have hlR : (l:ℝ) ≤ r := by exact_mod_cast hl
  have hrR : (r:ℝ) ≤ k := by exact_mod_cast hr
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  push_cast at hcount'
  have hE' : 15/32 * ((r:ℝ) - d) ≤ κ := by linarith only [henergy', hxyR]
  have hy' : 0 ≤ κ + (d - l) := by linarith
  have hc2 : Real.log 2 * (κ + (d - l)) ≤ 2 * Real.log S := by linarith only [hcount']
  have hup : κ + (d - l) ≤ 3 * Real.log S := by
    have := mul_le_mul_of_nonneg_right hlog2 hy'
    linarith
  have hk2 : k < 3 := by
    by_contra! h
    have : (3:ℝ) ≤ k := by exact_mod_cast h
    linarith
  have hd0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
  rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
  · refine ⟨rfl, ?_⟩
    by_contra hne
    have hr1 : r = 1 := by omega
    have hl0 : l = 0 := by omega
    subst hr1; subst hl0
    have hdz : d = 0 := by
      by_contra hdz
      have : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hdz
      push_cast at *
      linarith
    subst hdz
    have := hrow (by omega) (by omega)
    push_cast at *
    linarith
  · exfalso
    push_cast at h1 hlogS
    have hl1 : l < r := by
      by_contra! h
      have : (r:ℝ) ≤ l := by exact_mod_cast h
      linarith
    have hl1R : (l:ℝ) + 1 ≤ r := by exact_mod_cast hl1
    have hd2 : d ≤ 2 := by omega
    have hl2 : l ≤ 1 := by omega
    interval_cases l
    · push_cast at *
      rcases Nat.eq_zero_or_pos d with rfl | hdp
      · push_cast at *; linarith
      · have : (1:ℝ) ≤ d := by exact_mod_cast hdp
        linarith
    · have hr2 : r = 2 := by omega
      subst hr2
      interval_cases d
      · have := hrow (by omega) (by omega)
        push_cast at *
        linarith
      · push_cast at *
        have : Real.log 2 ≤ 2 * Real.log S := by nlinarith
        linarith

end FiniteMath.WalkNext
