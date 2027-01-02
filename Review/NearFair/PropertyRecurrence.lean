module

public import Review.NearFair.Analytic.OneRow

@[expose] public section

/-!
# Row deletion with retained circuit exclusions

This finite recurrence carries an arbitrary deterministic property through
a kernel-preserving row deletion. The probability on the right is still the
actual retained-matrix event. It will be used for pair, four-circuit and
six-circuit exclusions; no probability estimate is included among the
property-retention hypotheses.
-/

namespace NearFair

open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic

noncomputable section

def RankDefectWith (d : ℕ) {m n : ℕ}
    (E : (Fin m → Fin n → Bool) → Prop) (W : Fin m → Fin n → Bool) : Prop :=
  (signMatrixRect W).rank + d ≤ m ∧ E W

def RetainedByRedundantRow {m n : ℕ}
    (E : (Fin (m + 1) → Fin n → Bool) → Prop)
    (F : (Fin m → Fin n → Bool) → Prop) : Prop :=
  ∀ W k, E W → (signMatrixRect (dropRow k W)).rank = (signMatrixRect W).rank →
    (∀ x, signMatrixRect (dropRow k W) *ᵥ x = 0 ↔ signMatrixRect W *ᵥ x = 0) →
      F (dropRow k W)

theorem rank_property_selected_row {m n d : ℕ} {δ ν : ℝ}
    (E : (Fin (m + 1) → Fin n → Bool) → Prop)
    (F : (Fin m → Fin n → Bool) → Prop) (hEF : RetainedByRedundantRow E F)
    (W : Fin (m + 1) → Fin n → Bool)
    (hW : RankDefectWith (d + 1) E W) (hinc : HasIncompressibleKernel δ ν W) :
    ∃ k : Fin (m + 1), RankDefectWith d F (dropRow k W) ∧
      HasIncompressibleKernel δ ν (dropRow k W) ∧
        TailSmallBall.signSum (selectedIncomp δ ν (dropRow k W)) (W k) = 0 := by
  obtain ⟨k, hrank, hker⟩ := exists_dropRow_same_kernel W (by have h := hW.1; omega)
  have hF : RankDefectWith d F (dropRow k W) :=
    ⟨by have h := hW.1; omega, hEF W k hW.2 hrank hker⟩
  obtain ⟨x, hx, hxker⟩ := hinc
  have hret : HasIncompressibleKernel δ ν (dropRow k W) := ⟨x, hx, (hker x).mpr hxker⟩
  have hsel := selectedIncomp_spec hret
  exact ⟨k, hF, hret, congrFun ((hker _).mp hsel.2) k⟩

theorem prob_rank_property_incomp_le {p L δ ν b : ℝ} {m n d : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL : 1 ≤ L) (hb : 0 ≤ b)
    (E : (Fin (m + 1) → Fin n → Bool) → Prop)
    (F : (Fin m → Fin n → Bool) → Prop) (hEF : RetainedByRedundantRow E F) :
    prob (bernMat p (Fin (m + 1)) (Fin n))
      (fun W => RankDefectWith (d + 1) E W ∧ HasIncompressibleKernel δ ν W) ≤
        ((m : ℝ) + 1) *
          (prob (bernMat p (Fin m) (Fin n))
            (Rectangular.BadThreshold p (-1 / 2) L δ ν b) +
            L * b ^ n * prob (bernMat p (Fin m) (Fin n)) (RankDefectWith d F)) := by
  let Y : (Fin m → Fin n → Bool) → Fin n → ℝ := selectedIncomp δ ν
  let H := fun W : Fin m → Fin n → Bool => RankDefectWith d F W ∧ HasIncompressibleKernel δ ν W
  let B := Rectangular.BadThreshold p (-1 / 2) L δ ν b (m := m) (n := n)
  let A := fun (k : Fin (m + 1)) (W : Fin (m + 1) → Fin n → Bool) =>
    H (dropRow k W) ∧ TailSmallBall.signSum (Y (dropRow k W)) (W k) = 0
  have hgood : ∀ W, H W → ¬B W → threshold p (Y W) L ≤ b ^ n := by
    intro W hW hB
    have hsel := selectedIncomp_spec hW.2
    by_contra ht
    exact hB ⟨Y W, hsel.1, (sign_kernel_iff_shift W _).mp hsel.2, lt_of_not_ge ht⟩
  have hpoint (k : Fin (m + 1)) :
      prob (bernMat p (Fin (m + 1)) (Fin n)) (A k) ≤
        prob (bernMat p (Fin m) (Fin n)) B +
          L * b ^ n * prob (bernMat p (Fin m) (Fin n)) (RankDefectWith d F) := by
    have h := prob_selected_row_atom_le hp0 hp1 hL (pow_nonneg hb n) k Y H B hgood
    have hmono := prob_mono (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).nonneg
      (fun W (hW : H W) => hW.1)
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono (by positivity)))
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin n)
  have hcover : ∀ W, (RankDefectWith (d + 1) E W ∧ HasIncompressibleKernel δ ν W) →
      ∃ k ∈ (univ : Finset (Fin (m + 1))), A k W := by
    intro W hW
    obtain ⟨k, hk, hi, hatom⟩ := rank_property_selected_row E F hEF W hW.1 hW.2
    exact ⟨k, mem_univ k, ⟨hk, hi⟩, hatom⟩
  have hu := (prob_mono hlaw.nonneg hcover).trans (prob_exists_le hlaw.nonneg univ A)
  have hs := hu.trans (sum_le_sum fun k _ => hpoint k)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, B] using hs

theorem rank_property_incomp_recurrence {δ ν η : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1) (hη : 0 < η) :
    ∃ w L : ℝ, 0 < w ∧ w ≤ 1 / 4 ∧ 1 ≤ L ∧ ∀ j : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n m d : ℕ, N ≤ n → m ≤ n → n - m ≤ j →
        ∀ p : ℝ, |p - 1 / 2| ≤ w →
          ∀ E : (Fin (m + 1) → Fin n → Bool) → Prop,
          ∀ F : (Fin m → Fin n → Bool) → Prop, RetainedByRedundantRow E F →
            prob (bernMat p (Fin (m + 1)) (Fin n))
              (fun W => RankDefectWith (d + 1) E W ∧ HasIncompressibleKernel δ ν W) ≤
                ((m : ℝ) + 1) * (ξ ^ n + L * (1 / 2 + η) ^ n *
                  prob (bernMat p (Fin m) (Fin n)) (RankDefectWith d F)) := by
  obtain ⟨w, L, hw, hwcap, hL, hB⟩ := kernel_threshold_symmetric hδ hδ1 hν hν1 hη
  refine ⟨w, L, hw, hwcap, hL, ?_⟩
  intro j ξ hξ
  obtain ⟨N, hN, hB⟩ := hB j ξ hξ
  refine ⟨N, hN, ?_⟩
  intro n m d hn hmn hdef p hp E F hEF
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have h := prob_rank_property_incomp_le (m := m) (n := n) (d := d) (δ := δ) (ν := ν)
    hp0 hp1 hL (by linarith : (0 : ℝ) ≤ 1 / 2 + η) E F hEF
  have hb := hB n m hn hmn hdef p hp (-1 / 2) (by norm_num) (by norm_num)
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) (by positivity))

end

end NearFair
