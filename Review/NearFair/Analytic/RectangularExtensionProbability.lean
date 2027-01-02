module

public import Review.NearFair.Analytic.RectangularExtension
public import Review.NearFair.Analytic.CircuitPairNormalForm

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair
open scoped Classical

noncomputable section

def NewCircuit {m n : ℕ} (k : Fin (m + 1)) (r : ℕ)
    (W : Fin (m + 1) → Fin n → Bool) : Prop :=
  ∃ b : Fin r ↪ Fin (m + 1), ∃ σ : Fin r → Bool,
    k ∈ selectedSet b ∧ BalancedCircuitOn b σ W

theorem prob_newCircuit_and_le {m n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (k : Fin (m + 1)) (r : ℕ) (H : (Fin m → Fin n → Bool) → Prop) :
    prob (bernMat p (Fin (m + 1)) (Fin n))
      (fun W => H (dropRow k W) ∧ NewCircuit k r W) ≤
      (2 * ((m : ℝ) + 1)) ^ r * h ^ n * prob (bernMat p (Fin m) (Fin n)) H := by
  let L := (Fin r ↪ Fin (m + 1)) × (Fin r → Bool)
  let E : L → (Fin (m + 1) → Fin n → Bool) → Prop :=
    fun l W => H (dropRow k W) ∧ k ∈ selectedSet l.1 ∧ BalancedCircuitOn l.1 l.2 W
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin n)
  have hpoint (l : L) : prob (bernMat p (Fin (m + 1)) (Fin n)) (E l) ≤
      h ^ n * prob (bernMat p (Fin m) (Fin n)) H := by
    by_cases hk : k ∈ selectedSet l.1
    · obtain ⟨i, _, hi⟩ := mem_map.mp hk
      have ha : embeddedRelation l.1 (fun j => copySign (l.2 j)) k ≠ 0 := by
        rw [← hi, embeddedRelation_apply]
        exact copySign_ne_zero _
      have hm := prob_mono hlaw.nonneg
        (fun W (hW : E l W) => (show H (dropRow k W) ∧
          embeddedRelation l.1 (fun i => copySign (l.2 i)) ᵥ* signMatrixRect W = 0 from
          ⟨hW.1, (balancedCircuitOn_iff_vecMul l.1 l.2 W).mp hW.2.2⟩))
      exact hm.trans (prob_relation_dropRow_and_le hp0 hp1 hh hp hpc _ k ha H)
    · have hz : prob (bernMat p (Fin (m + 1)) (Fin n)) (E l) ≤ 0 := by
        have hm := prob_mono hlaw.nonneg (fun W (hW : E l W) => hk hW.2.1)
        simpa only [prob, ind, ite_false, mul_zero, sum_const_zero] using hm
      exact hz.trans (mul_nonneg (pow_nonneg hh _) ((isLaw_bernMat hp0 hp1 _ _).prob_nonneg H))
  have hcover : ∀ W, H (dropRow k W) ∧ NewCircuit k r W → ∃ l ∈ (univ : Finset L), E l W := by
    rintro W ⟨hW, b, σ, hk, hc⟩
    exact ⟨(b, σ), mem_univ _, hW, hk, hc⟩
  have hu := (prob_mono hlaw.nonneg hcover).trans (prob_exists_le hlaw.nonneg univ E)
  have hs := hu.trans (sum_le_sum fun l _ => hpoint l)
  have hcard : Fintype.card (Fin r ↪ Fin (m + 1)) ≤ (m + 1) ^ r := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective (fun e : Fin r ↪ Fin (m + 1) => (e : Fin r → Fin (m + 1)))
        Function.Embedding.coe_injective
  have hcardR : (Fintype.card L : ℝ) ≤ (2 * ((m : ℝ) + 1)) ^ r := by
    have hc : Fintype.card L ≤ (2 * (m + 1)) ^ r := by
      change Fintype.card ((Fin r ↪ Fin (m + 1)) × (Fin r → Bool)) ≤ _
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, mul_pow]
      nlinarith only [Nat.mul_le_mul_right (2 ^ r) hcard]
    exact_mod_cast hc
  simp only [sum_const, card_univ, nsmul_eq_mul] at hs
  exact hs.trans (by
    calc _ ≤ (2 * ((m : ℝ) + 1)) ^ r *
        (h ^ n * prob (bernMat p (Fin m) (Fin n)) H) :=
          mul_le_mul_of_nonneg_right hcardR
            (mul_nonneg (pow_nonneg hh _) ((isLaw_bernMat hp0 hp1 _ _).prob_nonneg H))
      _ = _ := by ring)

/-- Appending a row preserves dependence. Any new excluded relation must
use that row; conditioning on the retained matrix costs its full atom bound. -/
theorem row_extension_finite {m n : ℕ} (hn : 0 < n) (K : Finset ℕ) {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    prob (bernMat p (Fin m) (Fin n)) (RankDefectWith 1 (NoShortRows K)) ≤
      prob (bernMat p (Fin (m + 1)) (Fin n)) (RankDefectWith 1 (NoShortRows K)) +
        (∑ r ∈ insert 2 K, (2 * ((m : ℝ) + 1)) ^ r) * h ^ n *
          prob (bernMat p (Fin m) (Fin n)) (RankDefectWith 1 (NoShortRows K)) := by
  let k : Fin (m + 1) := Fin.last m
  let H : (Fin m → Fin n → Bool) → Prop := RankDefectWith 1 (NoShortRows K)
  let Hplus : (Fin (m + 1) → Fin n → Bool) → Prop := RankDefectWith 1 (NoShortRows K)
  let Q := insert 2 K
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin n)
  have hcover : ∀ W, H (dropRow k W) → Hplus W ∨
      ∃ r ∈ Q, H (dropRow k W) ∧ NewCircuit k r W := by
    intro W hW
    by_cases hnew : NoShortRows K W
    · exact Or.inl ⟨rank_defect_dropRow_lift W k hW.1, hnew⟩
    · have hbad : ¬∀ r ∈ Q, ¬HasBalancedCircuit r W :=
        fun hall => hnew ((noShortRows_iff_circuits hn K W).mpr hall)
      push Not at hbad
      obtain ⟨r, hr, b, σ, hc⟩ := hbad
      have hpivot : k ∈ selectedSet b := by
        by_contra hnone
        have havoid : ∀ i, b i ≠ k := fun i hi => hnone (hi ▸ mem_selectedSet b i)
        exact ((noShortRows_iff_circuits hn K (dropRow k W)).mp hW.2 r hr)
          (balancedCircuit_dropRow_of_avoids k b σ havoid W hc)
      exact Or.inr ⟨r, hr, hW, b, σ, hpivot, hc⟩
  have hbad := (prob_exists_le hlaw.nonneg Q
    (fun r W => H (dropRow k W) ∧ NewCircuit k r W)).trans
    (sum_le_sum fun r _ => prob_newCircuit_and_le hp0 hp1 hh hp hpc k r H)
  have hbad' : prob (bernMat p (Fin (m + 1)) (Fin n))
      (fun W => ∃ r ∈ Q, H (dropRow k W) ∧ NewCircuit k r W) ≤
        (∑ r ∈ Q, (2 * ((m : ℝ) + 1)) ^ r) * h ^ n *
          prob (bernMat p (Fin m) (Fin n)) H := by
    simpa only [← sum_mul] using hbad
  have hmain := (prob_mono hlaw.nonneg hcover).trans
    ((prob_or_le hlaw.nonneg Hplus _).trans (add_le_add le_rfl hbad'))
  rw [prob_dropRow p k H] at hmain
  exact hmain

end

end FiniteMath.NearFair.Analytic
