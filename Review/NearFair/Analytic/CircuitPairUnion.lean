module

public import Review.NearFair.Analytic.CircuitPairProbability

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov Matrix
open _root_.NearFair
open scoped Classical

noncomputable section

abbrev FourCircuitChoice (m : ℕ) := (Fin 4 ↪ Fin m) × (Fin 4 → Bool)

def HasTwoFourCircuits {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  ∃ a b : Fin 4 ↪ Fin m, ∃ σ τ : Fin 4 → Bool,
    selectedSet a ≠ selectedSet b ∧ BalancedCircuitOn a σ W ∧ BalancedCircuitOn b τ W

theorem fourCircuitChoice_card_le (m : ℕ) :
    (Fintype.card (FourCircuitChoice m) : ℝ) ≤ (2 * (m : ℝ)) ^ 4 := by
  have hn : Fintype.card (Fin 4 ↪ Fin m) ≤ m ^ 4 := by
    have hc := Fintype.card_le_of_injective
      (fun e : Fin 4 ↪ Fin m => (e : Fin 4 → Fin m))
      (fun a b h => Function.Embedding.ext (fun i => congrFun h i))
    simpa only [Fintype.card_fun, Fintype.card_fin] using hc
  have hr : (Fintype.card (Fin 4 ↪ Fin m) : ℝ) ≤ (m : ℝ) ^ 4 := by exact_mod_cast hn
  simp only [FourCircuitChoice, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  nlinarith only [mul_le_mul_of_nonneg_right hr (by norm_num : (0 : ℝ) ≤ 16)]

theorem two_circuits_pairless_union {m n : ℕ} (hm : 8 ≤ m) {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h) :
    prob (bernMat p (Fin m) (Fin n))
      (fun W => NoProportionalRows (signMatrixRect W) ∧ HasTwoFourCircuits W) ≤
      (2 * (m : ℝ)) ^ 8 * (((5 / 32 : ℝ) * (2 * h) ^ 8) ^ n) := by
  let L := FourCircuitChoice m × FourCircuitChoice m
  let E : L → (Fin m → Fin n → Bool) → Prop := fun l W =>
    selectedSet l.1.1 ≠ selectedSet l.2.1 ∧
      BalancedCircuitOn l.1.1 l.1.2 W ∧ BalancedCircuitOn l.2.1 l.2.2 W ∧
        NoProportionalRows (signMatrixRect W)
  let q := (5 / 32 : ℝ) * (2 * h) ^ 8
  have hlaw := isLaw_bernMat hp0 hp1 (Fin m) (Fin n)
  have hpoint (l : L) : prob (bernMat p (Fin m) (Fin n)) (E l) ≤ q ^ n := by
    by_cases hab : selectedSet l.1.1 = selectedSet l.2.1
    · have he : E l = fun _ => False := by
        funext W
        apply propext
        simp only [E, hab, ne_eq, not_true_eq_false, false_and]
      rw [he]
      simp only [prob, ind, ite_false, mul_zero, sum_const_zero]
      dsimp [q]
      positivity
    · exact (prob_mono hlaw.nonneg (fun W (hW : E l W) => hW.2)).trans
        (two_circuits_pairless_probability hm hp0 hp1 hph hqh l.1.1 l.2.1 l.1.2 l.2.2 hab)
  have hcover (W : Fin m → Fin n → Bool)
      (hW : NoProportionalRows (signMatrixRect W) ∧ HasTwoFourCircuits W) :
      ∃ l ∈ (univ : Finset L), E l W := by
    obtain ⟨a, b, σ, τ, hab, ha, hb⟩ := hW.2
    exact ⟨((a, σ), (b, τ)), mem_univ _, hab, ha, hb, hW.1⟩
  have hu := (prob_mono hlaw.nonneg hcover).trans
    ((prob_exists_le hlaw.nonneg univ E).trans (sum_le_sum fun l _ => hpoint l))
  have hsum : (∑ _l : L, q ^ n) = (Fintype.card (FourCircuitChoice m) : ℝ) ^ 2 * q ^ n := by
    simp only [L, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, pow_two]
  rw [hsum] at hu
  have hc := pow_le_pow_left₀ (Nat.cast_nonneg _) (fourCircuitChoice_card_le m) 2
  have hc' : (Fintype.card (FourCircuitChoice m) : ℝ) ^ 2 ≤ (2 * (m : ℝ)) ^ 8 := by
    simpa only [← pow_mul] using hc
  exact hu.trans (mul_le_mul_of_nonneg_right hc' (by dsimp [q]; positivity))

theorem two_circuits_pairless_union_seventeen {m n : ℕ} (hm : 8 ≤ m) {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h)
    (hh : h ≤ 101 / 200) :
    prob (bernMat p (Fin m) (Fin n))
      (fun W => NoProportionalRows (signMatrixRect W) ∧ HasTwoFourCircuits W) ≤
      (2 * (m : ℝ)) ^ 8 * (17 / 100 : ℝ) ^ n := by
  have hh0 : 0 ≤ h := hp0.trans hph
  have hpow := pow_le_pow_left₀ (mul_nonneg (by norm_num) hh0)
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)) 8
  have hq : (5 / 32 : ℝ) * (2 * h) ^ 8 ≤ 17 / 100 := by
    have h := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 5 / 32)
    norm_num at h
    linarith only [h]
  exact (two_circuits_pairless_union hm hp0 hp1 hph hqh).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq n) (by positivity))

end

end FiniteMath.NearFair.Analytic
