module

public import Review.NearFair.Analytic.CircuitPairUnion

@[expose] public section

namespace NearFair
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

abbrev CircuitChoice (r m : ℕ) := (Fin r ↪ Fin m) × (Fin r → Bool)

def HasCircuitPair (r s : ℕ) {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  ∃ a : Fin r ↪ Fin m, ∃ b : Fin s ↪ Fin m, ∃ σ : Fin r → Bool, ∃ τ : Fin s → Bool,
    selectedSet a ≠ selectedSet b ∧ BalancedCircuitOn a σ W ∧ BalancedCircuitOn b τ W

theorem circuitChoice_card_le (r m : ℕ) :
    (Fintype.card (CircuitChoice r m) : ℝ) ≤ (2 * (m : ℝ)) ^ r := by
  have hn : Fintype.card (Fin r ↪ Fin m) ≤ m ^ r := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective (fun e : Fin r ↪ Fin m => (e : Fin r → Fin m))
        Function.Embedding.coe_injective
  have hr : (Fintype.card (Fin r ↪ Fin m) : ℝ) ≤ (m : ℝ) ^ r := by exact_mod_cast hn
  simp only [CircuitChoice, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
  calc _ ≤ (m : ℝ) ^ r * 2 ^ r := mul_le_mul_of_nonneg_right hr (by positivity)
       _ = _ := by ring

theorem hasCircuitPair_four_iff {m n : ℕ} (W : Fin m → Fin n → Bool) :
    HasCircuitPair 4 4 W ↔ HasTwoFourCircuits W := Iff.rfl

theorem prob_circuitPair_union {r s m n : ℕ} {p b : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hb : 0 ≤ b)
    (Q : (Fin m → Fin n → Bool) → Prop)
    (hpoint : ∀ (a : Fin r ↪ Fin m) (c : Fin s ↪ Fin m)
      (σ : Fin r → Bool) (τ : Fin s → Bool), selectedSet a ≠ selectedSet c →
      prob (bernMat p (Fin m) (Fin n))
        (fun W => Q W ∧ BalancedCircuitOn a σ W ∧ BalancedCircuitOn c τ W) ≤ b ^ n) :
    prob (bernMat p (Fin m) (Fin n)) (fun W => Q W ∧ HasCircuitPair r s W) ≤
      (2 * (m : ℝ)) ^ (r + s) * b ^ n := by
  let L := CircuitChoice r m × CircuitChoice s m
  let E : L → (Fin m → Fin n → Bool) → Prop := fun l W =>
    selectedSet l.1.1 ≠ selectedSet l.2.1 ∧
      Q W ∧ BalancedCircuitOn l.1.1 l.1.2 W ∧ BalancedCircuitOn l.2.1 l.2.2 W
  have hlaw := isLaw_bernMat hp0 hp1 (Fin m) (Fin n)
  have hbound (l : L) : prob (bernMat p (Fin m) (Fin n)) (E l) ≤ b ^ n := by
    by_cases hab : selectedSet l.1.1 = selectedSet l.2.1
    · have he : E l = fun _ => False := by
        funext W
        apply propext
        simp only [E, hab, ne_eq, not_true_eq_false, false_and]
      rw [he]
      simp only [prob, ind, ite_false, mul_zero, sum_const_zero]
      exact pow_nonneg hb _
    · exact (prob_mono hlaw.nonneg (fun W (hW : E l W) => hW.2)).trans
        (hpoint l.1.1 l.2.1 l.1.2 l.2.2 hab)
  have hcover (W : Fin m → Fin n → Bool) (hW : Q W ∧ HasCircuitPair r s W) :
      ∃ l ∈ (univ : Finset L), E l W := by
    obtain ⟨a, c, σ, τ, hac, ha, hc⟩ := hW.2
    exact ⟨((a, σ), (c, τ)), mem_univ _, hac, hW.1, ha, hc⟩
  have hu := (prob_mono hlaw.nonneg hcover).trans
    ((prob_exists_le hlaw.nonneg univ E).trans (sum_le_sum fun l _ => hbound l))
  have hsum : (∑ _l : L, b ^ n) =
      (Fintype.card (CircuitChoice r m) : ℝ) * Fintype.card (CircuitChoice s m) * b ^ n := by
    simp only [L, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  rw [hsum] at hu
  have hc := mul_le_mul (circuitChoice_card_le r m) (circuitChoice_card_le s m)
    (Nat.cast_nonneg _) (by positivity)
  rw [← pow_add] at hc
  exact hu.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hb n))

end
end NearFair
