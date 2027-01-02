module

public import Review.NearFair.NearSparse.Hamming
public import Review.NearFair.Coarse
public import Review.NearFair.TwoRows

@[expose] public section

/-! # Conditioning the low-entropy row and pair events -/

namespace NearFair.NearSparse

open Tikhomirov Finset

noncomputable section

theorem prob_splitRow_by_row (p : ℝ) {m n : ℕ} (k : Fin (m + 1))
    (G : (Fin n → Bool) → (Fin m → Fin n → Bool) → Prop) :
    prob (bernMat p (Fin (m + 1)) (Fin n)) (fun A => G (A k) (dropRow k A)) =
      ∑ v, bernVec p (Fin n) v * prob (bernMat p (Fin m) (Fin n)) (G v) := by
  rw [prob_splitRow p k (fun W v => G v W)]
  unfold prob
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro W _
  ring

theorem prob_row_lowEntropy_le {p c : ℝ} {m n : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin (m + 1))
    (S : Finset (Fin n → Bool)) (G : (Fin n → Bool) → (Fin m → Fin n → Bool) → Prop)
    (hG : ∀ v ∈ S, prob (bernMat p (Fin m) (Fin n)) (G v) ≤ c) :
    prob (bernMat p (Fin (m + 1)) (Fin n))
        (fun A => A k ∈ S ∧ G (A k) (dropRow k A)) ≤
      c * prob (bernVec p (Fin n)) (fun v => v ∈ S) := by
  have hpt : ∀ v, prob (bernMat p (Fin m) (Fin n)) (fun W => v ∈ S ∧ G v W) ≤ c * ind (v ∈ S) := by
    intro v
    by_cases hv : v ∈ S
    · simpa only [ind, hv, ite_true, true_and, mul_one] using hG v hv
    · simp [prob, ind, hv]
  rw [prob_splitRow_by_row p k (fun v W => v ∈ S ∧ G v W)]
  unfold prob
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  calc bernVec p (Fin n) v * (∑ W, bernMat p (Fin m) (Fin n) W * ind (v ∈ S ∧ G v W))
      ≤ bernVec p (Fin n) v * (c * ind (v ∈ S)) :=
        mul_le_mul_of_nonneg_left (hpt v) ((isLaw_bernVec hp0 hp1 (Fin n)).nonneg v)
    _ = c * (bernVec p (Fin n) v * ind (v ∈ S)) := by ring

theorem prob_nearConstant_and_le {p c : ℝ} {m n : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 0 ≤ c) (k : Fin (m + 1))
    (G : (Fin n → Bool) → (Fin m → Fin n → Bool) → Prop)
    (hG : ∀ v ∈ nearConstant n, prob (bernMat p (Fin m) (Fin n)) (G v) ≤ c) :
    prob (bernMat p (Fin (m + 1)) (Fin n))
        (fun A => A k ∈ nearConstant n ∧ G (A k) (dropRow k A)) ≤
      2 * c * (((53 : ℝ) / 50) * max p (1 - p)) ^ n := by
  have h := prob_row_lowEntropy_le hp0 hp1 k (nearConstant n) G hG
  have hprob := prob_nearPair_le hp0 hp1 (fun _ : Fin n => true)
  exact h.trans ((mul_le_mul_of_nonneg_left hprob hc0).trans_eq (by ring))

theorem prob_nearPair_and_le {p c : ℝ} {m n : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 0 ≤ c)
    (k : Fin (m + 2)) (l : Fin (m + 1))
    (G : (Fin n → Bool) → (Fin n → Bool) → (Fin m → Fin n → Bool) → Prop)
    (hG : ∀ a b, b ∈ nearPair a → prob (bernMat p (Fin m) (Fin n)) (G a b) ≤ c) :
    prob (bernMat p (Fin (m + 2)) (Fin n))
        (fun A => (dropRow k A) l ∈ nearPair (A k) ∧
          G (A k) ((dropRow k A) l) (dropTwo k l A)) ≤
      2 * c * (((53 : ℝ) / 50) * max p (1 - p)) ^ n := by
  have hpt : ∀ a : Fin n → Bool,
      prob (bernMat p (Fin (m + 1)) (Fin n))
        (fun W => W l ∈ nearPair a ∧ G a (W l) (dropRow l W)) ≤
      2 * c * (((53 : ℝ) / 50) * max p (1 - p)) ^ n := by
    intro a
    have h := prob_row_lowEntropy_le hp0 hp1 l (nearPair a) (G a) (fun b hb => hG a b hb)
    exact h.trans ((mul_le_mul_of_nonneg_left (prob_nearPair_le hp0 hp1 a) hc0).trans_eq (by ring))
  unfold dropTwo
  rw [prob_splitRow_by_row p k (fun a W => W l ∈ nearPair a ∧ G a (W l) (dropRow l W))]
  calc (∑ a, bernVec p (Fin n) a * prob (bernMat p (Fin (m + 1)) (Fin n))
        (fun W => W l ∈ nearPair a ∧ G a (W l) (dropRow l W)))
      ≤ ∑ a, bernVec p (Fin n) a * (2 * c * (((53 : ℝ) / 50) * max p (1 - p)) ^ n) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a)
          ((isLaw_bernVec hp0 hp1 (Fin n)).nonneg a)
    _ = _ := by rw [← sum_mul, (isLaw_bernVec hp0 hp1 (Fin n)).sum_one, one_mul]

end

end NearFair.NearSparse
