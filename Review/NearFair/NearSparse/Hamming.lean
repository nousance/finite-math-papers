module

public import Review.NearFair.Compressible.Main
public import Review.NearFair.Conditioning

@[expose] public section

/-!
# The low-entropy sign families in Proposition 5.3

The fixed Hamming ball has radius `n/100`. A direct product-weight argument
bounds its cardinality by `1.06^n`; no asymptotic entropy estimate is assumed.
The union with the ball about the opposite vector therefore has at most
`2 * 1.06^n` members, uniformly in its center.
-/

namespace NearFair.NearSparse

open Finset Tikhomirov

noncomputable section

def mismatch {n : ℕ} (c v : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun i => v i ≠ c i

def hammingBall {n : ℕ} (c : Fin n → Bool) : Finset (Fin n → Bool) :=
  univ.filter fun v => ((mismatch c v).card : ℝ) ≤ (n : ℝ) / 100

def opposite {n : ℕ} (c : Fin n → Bool) : Fin n → Bool := fun i => !(c i)

def nearPair {n : ℕ} (c : Fin n → Bool) : Finset (Fin n → Bool) :=
  hammingBall c ∪ hammingBall (opposite c)

def nearConstant (n : ℕ) : Finset (Fin n → Bool) := nearPair (fun _ : Fin n => true)

theorem hamming_weight_eq {n : ℕ} (c v : Fin n → Bool) :
    piW (fun i b => if b ≠ c i then (1 / 64 : ℝ) else 1) v =
      (1 / 64 : ℝ) ^ (mismatch c v).card := by
  simp [piW, prod_ite, mismatch]

theorem hamming_weight_sum {n : ℕ} (c : Fin n → Bool) :
    ∑ v : Fin n → Bool, piW (fun i b => if b ≠ c i then (1 / 64 : ℝ) else 1) v =
      ((65 : ℝ) / 64) ^ n := by
  rw [sum_piW]
  have hpoint : ∀ i : Fin n, (∑ b : Bool, if b ≠ c i then (1 / 64 : ℝ) else 1) = 65 / 64 := by
    intro i
    cases h : c i <;> norm_num [Fintype.sum_bool, h]
  simp_rw [hpoint]
  simp only [prod_const, card_univ, Fintype.card_fin]

theorem hamming_rate_le : (64 : ℝ) ^ (1 / 100 : ℝ) * (65 / 64) ≤ (53 : ℝ) / 50 := by
  apply le_of_pow_le_pow_left₀ (by decide : (100 : ℕ) ≠ 0) (by norm_num)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num)]
  norm_num

theorem hammingBall_card_le {n : ℕ} (c : Fin n → Bool) :
    ((hammingBall c).card : ℝ) ≤ ((53 : ℝ) / 50) ^ n := by
  classical
  let w : (Fin n → Bool) → ℝ := piW (fun i b => if b ≠ c i then (1 / 64 : ℝ) else 1)
  let q : ℝ := ((64 : ℝ) ^ (1 / 100 : ℝ)) ^ n
  have hw : ∀ v, 0 ≤ w v := fun v => piW_nonneg (fun i b => by split_ifs <;> norm_num) v
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpoint : ∀ v ∈ hammingBall c, (1 : ℝ) ≤ q * w v := by
    intro v hv
    have hd : ((mismatch c v).card : ℝ) ≤ (n : ℝ) / 100 := (mem_filter.mp hv).2
    have hp : (64 : ℝ) ^ (mismatch c v).card ≤ q := by
      dsimp [q]
      rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith
    have hprod : (64 : ℝ) ^ (mismatch c v).card * w v = 1 := by
      dsimp [w]
      rw [hamming_weight_eq, ← mul_pow]
      norm_num
    rw [← hprod]
    exact mul_le_mul_of_nonneg_right hp (hw v)
  calc ((hammingBall c).card : ℝ) = ∑ _v ∈ hammingBall c, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ hammingBall c, q * w v := sum_le_sum hpoint
    _ ≤ ∑ v : Fin n → Bool, q * w v := sum_le_univ_sum_of_nonneg (fun _ => mul_nonneg hq (hw _))
    _ = q * ((65 : ℝ) / 64) ^ n := by
      rw [← mul_sum]
      congr 1
      exact hamming_weight_sum c
    _ = ((64 : ℝ) ^ (1 / 100 : ℝ) * (65 / 64)) ^ n := by rw [mul_pow]
    _ ≤ ((53 : ℝ) / 50) ^ n := pow_le_pow_left₀ (by positivity) hamming_rate_le n

theorem nearPair_card_le {n : ℕ} (c : Fin n → Bool) :
    ((nearPair c).card : ℝ) ≤ 2 * ((53 : ℝ) / 50) ^ n := by
  have h : ((nearPair c).card : ℝ) ≤ ((hammingBall c).card : ℝ) +
      ((hammingBall (opposite c)).card : ℝ) := by
    exact_mod_cast card_union_le (hammingBall c) (hammingBall (opposite c))
  have h1 := hammingBall_card_le c
  have h2 := hammingBall_card_le (opposite c)
  exact h.trans (by linarith)

theorem nearConstant_card_le (n : ℕ) :
    ((nearConstant n).card : ℝ) ≤ 2 * ((53 : ℝ) / 50) ^ n := nearPair_card_le _

theorem bernVec_point_le {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hhp : p ≤ h) (hhq : 1 - p ≤ h) {n : ℕ} (v : Fin n → Bool) :
    bernVec p (Fin n) v ≤ h ^ n := by
  have hpt : ∀ i : Fin n, bern p (v i) ≤ h := by
    intro i
    cases hv : v i
    · exact hhq
    · exact hhp
  calc bernVec p (Fin n) v ≤ (∏ _i : Fin n, h) := by
        change (∏ i : Fin n, bern p (v i)) ≤ _
        exact prod_le_prod₀ (fun _ _ => bern_nonneg hp0 hp1 _) (fun i _ => hpt i)
    _ = h ^ n := by simp

theorem prob_finset_le_card {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hhp : p ≤ h) (hhq : 1 - p ≤ h) {n : ℕ} (S : Finset (Fin n → Bool)) :
    prob (bernVec p (Fin n)) (fun v => v ∈ S) ≤ (S.card : ℝ) * h ^ n := by
  classical
  have he : prob (bernVec p (Fin n)) (fun v => v ∈ S) = ∑ v ∈ S, bernVec p (Fin n) v := by
    unfold prob
    simp only [ind, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    simp
  rw [he]
  calc ∑ v ∈ S, bernVec p (Fin n) v ≤ ∑ _v ∈ S, h ^ n :=
      sum_le_sum fun v _ => bernVec_point_le hp0 hp1 hhp hhq v
    _ = _ := by simp

theorem prob_nearPair_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (c : Fin n → Bool) :
    prob (bernVec p (Fin n)) (fun v => v ∈ nearPair c) ≤
      2 * (((53 : ℝ) / 50) * max p (1 - p)) ^ n := by
  have hh : 0 ≤ max p (1 - p) := hp0.trans (le_max_left _ _)
  calc prob (bernVec p (Fin n)) (fun v => v ∈ nearPair c)
      ≤ ((nearPair c).card : ℝ) * (max p (1 - p)) ^ n :=
        prob_finset_le_card hp0 hp1 (le_max_left _ _) (le_max_right _ _) _
    _ ≤ (2 * ((53 : ℝ) / 50) ^ n) * max p (1 - p) ^ n :=
      mul_le_mul_of_nonneg_right (nearPair_card_le c) (pow_nonneg hh n)
    _ = _ := by rw [mul_pow]; ring

end

end NearFair.NearSparse
