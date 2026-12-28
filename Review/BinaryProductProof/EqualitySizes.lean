module

public import Review.BinaryProductProof.DenseSizes

@[expose] public section

/-!
# Size restrictions for equality

The dense bound loses a positive term unless its parameters are standard
or form one exceptional small tuple. The doubled-column estimate compares
the loss under projection with the size of the smaller side.
-/

namespace SignProjection.Hierarchy

lemma dense_parameters {p w s k : ℕ} (v : Valid s k) (rank : p+w+1 = s+k)
    (first : half s k < (p+1)*2^w) (second : half s k < 2^p+w)
    (eq : (p+1)*2^w*(2^p+w) = target s k) :
    (p+1 = s ∧ w = k) ∨ (s = 4 ∧ k = 1 ∧ p = 2 ∧ w = 2) := by
  obtain ⟨lo,hi⟩ := dense_range v rank first second
  have hk := v.pos
  have hs := v.big
  rcases hi.eq_or_lt with h|lt
  · exact Or.inl ⟨h, by omega⟩
  by_cases big : 7 ≤ s
  · have bound := size_comparison (show 2 ≤ p by omega) big lt (show w+2 ≤ s by omega)
    have e : 2^p*2^w = H s * 2^k := by
      unfold H
      rw [← pow_add, ← pow_add, show p+w = s-1+k by omega]
    unfold target at eq
    exfalso
    nlinarith only [eq, Nat.mul_le_mul_right (2^w) bound, congrArg (s*·) e,
      show 0 < s*k*2^k by positivity]
  · have up : p ≤ 4 := by omega
    have low : 2 ≤ p := by omega
    have maxk : k ≤ 3 := by omega
    rw [show w = s+k-(p+1) by omega] at eq
    interval_cases p <;> interval_cases k <;> interval_cases s <;>
      norm_num [target,H] at eq
    omega

theorem half_lower {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) : s+k ≤ half s k := by
  have h : k ≤ 2^(k-1) := by have := pow_growth (k-1); omega
  unfold half
  nlinarith only [Nat.mul_le_mul_left (s+1) h, mul_le_mul_of_nonneg_left hk (le_trans (by decide) hs)]

lemma cap_doubled {s k b : ℕ} (v : Valid s k) (sq : b*b ≤ target s k)
    (pay : target s k ≤ stricter s k + b) : b ≤ s*2^k := by
  by_contra! no
  have hs := v.big
  have hk := v.pos
  unfold target at sq pay
  unfold stricter at pay
  have small : b < H s+k := by
    by_contra! h
    nlinarith only [sq, Nat.mul_le_mul_left b h,
      Nat.mul_lt_mul_of_pos_right no (show 0 < H s+k by positivity)]
  have growth : 2*k ≤ 2^k := by rw [pow_step hk]; have := pow_growth (k-1); omega
  have cap : 2*(s-1)*k ≤ H s+k := by
    nlinarith only [Nat.mul_le_mul_left s growth, Nat.mul_le_mul_right k (Nat.sub_le s 1), no, small]
  have loss : 2*((s-1)*(H s+2*k)) + (H s+k) ≤ 2*(s*(H s+k)) := by
    nlinarith only [cap, congrArg (· * (H s+k)) (show s = s-1+1 by omega)]
  have two : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  nlinarith only [pay, small, Nat.mul_le_mul_right (2^k) loss, Nat.mul_le_mul_right (H s+k) two]

end SignProjection.Hierarchy
