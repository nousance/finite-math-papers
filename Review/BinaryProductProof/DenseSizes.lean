module

public import Review.BinaryProductProof.Parameters

@[expose] public section

/-!
# The dense case

Once M = p and y = w, the two size bounds alone suffice. There is
no need to extend a dense set of columns to a full cube.
-/

namespace SignProjection.Hierarchy

variable {p s k w : ℕ}

lemma growth_diff (le : p ≤ k) : 2^p+k ≤ 2^k+p := by
  induction k, le using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [pow_succ]
    have h : 0 < 2^n := by positivity
    omega

lemma dense_range (v : Valid s k) (rank : p+w+1 = s+k)
    (first : half s k < (p+1)*2^w) (second : half s k < 2^p+w) :
    k+1 ≤ p ∧ p+1 ≤ s := by
  have hs := v.big
  have hk := v.pos
  constructor
  · by_contra! no
    have j : 1 ≤ 2^(k-1) := by exact Nat.one_le_pow _ _ (by decide)
    unfold half at second
    have h := growth_diff (show p ≤ k by omega)
    rw [pow_step hk] at h
    nlinarith only [h,second,rank,Nat.mul_le_mul_right (2^(k-1)) (show 1 ≤ s by omega),
      Nat.mul_le_mul_left (s-1) j,congrArg (· * 2^(k-1)) (show s = s-1+1 by omega),
      show s = s-1+1 by omega]
  · by_contra! no
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ p by omega)
    have le : s+n+1 ≤ (s+1)*2^n := by
      nlinarith only [Nat.mul_le_mul_left (s+1) (pow_growth n),Nat.zero_le (s*n)]
    unfold half at first
    rw [show k-1 = n+w by omega, pow_add, ← mul_assoc] at first
    exact (not_le.mpr first) (Nat.mul_le_mul_right _ le)

lemma size_growth (hp : 5 ≤ p) : (p+1)*p ≤ 2^p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith only [ih,Nat.mul_le_mul_left (n+1) hn,hn]

lemma size_comparison (hp : 2 ≤ p) (hs : 7 ≤ s) (lt : p+1 < s) (hw : w+2 ≤ s) :
    (p+1)*(2^p+w) ≤ s*2^p := by
  by_cases big : 5 ≤ p
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show p+1+1 ≤ s by omega)
    nlinarith only [size_growth big,Nat.mul_le_mul_left t (pow_growth p),
      Nat.mul_le_mul_left (p+1) (show w ≤ p+t by omega)]
  · interval_cases p <;> norm_num <;> omega

theorem dense_product (v : Valid s k) (rank : p+w+1 = s+k)
    (first : half s k < (p+1)*2^w) (second : half s k < 2^p+w) :
    (p+1)*2^w*(2^p+w) ≤ target s k := by
  obtain ⟨lo,hi⟩ := dense_range v rank first second
  have hk := v.pos
  have hs := v.big
  rcases hi.eq_or_lt with eq|lt
  · have f : w = k := by omega
    subst s w
    simp only [target,H,Nat.add_sub_cancel]
    exact le_of_eq (by ring)
  by_cases big : 7 ≤ s
  · have bound := size_comparison (show 2 ≤ p by omega) big lt (show w+2 ≤ s by omega)
    have e : 2^p*2^w = H s * 2^k := by
      unfold H
      rw [← pow_add, ← pow_add, show p+w = s-1+k by omega]
    unfold target
    nlinarith only [Nat.mul_le_mul_right (2^w) bound,congrArg (s*·) e,
      Nat.zero_le (s*k*2^k)]
  · have up : p ≤ 4 := by omega
    have low : 2 ≤ p := by omega
    have maxk : k ≤ 3 := by omega
    rw [show w = s+k-(p+1) by omega]
    interval_cases p <;> interval_cases k <;> interval_cases s <;> first | decide | omega

end SignProjection.Hierarchy
