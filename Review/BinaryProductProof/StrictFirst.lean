module

public import Review.BinaryProductProof.Interpolation

@[expose] public section

/-!
# Strict exclusion in the first projection

Both endpoint estimates have slack. Over the naturals we can therefore
increase the constant term by one before applying quadratic interpolation.
-/

namespace SignProjection.Hierarchy

variable {s k a₀ a₁ : ℕ}

private theorem strict_first_end (v : Valid s k) :
    18 * (H s * 2^k) < 4*target s k + 12*s*2^k := by
  have hs := v.big
  have hk := v.pos
  have t : 18*H s < 4*s*(H s+k) + 12*s := by
    by_cases h : 5 ≤ s
    · nlinarith only [h, Nat.mul_le_mul_right (H s) h, Nat.zero_le (s*k), Nat.zero_le (H s)]
    · interval_cases s <;> norm_num [H] <;> omega
  unfold target
  convert Nat.mul_lt_mul_of_pos_right t (show 0 < 2^k by positivity) using 1 <;> ring

private theorem strict_second_end (v : Valid s k) :
    3*s*(s+1)*(H s*2^k) < 4*(s-1)*target s k + 4*(s+1)*s*2^k := by
  have hs := v.big
  have hk := v.pos
  have t : 3*(s+1)*H s < 4*(s-1)*(H s+k) + 4*(s+1) := by
    by_cases h : 7 ≤ s
    · have le : 3*(s+1) ≤ 4*(s-1) := by omega
      nlinarith only [Nat.mul_le_mul_right (H s) le, Nat.zero_le ((s-1)*k), Nat.zero_le s]
    · interval_cases s <;> norm_num [H] <;> omega
  unfold target
  convert Nat.mul_lt_mul_of_pos_right t (show 0 < s*2^k by positivity) using 1 <;> ring

/-- The changed fraction interval is excluded even at equality in the target. -/
theorem strict_interval_first (v : Valid s k) (pos : 0 < a₁) (lo : 2*a₁ ≤ a₀) (hi : a₀ ≤ s*a₁) :
    3*(H s*2^k)*(a₀+a₁)*a₀ + 4*a₁^2*target s k <
      4*a₁*(a₀*target s k+(a₀+a₁)*s*2^k) := by
  let U := H s * 2^k
  let Q := target s k
  let L := s*2^k
  have gap : 2*a₁ < s*a₁ := Nat.mul_lt_mul_of_pos_right v.big pos
  have h := between (A:=3*U) (B:=3*U*a₁) (C:=4*a₁^2*Q+1)
    (D:=4*a₁*(Q+L)) (E:=4*a₁^2*L) lo hi gap
  dsimp [U,Q,L] at h
  have p : 0 < a₁^2 := by positivity
  have l := Nat.mul_lt_mul_of_pos_right (strict_first_end v) p
  have r := Nat.mul_lt_mul_of_pos_right (strict_second_end v) p
  have eq := congrArg (· * (a₁^2*target s k)) (show s = s-1+1 by have := v.big; omega)
  specialize h (by nlinarith only [l]) (by nlinarith only [r,eq])
  nlinarith only [h]

end SignProjection.Hierarchy
