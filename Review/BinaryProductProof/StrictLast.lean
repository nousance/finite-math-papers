module

public import Review.BinaryProductProof.Hierarchy

@[expose] public section

/-!
# Strict loss at the last projection

With no paired levels the gap factors into two positive distances.
With at least one level, both endpoints of the quadratic estimate
are strict. Over the naturals this lets us interpolate with one
added to the constant term.
-/

namespace SignProjection.Hierarchy

variable {s k j z w : ℕ}

lemma strict_base_interval (v : Valid s k) (hi : 4*z ≤ 3*H s)
    (pay : (s-1)*(goal s k+s) < (s-1)*reduced s 0 + 2*s*z) :
    (reduced s 0 + z)*(z+k) < z*goal s k := by
  have hs := v.big
  have hk := v.small
  have e : s = s-1+1 := by omega
  have floor : s*k ≤ H s+s := by
    nlinarith only [low_bound hs,Nat.mul_le_mul_left s (show k ≤ s-3+1 by omega)]
  have low : (s-1)*k < z := by
    by_contra! no
    unfold goal reduced at pay
    nlinarith only [pay,Nat.mul_le_mul_left (s-1) floor,Nat.mul_le_mul_left s no,
      congrArg (· * ((s-1)*H s)) e]
  have top : z < H s := by omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le low.le
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le top.le
  have prod : z*z+(s-1)*k*H s < z*H s+(s-1)*k*z := by
    rw [hu,ht]
    nlinarith only [Nat.mul_pos (show 0 < t by omega) (show 0 < u by omega)]
  unfold reduced goal
  nlinarith only [prod,congrArg (· * (z*(H s+k))) e]

/-- At either endpoint the cost of the singles is strictly below the allowance. -/
lemma strict_endpoint (hs : 3 ≤ s) (hj : 1 ≤ j) (hw : 1 ≤ w) (hk : j+w+2 ≤ s)
    {u : ℕ} (hu : u = 3 ∨ u = 6) :
    (8*reduced s j + u*H s) * (u*H s*2^j + 8*w) <
      8*u*H s*goal s (j+w)*2^j := by
  by_cases big : 9 ≤ s
  · have J : 2 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    have f : 8*s+u < u*2^j*(2*s-2) := by
      have l : 8*s+u < u*2*(2*s-2) := by rcases hu with rfl|rfl <;> omega
      exact l.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ J))
    have b : 8*reduced s j + u*H s < u*2^j*(2*s-2)*H s := by
      have hp : 0 < H s := by unfold H; positivity
      nlinarith only [reduced_bound hs (show j+3 ≤ s by omega),Nat.mul_lt_mul_of_pos_right f hp]
    have cap : 8 * reduced s j + u * H s + 8*w*(2*s-2) ≤ 8 * goal s (j+w) := by
      have sqcap : (s-2)*(j+w) ≤ (s-1)^2 := by
        rw [sq]
        exact Nat.mul_le_mul (by omega) (by omega)
      have e : s = s-1+1 := by omega
      have f₁ : s = s-2+2 := by omega
      have f₂ : 2*s = 2*s-2+2 := by omega
      unfold reduced goal
      nlinarith only [h_large big,sqcap,congrArg (· * H s) e,congrArg (· * j) e,
        congrArg (· * (j+w)) f₁, congrArg (· * w) f₂,
        Nat.mul_le_mul_right (H s) (show u ≤ 6 by omega)]
    nlinarith only [Nat.mul_lt_mul_of_pos_right b (show 0 < 8*w by omega),
      Nat.mul_le_mul_left (u*H s*2^j) cap]
  · have ub : j ≤ 5 := by omega
    rcases hu with rfl|rfl <;> interval_cases j <;> interval_cases s <;>
      norm_num [H,goal,reduced] <;> omega

lemma strict_interval_second (hs : 3 ≤ s) (hj : 1 ≤ j) (hw : 1 ≤ w) (hk : j+w+2 ≤ s)
    (lo : 3*(H s*2^j) ≤ 8*z) (hi : 4*z ≤ 3*(H s*2^j)) :
    (reduced s j*2^j + z)*(z+w) < z*goal s (j+w)*2^j := by
  let N := H s*2^j
  let R := reduced s j*2^j
  let Q := goal s (j+w)*2^j
  have pos : 0 < N := by unfold N H; positivity
  have h := between (A:=1) (B:=8*R+8*w) (C:=64*R*w+1)
    (D:=8*Q) (E:=0) lo (show 8*z ≤ 6*N by dsimp [N]; omega)
    (show 3*N < 6*N by omega)
  dsimp [N,R,Q] at h
  have p : 0 < (2:ℕ)^j := by positivity
  have l := Nat.mul_lt_mul_of_pos_right (strict_endpoint hs hj hw hk (u:=3) (by simp)) p
  have r := Nat.mul_lt_mul_of_pos_right (strict_endpoint hs hj hw hk (u:=6) (by simp)) p
  specialize h (by nlinarith only [l]) (by nlinarith only [r])
  nlinarith only [h]

theorem strict_final_interval (v : Valid s k) (split : k = j+w) (hw : 1 ≤ w)
    (hi : 4*z ≤ 3*(H s*2^j))
    (pay : (s-1)*(goal s k+s)*2^j < (s-1)*reduced s j*2^j + 2*s*z) :
    (reduced s j*2^j+z)*(z+w) < z*goal s k*2^j := by
  by_cases zero : j = 0
  · subst j
    simp only [zero_add] at split
    subst w
    simp only [pow_zero,mul_one] at hi pay ⊢
    exact strict_base_interval v hi pay
  have hj : 1 ≤ j := by omega
  have lo : 3*(H s*2^j) ≤ 8*z := by
    have bound := gap v.big (show j+1 ≤ k by omega) v.small
    by_contra! no
    nlinarith only [pay,Nat.mul_le_mul_right (2^j) bound,Nat.mul_le_mul_left s no.le]
  subst k
  exact strict_interval_second v.big hj hw v.small lo hi

end SignProjection.Hierarchy
