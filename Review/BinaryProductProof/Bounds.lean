module

public import Review.BinaryProductProof.Parameters

@[expose] public section

/-!
# Bounds for the second projection

The reduced product on the paired columns, divided by 2^j, is at most
`reduced s j`. The next two bounds compare this with the original
target. An extra single permits the stronger of the two bounds.
-/

namespace SignProjection.Hierarchy

def reduced (s j : ℕ) := (s-1)*(H s + 2*j)
def goal (s k : ℕ) := s*(H s+k)

variable {s k j w z : ℕ}

theorem reduced_eq (hs : 2 ≤ s) (j : ℕ) :
    2 * target (s-1) j = reduced s j * 2^j :=
  down_product hs j

theorem low_bound (hs : 3 ≤ s) : s*(s-3) ≤ H s := by
  by_cases big : 9 ≤ s
  · have h := h_large big
    have a : s = s-3+3 := by omega
    have b : s = s-1+1 := by omega
    nlinarith only [h,hs,a,b,congrArg (· * s) a,congrArg (· ^ 2) b]
  · interval_cases s <;> decide

theorem reduced_bound (hs : 3 ≤ s) (hj : j+3 ≤ s) : reduced s j ≤ s*H s := by
  have h : 2*(s-1)*(s-3) ≤ H s := by
    by_cases big : 9 ≤ s
    · nlinarith only [h_large big,Nat.mul_le_mul_left (s-1) (show s-3 ≤ s-1 by omega),
        Nat.zero_le ((s-1)^2)]
    · interval_cases s <;> decide
  unfold reduced
  nlinarith only [h,Nat.mul_le_mul_left (s-1) (show j ≤ s-3 by omega),
    congrArg (· * H s) (show s = s-1+1 by omega)]

/-- A bound on the loss, with one or two mandatory single columns. -/
lemma lost (big : 9 ≤ s) {m : ℕ} (hm : m ≤ 1) (hj : j+1+m ≤ k) (hk : k+2 ≤ s) :
    reduced s j + H s ≤ goal s k + s + (s-1)*(s-6-2*m) := by
  unfold reduced goal
  have e : s = s-1+1 := by omega
  have f : s = s-6-2*m + 6 + 2*m := by omega
  have g : s = s-2+2 := by omega
  have h := Nat.mul_le_mul_left (s-2) (show j+3+m ≤ s by omega)
  nlinarith only [h,Nat.mul_le_mul_left s hj, congrArg (· * H s) e,congrArg (· * j) e,
    congrArg (· * (j+3+m)) g, congrArg (· * s) g, congrArg ((s-1)*·) f,
    congrArg (· * (s+6+2*m)) e]

theorem gap (hs : 3 ≤ s) (hj : j+1 ≤ k) (hk : k+2 ≤ s) :
    4*(s-1)*reduced s j + 3*s*H s ≤ 4*(s-1)*(goal s k + s) := by
  by_cases big : 9 ≤ s
  · have bound := lost big (m:=0) (by decide) (by simpa using hj) hk
    have pay := Nat.mul_le_mul_left (s-6) (h_large big)
    simp only [mul_zero, Nat.sub_zero] at bound
    have h : 3*s+ (s-6) ≤ 4*(s-1) := by omega
    nlinarith only [Nat.mul_le_mul_left (4*(s-1)) bound,pay,Nat.mul_le_mul_right (H s) h]
  · interval_cases s <;> norm_num [reduced,goal,H] <;> omega

theorem extra_gap (hs : 3 ≤ s) (hj : j+2 ≤ k) (hk : k+2 ≤ s) :
    4*(s-1)*reduced s j + 3*(s+1)*H s ≤ 4*(s-1)*(goal s k + s) := by
  by_cases big : 9 ≤ s
  · have bound := lost big (m:=1) (by decide) (by omega : j+1+1 ≤ k) hk
    have pay := Nat.mul_le_mul_left (s-6-2*1) (h_large big)
    have h : 3*(s+1)+ (s-6-2*1) ≤ 4*(s-1) := by omega
    nlinarith only [Nat.mul_le_mul_left (4*(s-1)) bound,pay,Nat.mul_le_mul_right (H s) h]
  · interval_cases s <;> norm_num [reduced,goal,H] <;> omega

/-- Check both endpoints of the interval for the paired fraction.
The integer u represents the fraction u/8. -/
theorem endpoint (hs : 3 ≤ s) (hj : 1 ≤ j) (hw : 1 ≤ w) (hk : j+w+2 ≤ s)
    {u : ℕ} (hu : u = 3 ∨ u = 6) :
    (8*reduced s j + u*H s) * (u*H s*2^j + 8*w) ≤
      8*u*H s*goal s (j+w)*2^j := by
  by_cases big : 9 ≤ s
  · have h := h_large big
    have J : 2 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    have f : 8*s+u ≤ u*2^j*(2*s-2) := by
      have l : 8*s+u ≤ u*2*(2*s-2) := by rcases hu with rfl|rfl <;> omega
      exact l.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ J))
    have sqcap : (s-2)*(j+w) ≤ (s-1)^2 := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have cap : 8 * reduced s j + u * H s + 8*w*(2*s-2) ≤ 8 * goal s (j+w) := by
      have e : s = s-1+1 := by omega
      have f₁ : s = s-2+2 := by omega
      have f₂ : 2*s = 2*s-2+2 := by omega
      unfold reduced goal
      nlinarith only [h,sqcap,congrArg (· * H s) e,congrArg (· * j) e,
        congrArg (· * (j+w)) f₁, congrArg (· * w) f₂,
        Nat.mul_le_mul_right (H s) (show u ≤ 6 by omega)]
    have b : 8*reduced s j + u*H s ≤ u*2^j*(2*s-2)*H s := by
      nlinarith only [reduced_bound hs (show j+3 ≤ s by omega),Nat.mul_le_mul_right (H s) f]
    nlinarith only [Nat.mul_le_mul_right (8*w) b,Nat.mul_le_mul_left (u*H s*2^j) cap]
  · have ub : j ≤ 5 := by omega
    rcases hu with rfl|rfl <;> interval_cases j <;> interval_cases s <;>
      norm_num [H,goal,reduced] <;> omega

end SignProjection.Hierarchy
