module

public import Review.BinaryProductProof.Bounds

@[expose] public section

/-!
# Two uses of a quadratic inequality

Keep all sizes unnormalized. Both interval checks have nonnegative
quadratic coefficient and can be carried out over the naturals.
-/

namespace SignProjection.Hierarchy

theorem between {l x h A B C D E : ℕ}
    (lx : l ≤ x) (xh : x ≤ h) (lh : l < h)
    (lo : A*l*l + B*l + C ≤ D*l + E)
    (hi : A*h*h + B*h + C ≤ D*h + E) :
    A*x*x + B*x + C ≤ D*x + E := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le lx
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le xh
  apply Nat.le_of_mul_le_mul_left _ (show 0 < u+v by omega)
  nlinarith only [Nat.mul_le_mul_left v lo,Nat.mul_le_mul_left u hi,
    Nat.zero_le (A*u*v*(u+v))]

variable {s k j w z a₀ a₁ : ℕ}

/-- The changed fraction cannot be in [1/(s+1),1/3] if the product
exceeds the target and the paired contribution is at most 3/4. -/
theorem interval_first (v : Valid s k) (pos : 0 < a₁) (lo : 2*a₁ ≤ a₀) (hi : a₀ ≤ s*a₁) :
    3*(H s*2^k)*(a₀+a₁)*a₀ + 4*a₁^2*target s k ≤
      4*a₁*(a₀*target s k+(a₀+a₁)*s*2^k) := by
  let U := H s * 2^k
  let Q := target s k
  let L := s*2^k
  have gap : 2*a₁ < s*a₁ := Nat.mul_lt_mul_of_pos_right v.big pos
  have h := between (A:=3*U) (B:=3*U*a₁) (C:=4*a₁^2*Q)
    (D:=4*a₁*(Q+L)) (E:=4*a₁^2*L) lo hi gap
  dsimp [U,Q,L] at h
  have l := Nat.mul_le_mul_right (a₁^2) v.first_end
  have r := Nat.mul_le_mul_right (a₁^2) v.second_end
  have eq := congrArg (· * (a₁^2*target s k)) (show s = s-1+1 by have := v.big; omega)
  specialize h (by nlinarith only [l]) (by nlinarith only [r,eq])
  nlinarith only [h]

/-- The second interval, for the fraction of paired restrictions in
the cube. The target lies above the chord between the two endpoints. -/
theorem interval_second (hs : 3 ≤ s) (hj : 1 ≤ j) (hw : 1 ≤ w) (hk : j+w+2 ≤ s)
    (lo : 3*(H s*2^j) ≤ 8*z) (hi : 4*z ≤ 3*(H s*2^j)) :
    (reduced s j*2^j + z)*(z+w) ≤ z*goal s (j+w)*2^j := by
  let N := H s*2^j
  let R := reduced s j*2^j
  let Q := goal s (j+w)*2^j
  have pos : 0 < N := by unfold N H; positivity
  have h := between (A:=1) (B:=8*R+8*w) (C:=64*R*w)
    (D:=8*Q) (E:=0) lo (show 8*z ≤ 6*N by dsimp [N]; omega)
    (show 3*N < 6*N by omega)
  dsimp [N,R,Q] at h
  have l := Nat.mul_le_mul_right (2^j) (endpoint hs hj hw hk (u:=3) (by simp))
  have r := Nat.mul_le_mul_right (2^j) (endpoint hs hj hw hk (u:=6) (by simp))
  specialize h (by nlinarith only [l]) (by nlinarith only [r])
  nlinarith only [h]

end SignProjection.Hierarchy
