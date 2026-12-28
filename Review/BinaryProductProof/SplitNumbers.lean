module

public import Review.BinaryProductProof.SplitTrace

@[expose] public section

/-! # The loss budget for the split descent

After removing the powers of two contributed by the distance and the
width, the two remaining factors are bounded by a quadratic in the
unused exponent. This also gives the width estimate needed to preserve
the ordering of the two sides after projection.
-/

namespace SignProjection.Split

open Finset Length
open scoped Classical

variable {h : ℕ}

private lemma pair_growth (n : ℕ) : (n-1)*n ≤ 2^n := by
  by_cases lo : 3 ≤ n
  · induction n, lo using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [Nat.add_sub_cancel, pow_succ]
      calc
        n*(n+1) ≤ n*(2*(n-1)) := Nat.mul_le_mul_left _ (by omega)
        _ = (n-1)*n*2 := by ring
        _ ≤ 2^n*2 := Nat.mul_le_mul_right _ ih
  · interval_cases n <;> decide

private lemma double_distance (h : ℕ) : 2*L h = 2^u h := by
  rw [L, ← pow_succ', show u h-1+1 = u h by unfold u; omega]

lemma budget (hs : 5 ≤ h) : 2*K h*L h*B h ≤ C h := by
  by_cases small : h = 5
  · subst h
    decide
  let n := h-2-u h-K h
  have bounds : K h ≤ n-1 ∧ h-K h+1 ≤ 3*n ∧ n+(u h+K h) = h-2 := by
    unfold n K scale u
    omega
  have coeff : K h*(h-K h+1) ≤ 3*2^n := by
    calc
      _ ≤ (n-1)*(3*n) := Nat.mul_le_mul bounds.1 bounds.2.1
      _ = 3*((n-1)*n) := by ring
      _ ≤ 3*2^n := Nat.mul_le_mul_left _ (pair_growth n)
  calc
    _ = K h*(h-K h+1)*(2^(u h+K h)) := by
      change 2*K h*L h*(2^K h*(h-K h+1)) = _
      rw [pow_add, ← double_distance]
      ring
    _ ≤ 3*2^n*2^(u h+K h) := Nat.mul_le_mul_right _ coeff
    _ = C h := by rw [mul_assoc, ← pow_add, bounds.2.2, C]

lemma square (hs : 5 ≤ h) : B h * B h ≤ (h+1)*C h := by
  have scale_bounds : 1 ≤ K h ∧ K h ≤ u h := by unfold K scale u; omega
  have power : 2^K h ≤ 2*K h*L h := by
    calc
      _ ≤ 2^u h := Nat.pow_le_pow_right (by decide) scale_bounds.2
      _ = 2*1*L h := by rw [mul_one, double_distance]
      _ ≤ 2*K h*L h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ scale_bounds.1)
  calc
    _ ≤ (2*K h*L h*(h+1))*B h :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul power (show h-K h+1 ≤ h+1 by omega))
    _ = (h+1)*(2*K h*L h*B h) := by ring
    _ ≤ (h+1)*C h := Nat.mul_le_mul_left _ (budget hs)

end SignProjection.Split
