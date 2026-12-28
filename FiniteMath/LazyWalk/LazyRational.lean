module

public import FiniteMath.LazyWalk.LazyIntegral
public import FiniteMath.LazyWalk.LazyNormalize

@[expose] public section

/-!
# Relative concentration on a rational matrix

Preserving integer column relations suffices both for lazy returns
and for comparing any two sign configurations that hit a target.
-/

noncomputable section
namespace LazyWalk

open Finset
open scoped Classical BigOperators

variable {I N : Type} [Fintype I] {k : ℕ} {p : ℝ}

theorem lazyMass_eq_return (A : Matrix N I ℚ) (a : I → Fin k → ℤ)
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (p : ℝ) : lazyMass p A = returnMass p a := by
  apply sum_congr rfl
  intro y _
  rw [stepSum, hrel (fun i => jump (y i))]

private lemma sign_hits_same (A : Matrix N I ℚ) (a : I → Fin k → ℤ)
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (x y : I → Bit)
    (h : A.mulVec (fun i => (sign (x i) : ℚ)) = A.mulVec (fun i => (sign (y i) : ℚ))) :
    bitSum a x = bitSum a y := by
  have hs : (∑ i, (sign (x i) - sign (y i)) • a i) = 0 := by
    apply (hrel (fun i => sign (x i) - sign (y i))).mpr
    have hm := sub_eq_zero.mpr h
    rw [← Matrix.mulVec_sub] at hm
    simpa only [Int.cast_sub, Pi.sub_def] using hm
  funext j
  have hj := congrFun hs j
  simp only [Fintype.sum_apply, Pi.smul_apply, Pi.zero_apply] at hj
  simp only [zsmul_eq_mul, Int.cast_id] at hj
  simp only [bitSum, Fintype.sum_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul]
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
  rw [← sub_eq_zero, mul_sum, mul_sum, ← sum_sub_distrib]
  refine Eq.trans ?_ hj
  apply sum_congr rfl
  intro i _
  unfold sign
  ring

theorem signMass_le_bitCount (A : Matrix N I ℚ) (a : I → Fin k → ℤ)
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (b : N → ℚ) : ∃ s, signMass A b ≤ bitCount a s / 2 ^ Fintype.card I := by
  obtain ⟨s, hs⟩ : ∃ s, ∀ x : I → Bit,
      A.mulVec (fun i => (sign (x i) : ℚ)) = b → bitSum a x = s := by
    by_cases h : ∃ y : I → Bit, A.mulVec (fun i => (sign (y i) : ℚ)) = b
    · obtain ⟨y, hy⟩ := h
      exact ⟨bitSum a y, fun x hx => sign_hits_same A a hrel x y (hx.trans hy.symm)⟩
    · exact ⟨0, fun x hx => (h ⟨x, hx⟩).elim⟩
  refine ⟨s, div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)⟩
  intro x _
  split
  · next h => simp [hs x h]
  · split <;> norm_num

variable [Fintype N]

/-- One partition works simultaneously for every p and every target.
Its second size r is exactly the rank of the residual parity vectors,
because the middle block is independent and represents every last column. -/
theorem relative_blocks (A : Matrix N I ℚ) :
    ∃ (a : I → Fin A.rank → ℤ) (r l : ℕ) (e : Fin A.rank ⊕ Fin r ⊕ Fin l ≃ I)
        (d : Fin l → Fin r → Bit),
      (∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0) ∧
      r ≤ A.rank ∧ LinearIndependent Bit (left e (residue 2 ∘ a)) ∧
      LinearIndependent Bit (middle e (residue 2 ∘ a)) ∧
      (∀ i, bitSum (middle e (residue 2 ∘ a)) (d i) = right e (residue 2 ∘ a) i) ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 / 32 → ∀ b : N → ℚ, signMass A b ≤
        lazyMass p A / (2 ^ A.rank * (1 - 2*p) ^ (A.rank + r)) := by
  obtain ⟨a, ha, hrel⟩ := normalize_columns A
  obtain ⟨r, l, e, d, hr, hE, hF, hd⟩ := two_bases (residue 2 ∘ a) ha
  refine ⟨a, r, l, e, d, hrel, hr, hE, hF, hd, ?_⟩
  intro p hp hle b
  obtain ⟨s, hs⟩ := signMass_le_bitCount A a hrel b
  rw [lazyMass_eq_return A a hrel]
  exact hs.trans (integer_comparison hp hle a e hE d hd s)

/-- The second exponent r is chosen independently of the right hand side.
The bound includes rank zero and empty index types. -/
theorem relative_atom (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (A : Matrix N I ℚ) :
    ∃ r ≤ A.rank, ∀ b : N → ℚ, signMass A b ≤
      lazyMass p A / (2 ^ A.rank * (1 - 2*p) ^ (A.rank + r)) := by
  obtain ⟨_, r, _, _, _, _, hr, _, _, _, h⟩ := relative_blocks A
  exact ⟨r, hr, h p hp hle⟩

def upper (p : ℝ) : ℝ := 1 / (2 * (1 - 2*p)^2)

/-- The same base works at every prescribed rank cutoff. -/
theorem upper_admits (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (k₀ : ℕ) : Admits p (upper p) k₀ := by
  have hu : 0 < 1 - 2*p := by linarith
  refine ⟨by unfold upper; positivity, ?_⟩
  intro I N _ _ A b _
  obtain ⟨r, hr, h⟩ := relative_atom hp hle A
  have hmass : 0 ≤ lazyMass p A :=
    sum_nonneg fun _ _ =>
      mul_nonneg (prod_nonneg fun _ _ => weight_nonneg hp hle _) (by split <;> norm_num)
  refine (h b).trans ?_
  calc
    _ ≤ lazyMass p A / (2 ^ A.rank * (1 - 2*p) ^ (A.rank + A.rank)) := by
      exact div_le_div_of_nonneg_left hmass (by positivity)
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hu.le (by linarith) (Nat.add_le_add_left hr _)) (by positivity))
    _ = _ := by
      rw [upper, div_pow, one_pow, mul_pow, ← pow_mul, two_mul]
      ring

end LazyWalk
