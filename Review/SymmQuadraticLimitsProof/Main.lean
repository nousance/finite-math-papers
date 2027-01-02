module

public import Review.SymmQuadraticLimitsProof.Triple
public import Review.SymmQuadraticLimitsProof.Joint
public import Review.SymmetricQuadratic.Solution

@[expose] public section

/-! # Orders of magnitude and small examples -/

noncomputable section
namespace FiniteMath.SymmQuadratic
open Module
open scoped Classical

open FiniteMath.Verification.SymmetricQuadratic (Primitive)

/-- Both bounds for the largest order at rank budget `r`. -/
theorem order {K : Type} [Field K] (L : Finset K) (hL : Primitive L) (s : ℕ)
    (hup : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), (∀ i, A i i = 0) → (∀ i j, i ≠ j → A i j ∈ L) →
      A.IsSymm → n ≤ (s * A.rank + 2).choose 2) :
    ∃ (c C : ℝ) (r₀ : ℕ), 0 < c ∧ ∀ r : ℕ, r₀ ≤ r →
      (∃ n : ℕ, c * (r:ℝ)^2 ≤ n ∧ ∃ A : Matrix (Fin n) (Fin n) K, (∀ i, A i i = 0) ∧
        (∀ i j, i ≠ j → A i j ∈ L) ∧ A.IsSymm ∧ A.rank ≤ r) ∧
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), (∀ i, A i i = 0) → (∀ i j, i ≠ j → A i j ∈ L) →
        A.IsSymm → A.rank ≤ r → (n:ℝ) ≤ C * (r:ℝ)^2 := by
  obtain ⟨C, r₀, hC, h⟩ := FiniteMath.Verification.SymmetricQuadratic.quadratic L hL
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  refine ⟨1/C, (s+2)^2, max r₀ 1, by positivity, fun r hr => ⟨?_, ?_⟩⟩
  · obtain ⟨n, hn, A, h1⟩ := h r ((le_max_left _ _).trans hr)
    refine ⟨n, ?_, A, h1⟩
    have : ((r:ℝ))^2 ≤ C * n := by exact_mod_cast hn
    rw [one_div, inv_mul_le_iff₀ hC']; exact this
  · intro n A h1 h2 h3 h4
    have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
    have h5 := (hup n A h1 h2 h3).trans (Nat.choose_le_pow _ _)
    have h6 : s * A.rank + 2 ≤ (s+2)*r := by nlinarith [Nat.mul_le_mul_left s h4]
    have h7 := h5.trans (Nat.pow_le_pow_left h6 2)
    have h8 : (n:ℝ) ≤ ((s+2)*r)^2 := by exact_mod_cast h7
    calc _ ≤ _ := h8
      _ = _ := by ring

theorem triple_primitive : Primitive ({1, Real.sqrt 2, third} : Finset ℝ) := by
  have h12 : (1:ℝ) ≠ Real.sqrt 2 := fun h => by
    have := sqrt_eq 1 (-1) (by push_cast; linarith); omega
  have h13 : (1:ℝ) ≠ third := fun h => by
    have := sqrt_eq 3 (-2) (by unfold third at h; push_cast; linarith); omega
  have h23 : Real.sqrt 2 ≠ third := fun h => by
    have := sqrt_eq 1 (-2) (by unfold third at h; push_cast; linarith); omega
  refine ⟨fun l => if l = 1 then -1 else if l = Real.sqrt 2 then -2 else 4, ?_, ?_⟩
  · rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    simp [h12.symm, h13.symm, h23.symm]
  · rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    simp only [if_true, if_neg h12.symm, if_neg h13.symm, if_neg h23.symm]
    simp only [zsmul_eq_mul]
    unfold third; push_cast; ring

theorem triple_order :
    ∃ (c C : ℝ) (r₀ : ℕ), 0 < c ∧ ∀ r : ℕ, r₀ ≤ r →
      (∃ n : ℕ, c * (r:ℝ)^2 ≤ n ∧ ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i, A i i = 0) ∧
        (∀ i j, i ≠ j → A i j ∈ ({1, Real.sqrt 2, third} : Finset ℝ)) ∧ A.IsSymm ∧ A.rank ≤ r) ∧
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (∀ i, A i i = 0) →
        (∀ i j, i ≠ j → A i j ∈ ({1, Real.sqrt 2, third} : Finset ℝ)) →
        A.IsSymm → A.rank ≤ r → (n:ℝ) ≤ C * (r:ℝ)^2 := by
  refine order _ triple_primitive 1 fun n A h1 h2 h3 => ?_
  rw [one_mul]
  refine triple_bound false A h1 (fun i j hij => by simpa using h2 i j hij.ne) fun i j => ?_
  simpa using h3.apply i j

theorem small_examples : Primitive ({1, 2} : Finset ℚ) ∧ ¬ Primitive ({1, 3} : Finset ℚ) := by
  refine ⟨⟨fun l => if l = 1 then 2 else -1, ?_, ?_⟩, ?_⟩
  · rw [Finset.sum_insert (by norm_num), Finset.sum_singleton]; norm_num
  · rw [Finset.sum_insert (by norm_num), Finset.sum_singleton]; norm_num
  · rintro ⟨z, h1, h2⟩
    rw [Finset.sum_insert (by norm_num), Finset.sum_singleton] at h1 h2
    simp only [zsmul_eq_mul, mul_one] at h2
    have h3 : z 1 + z 3 * 3 = 0 := by exact_mod_cast h2
    omega

theorem mod_five [Fact (Nat.Prime 5)] : Primitive ({1, 3} : Finset (ZMod 5)) := by
  have h13 : (1 : ZMod 5) ≠ 3 := by decide +revert
  refine ⟨fun l => if l = 1 then -1 else 2, ?_, ?_⟩
  · rw [Finset.sum_insert (by simpa using h13), Finset.sum_singleton, if_pos rfl, if_neg h13.symm]
    norm_num
  · rw [Finset.sum_insert (by simpa using h13), Finset.sum_singleton]
    simp only [if_true, if_neg h13.symm, zsmul_eq_mul]
    have h5 : ((5 : ℕ) : ZMod 5) = 0 := ZMod.natCast_self 5
    push_cast at h5 ⊢
    linear_combination h5

end FiniteMath.SymmQuadratic
