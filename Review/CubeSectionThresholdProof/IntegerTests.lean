module

public import Review.CubeSectionThresholdProof.ThresholdBase
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # Tests with integer coefficients (end of Section 12.3)

Every test `ℓ(x) = c₀ + c₁ x₁ + ⋯ + c_k x_k ∈ {0, 1}` with real coefficients has the same solutions as
a test with integer coefficients and the values `0` and `e ≥ 1`. The proof differs from the paper's,
which takes a rational point of an affine space off finitely many hyperplanes: here a `ℚ`-linear
map `φ : ℝ → ℚ` with `φ 1 = 1` that does not vanish at the finitely many numbers `ℓ(x)` and
`ℓ(x) - 1` with `ℓ(x) ∉ {0, 1}` (found by adding multiples of functionals one number at a time) gives
the rational test `φ(c₀) + ∑ φ(c_i) x_i ∈ {0, 1}`, with value `φ(ℓ(x))`, and a common denominator `e`
of its coefficients gives the integer test. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionThresholds.Thr

open Finset
open scoped Classical

/-- A `ℚ`-linear map `ℝ → ℚ` that is one at one and nonzero at finitely many nonzero numbers. -/
theorem exists_functional (u : Finset ℝ) (hu : ∀ v ∈ u, v ≠ 0) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, φ 1 = 1 ∧ ∀ v ∈ u, φ v ≠ 0 := by
  induction u using Finset.induction_on with
  | empty =>
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℝ) ≠ 0)
    exact ⟨φ, hφ, by simp⟩
  | insert a u ha ih =>
    obtain ⟨φ, h1, hu'⟩ := ih fun v hv => hu v (mem_insert_of_mem hv)
    have ha0 : a ≠ 0 := hu a (mem_insert_self a u)
    by_cases hφa : φ a ≠ 0
    · refine ⟨φ, h1, fun v hv => ?_⟩
      rcases mem_insert.mp hv with rfl | hv
      · exact hφa
      · exact hu' v hv
    push Not at hφa
    set p := Submodule.span ℚ {(1:ℝ)}
    have hap : a ∉ p := by
      intro hmem
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem
      rw [← hq, map_smul, h1, smul_eq_mul, mul_one] at hφa
      rw [← hq, hφa, zero_smul] at ha0
      exact ha0 rfl
    have hne : (Submodule.Quotient.mk a : ℝ ⧸ p) ≠ 0 := by
      rwa [Ne, Submodule.Quotient.mk_eq_zero p]
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hne
    set ψ : ℝ →ₗ[ℚ] ℚ := f ∘ₗ p.mkQ with hψ
    have hψ1 : ψ 1 = 0 := by
      have : (Submodule.Quotient.mk (1:ℝ) : ℝ ⧸ p) = 0 :=
        (Submodule.Quotient.mk_eq_zero p).mpr (Submodule.mem_span_singleton_self (1:ℝ))
      simp [hψ, this]
    have hψa : ψ a ≠ 0 := hf
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert 0 (u.image fun v => -(φ v) / ψ v))
    have ht0 : t ≠ 0 := fun h => ht (h ▸ mem_insert_self _ _)
    refine ⟨φ + t • ψ, by simp [h1, hψ1], fun v hv => ?_⟩
    rcases mem_insert.mp hv with rfl | hv
    · simp [hφa, ht0, hψa]
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      intro h0
      by_cases hψv : ψ v = 0
      · rw [hψv, mul_zero, add_zero] at h0
        exact hu' v hv h0
      · apply ht
        refine mem_insert_of_mem (mem_image.mpr ⟨v, hv, ?_⟩)
        field_simp
        linarith

theorem exists_int_mul (q : ℚ) {D : ℕ} (h : q.den ∣ D) : ∃ n : ℤ, (D : ℚ) * q = n := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

/-- Section 12.3, integer tests, as stated in `CubeSectionThresholds`. -/
theorem integer_tests_proof {k : ℕ} (c₀ : ℝ) (c : Fin k → ℝ) :
    ∃ (d₀ : ℤ) (d : Fin k → ℤ) (e : ℤ), 1 ≤ e ∧ ∀ x : Fin k → Bool,
      (c₀ + ∑ i, c i * (x i).toNat = 0 ∨ c₀ + ∑ i, c i * (x i).toNat = 1) ↔
      (d₀ + ∑ i, d i * (x i).toNat = 0 ∨ d₀ + ∑ i, d i * (x i).toNat = e) := by
  set ℓ : (Fin k → Bool) → ℝ := fun x => c₀ + ∑ i, c i * (x i).toNat with hℓ
  set bad := univ.filter fun x : Fin k → Bool => ¬ (ℓ x = 0 ∨ ℓ x = 1) with hbad
  obtain ⟨φ, h1, hφ⟩ := exists_functional (bad.image ℓ ∪ bad.image fun x => ℓ x - 1) (by
    intro v hv
    simp only [mem_union, mem_image, hbad, mem_filter, mem_univ, true_and] at hv
    rcases hv with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact fun h => hx (Or.inl h)
    · exact fun h => hx (Or.inr (by linarith)))
  have hlin : ∀ x, φ (ℓ x) = φ c₀ + ∑ i, φ (c i) * (x i).toNat := by
    intro x
    simp only [hℓ, map_add, map_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have : c i * ((x i).toNat : ℝ) = ((x i).toNat : ℚ) • c i := by
      rw [Rat.smul_def]
      push_cast
      ring
    rw [this, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (φ c₀).den * ∏ i, (φ (c i)).den := ⟨_, rfl⟩
  have hDpos : 0 < D := by
    rw [hD]
    exact Nat.mul_pos (Rat.den_pos _) (Finset.prod_pos fun i _ => Rat.den_pos _)
  obtain ⟨n₀, hn₀⟩ := exists_int_mul (φ c₀) (D := D) (hD ▸ Dvd.intro _ rfl)
  have hdi : ∀ i, ∃ n : ℤ, (D : ℚ) * φ (c i) = n := fun i =>
    exists_int_mul _ (hD ▸ Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (mem_univ i)) _)
  choose n hn using hdi
  refine ⟨n₀, n, D, by exact_mod_cast hDpos, fun x => ?_⟩
  have hval : ((n₀ + ∑ i, n i * (x i).toNat : ℤ) : ℚ) = D * φ (ℓ x) := by
    rw [hlin, mul_add, mul_sum]
    push_cast
    rw [hn₀]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← hn i]
    ring
  have hD0 : (D : ℚ) ≠ 0 := by positivity
  constructor
  · rintro (h | h)
    · left
      have : φ (ℓ x) = 0 := by rw [show ℓ x = 0 from h, map_zero]
      have h2 : ((n₀ + ∑ i, n i * (x i).toNat : ℤ) : ℚ) = 0 := by rw [hval, this, mul_zero]
      exact_mod_cast h2
    · right
      have : φ (ℓ x) = 1 := by rw [show ℓ x = 1 from h, h1]
      have h2 : ((n₀ + ∑ i, n i * (x i).toNat : ℤ) : ℚ) = (D : ℚ) := by rw [hval, this, mul_one]
      exact_mod_cast h2
  · intro h
    by_contra hx
    have hb : x ∈ bad := by
      rw [hbad, mem_filter]
      exact ⟨mem_univ _, hx⟩
    have hne0 := hφ (ℓ x) (mem_union_left _ (mem_image_of_mem _ hb))
    have hne1 := hφ (ℓ x - 1) (mem_union_right _ (mem_image_of_mem _ hb))
    rw [map_sub, h1, sub_ne_zero] at hne1
    rcases h with h | h
    · have : (D : ℚ) * φ (ℓ x) = 0 := by rw [← hval]; exact_mod_cast h
      exact hne0 ((mul_eq_zero.mp this).resolve_left hD0)
    · have : (D : ℚ) * φ (ℓ x) = D := by rw [← hval]; exact_mod_cast h
      exact hne1 (mul_left_cancel₀ hD0 (this.trans (mul_one _).symm))

end FiniteMath.Verification.CubeSectionThresholds.Thr
