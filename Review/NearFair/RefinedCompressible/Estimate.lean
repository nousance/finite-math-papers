module

public import Review.NearFair.RefinedCompressible.SmallBall
public import Review.NearFair.RefinedCompressible.Numeric

@[expose] public section

/-! # Refined finite and eventual compressible-kernel estimates -/

namespace NearFair.RefinedCompressible

open Finset Tikhomirov Compressible TailSmallBall

noncomputable section

theorem kernel_subset_finite {p A ε K ν ρ δ a : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hA : 0 < A) (hε : 0 < ε) (hε1 : ε < 1)
    (hK : 64 ≤ K) (hν : 0 < ν) (hν1 : ν ≤ 1) (hρ : 0 < ρ)
    (hδ : δ ≤ sparsity ν) (hbase : tensorBase ε ρ ≤ a)
    (hgeom : 2 * K + 1 ≤ A * K * Real.sqrt ε)
    {m n : ℕ} (hshape : n ≤ 2 * m) (S : Set (Fin n → ℝ))
    (hS : S ⊆ Comp n δ ν)
    (hsmall : ∀ x ∈ S, ∀ y : Fin n → ℝ, l2norm (x - y) ≤ 2 * ν →
      signLevy p y (A * K * ν) ≤ ρ) :
    prob (bernMat p (Fin m) (Fin n)) (fun M => ∃ x ∈ S, signAction M x = 0) ≤
      (1 / 4 : ℝ) ^ m + (4 * (n : ℝ) + 3) * Real.exp ((n : ℝ) / 10000) * a ^ m := by
  have hS' : S ⊆ Comp n (sparsity ν) ν := fun _ hx => comp_mono_sparsity hδ n (hS hx)
  have h := kernel_subset_prob_le (m := m) hp0 hp1 hA hε hε1 (by linarith) hν hν1
    hρ (sparsity_le_one hν) hgeom S hS' hsmall
  have hn := centeredNorm_failure_le_quarter_of_ge hp0 hp1 hK m n hshape
  have hc := sparse_net_cost_exp hν n
  have hp := pow_le_pow_left₀ (tensorBase_nonneg hε hρ.le) hbase m
  have ht : (4 * (n : ℝ) + 3) *
      ((n.choose ⌊sparsity ν * n⌋₊ : ℝ) * (5 / ν) ^ ⌊sparsity ν * n⌋₊) *
      tensorBase ε ρ ^ m ≤
      (4 * (n : ℝ) + 3) * Real.exp ((n : ℝ) / 10000) * a ^ m :=
    mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hp
      (pow_nonneg (tensorBase_nonneg hε hρ.le) m) (by positivity)
  exact h.trans (add_le_add hn ht)

theorem refined_nu_bounds {K ν : ℝ} (hK : 64 ≤ K) (hν0 : 0 < ν)
    (hν : ν ≤ 1 / (10000 * K)) :
    ν ≤ 1 / 200 ∧ 0 < 65 * K * ν ∧ 65 * K * ν ≤ 1 / 100 := by
  have hK0 : 0 < K := by linarith
  have hKν : K * ν ≤ 1 / 10000 := by
    have h := (le_div_iff₀ (show 0 < 10000 * K by positivity)).mp hν
    nlinarith
  have hνK : ν ≤ K * ν := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ K by linarith) hν0.le
  refine ⟨by linarith, by positivity, by linarith⟩

theorem refined_compressible_kernel_finite {p K ν δ : ℝ}
    (hp0 : (499 : ℝ) / 1000 ≤ p) (hp1 : p ≤ (501 : ℝ) / 1000)
    (hK : 64 ≤ K) (hν : 0 < ν) (hν1 : ν ≤ 1 / (10000 * K))
    (hδ : δ ≤ sparsity ν) (m n : ℕ) (hshape : n ≤ 2 * m) :
    prob (bernMat p (Fin m) (Fin n)) (HasCompressibleKernel δ ν) ≤
      (1 / 4 : ℝ) ^ m + (4 * (n : ℝ) + 3) * Real.exp ((n : ℝ) / 10000) *
        ((253 : ℝ) / 500) ^ m := by
  obtain ⟨hν200, hr0, hr1⟩ := refined_nu_bounds hK hν hν1
  apply kernel_subset_finite (A := 65) (ε := 1 / 1000) (ρ := 501 / 1000)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    hK hν (by linarith) (by norm_num) hδ tensorBase_refined_coarse_le
    (geometry_thousand hK) hshape (Comp n δ ν) (Set.Subset.refl _)
  intro x hx y hxy
  exact (unit_net_point_small_radius (by linarith) (by linarith) hν200 hr0 hr1 x y
    (Tikhomirov.Compressible.mem_sphere_iff.mp hx.1) hxy).trans (max_le hp1 (by linarith))

/-- A closed coarse estimate strong enough for the third-scale fixed-span argument.
The threshold is uniform in the bias, norm cutoff, radius, and smaller sparsity. -/
theorem exists_refined_compressible_bound (d : ℕ) :
    ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → n ≤ m + d →
      ∀ p K ν δ : ℝ, (499 : ℝ) / 1000 ≤ p → p ≤ (501 : ℝ) / 1000 →
      64 ≤ K → 0 < ν → ν ≤ 1 / (10000 * K) → δ ≤ sparsity ν →
      prob (bernMat p (Fin m) (Fin n)) (HasCompressibleKernel δ ν) ≤ ((51 : ℝ) / 100) ^ m := by
  obtain ⟨m₁, hm₁⟩ := net_polynomial_remainder
    (by norm_num : (0 : ℝ) < 253 / 500)
    (by norm_num : (5001 : ℝ) / 5000 * (253 / 500) < 51 / 100)
    (by norm_num : (1 : ℝ) / 4 < 51 / 100) d
  refine ⟨max d m₁, ?_⟩
  intro m n hm hn p K ν δ hp0 hp1 hK hν hν1 hδ
  have hm1 : m₁ ≤ m := (le_max_right _ _).trans hm
  have hmd : d ≤ m := (le_max_left _ _).trans hm
  have hshape : n ≤ 2 * m := by omega
  exact (refined_compressible_kernel_finite hp0 hp1 hK hν hν1 hδ m n hshape).trans
    (hm₁ m n hm1 hn)

end

end NearFair.RefinedCompressible
