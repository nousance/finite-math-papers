module

public import Review.NearFair.Compressible.Estimate

@[expose] public section

/-!
# Near-fair compressible-kernel bounds (P Proposition 4.3)

These statements concern the actual independent sign matrix and actual
compressible vectors. They have no probabilistic premise. The proof combines
the proved biased small-ball estimates, sparse-ball net, rounded shift grid,
tensorization, centered spectral-norm tail, and exponential bookkeeping.

Every fixed number of removed rows is allowed. The eventual threshold is
uniform in the bias and in all smaller sparsity parameters.
-/

namespace NearFair.Compressible

open Finset Tikhomirov TailSmallBall

noncomputable section

def HasCompressibleKernel {m n : ℕ} (δ ν : ℝ) (M : Fin m → Fin n → Bool) : Prop :=
  ∃ x ∈ Comp n δ ν, signAction M x = 0

def HasClassKernel {m n : ℕ} (K κ δ ν : ℝ) (M : Fin m → Fin n → Bool) : Prop :=
  ∃ x ∈ Comp n δ ν, (ClassI K ν x ∨ ClassII K κ ν x) ∧ signAction M x = 0

theorem nu_bounds {K κ ν : ℝ} (hK : 1 ≤ K) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hν : ν = κ / (4000 * K)) : 0 < ν ∧ ν ≤ 1 := by
  have hK0 : 0 < K := by linarith
  rw [hν]
  constructor
  · positivity
  · apply (div_le_one (by positivity)).mpr
    linarith

theorem compressible_kernel_finite {p K κ ν δ : ℝ}
    (hp0 : (99 : ℝ) / 200 ≤ p) (hp1 : p ≤ (101 : ℝ) / 200)
    (hK : 64 ≤ K) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hν : ν = κ / (4000 * K))
    (hδ : δ ≤ sparsity ν) (m n : ℕ) (hshape : n ≤ 2 * m) :
    prob (bernMat p (Fin m) (Fin n)) (HasCompressibleKernel δ ν) ≤
      (1 / 4 : ℝ) ^ m + (4 * (n : ℝ) + 3) * Real.exp ((n : ℝ) / 10000) *
        ((283 : ℝ) / 500) ^ m := by
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨hν0, hν1⟩ := nu_bounds hK1 hκ hκ1 hν
  have hsmall : ∀ x ∈ Comp n δ ν, ∀ y : Fin n → ℝ,
      l2norm (x - y) ≤ 2 * ν → signLevy p y (22 * K * ν) ≤ (101 : ℝ) / 200 := by
    intro x hx y hxy
    exact (unit_net_point hp0 hp1 hK1 hκ hκ1 hν x y
      (Tikhomirov.Compressible.mem_sphere_iff.mp hx.1) hxy).trans
        (max_le hp1 (by linarith))
  have h := kernel_subset_prob_le (m := m) (by linarith) (by linarith) hK1 hν0 hν1
    (by norm_num : (0 : ℝ) < 101 / 200) (sparsity_le_one hν0)
    (Comp n δ ν) (comp_mono_sparsity hδ n) hsmall
  have hn := centeredNorm_failure_le_quarter_of_ge (p := p) (by linarith) (by linarith) hK m n hshape
  have hc := sparse_net_cost_exp hν0 n
  have hp := pow_le_pow_left₀ (tensorBase_nonneg (by norm_num : (0 : ℝ) ≤ 101 / 200))
    tensorBase_coarse_le m
  have ht : (4 * (n : ℝ) + 3) *
      ((n.choose ⌊sparsity ν * n⌋₊ : ℝ) * (5 / ν) ^ ⌊sparsity ν * n⌋₊) *
      tensorBase ((101 : ℝ) / 200) ^ m ≤
      (4 * (n : ℝ) + 3) * Real.exp ((n : ℝ) / 10000) * ((283 : ℝ) / 500) ^ m :=
    mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hp
      (pow_nonneg (tensorBase_nonneg (by norm_num)) m) (by positivity)
  exact h.trans (add_le_add hn ht)

theorem class_kernel_finite {p K κ ν δ : ℝ}
    (hp0 : (99 : ℝ) / 200 ≤ p) (hp1 : p ≤ (101 : ℝ) / 200)
    (hK : 64 ≤ K) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hν : ν = κ / (4000 * K))
    (hδ : δ ≤ sparsity ν) (m n : ℕ) (hshape : n ≤ 2 * m) :
    prob (bernMat p (Fin m) (Fin n)) (HasClassKernel K κ δ ν) ≤
      (1 / 4 : ℝ) ^ m + (4 * (n : ℝ) + 3) * Real.exp ((n : ℝ) / 10000) *
        ((109 : ℝ) / 250) ^ m := by
  classical
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨hν0, hν1⟩ := nu_bounds hK1 hκ hκ1 hν
  let S : Set (Fin n → ℝ) := {x | x ∈ Comp n δ ν ∧ (ClassI K ν x ∨ ClassII K κ ν x)}
  have hS : S ⊆ Comp n (sparsity ν) ν := fun x hx => comp_mono_sparsity hδ n hx.1
  have hsmall : ∀ x ∈ S, ∀ y : Fin n → ℝ,
      l2norm (x - y) ≤ 2 * ν → signLevy p y (22 * K * ν) ≤ (483 : ℝ) / 1250 := by
    intro x hx y hxy
    exact (classI_or_II_net_point hp0 hp1 hK1 hκ hν x y hxy hx.2).trans
      (nearFair_numeric_bounds hp0 hp1).2.1.le
  have h := kernel_subset_prob_le (m := m) (by linarith) (by linarith) hK1 hν0 hν1
    (by norm_num : (0 : ℝ) < 483 / 1250) (sparsity_le_one hν0) S hS hsmall
  have hn := centeredNorm_failure_le_quarter_of_ge (p := p) (by linarith) (by linarith) hK m n hshape
  have hc := sparse_net_cost_exp hν0 n
  have hp := pow_le_pow_left₀ (tensorBase_nonneg (by norm_num : (0 : ℝ) ≤ 483 / 1250))
    tensorBase_class_le m
  have ht : (4 * (n : ℝ) + 3) *
      ((n.choose ⌊sparsity ν * n⌋₊ : ℝ) * (5 / ν) ^ ⌊sparsity ν * n⌋₊) *
      tensorBase ((483 : ℝ) / 1250) ^ m ≤
      (4 * (n : ℝ) + 3) * Real.exp ((n : ℝ) / 10000) * ((109 : ℝ) / 250) ^ m :=
    mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hp
      (pow_nonneg (tensorBase_nonneg (by norm_num)) m) (by positivity)
  have he : (fun M : Fin m → Fin n → Bool => ∃ x ∈ S, signAction M x = 0) =
      HasClassKernel K κ δ ν := by
    funext M
    apply propext
    constructor
    · rintro ⟨x, hx, hx0⟩
      exact ⟨x, hx.1, hx.2, hx0⟩
    · rintro ⟨x, hx, hxclass, hx0⟩
      exact ⟨x, ⟨hx, hxclass⟩, hx0⟩
  rw [he] at h
  exact h.trans (add_le_add hn ht)

/-- Proposition 4.3 with every fixed rectangular deficit. Both bounds are
uniform in `p`, and in every sparsity parameter no larger than the explicit
positive `sparsity ν`. -/
theorem exists_compressible_kernel_bounds (d : ℕ) :
    ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → n ≤ m + d →
      ∀ p K κ ν δ : ℝ, (99 : ℝ) / 200 ≤ p → p ≤ (101 : ℝ) / 200 →
      64 ≤ K → 0 < κ → κ ≤ 1 → ν = κ / (4000 * K) → δ ≤ sparsity ν →
      prob (bernMat p (Fin m) (Fin n)) (HasCompressibleKernel δ ν) ≤ ((57 : ℝ) / 100) ^ m ∧
      prob (bernMat p (Fin m) (Fin n)) (HasClassKernel K κ δ ν) ≤ ((9 : ℝ) / 20) ^ m := by
  obtain ⟨m₁, hm₁⟩ := net_polynomial_remainder
    (by norm_num : (0 : ℝ) < 283 / 500)
    (by norm_num : (5001 : ℝ) / 5000 * (283 / 500) < 57 / 100)
    (by norm_num : (1 : ℝ) / 4 < 57 / 100) d
  obtain ⟨m₂, hm₂⟩ := net_polynomial_remainder
    (by norm_num : (0 : ℝ) < 109 / 250)
    (by norm_num : (5001 : ℝ) / 5000 * (109 / 250) < 9 / 20)
    (by norm_num : (1 : ℝ) / 4 < 9 / 20) d
  refine ⟨max d (max m₁ m₂), ?_⟩
  intro m n hm hn p K κ ν δ hp0 hp1 hK hκ hκ1 hν hδ
  have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hm2 : m₂ ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
  have hmd : d ≤ m := le_trans (le_max_left _ _) hm
  have hshape : n ≤ 2 * m := by omega
  constructor
  · exact (compressible_kernel_finite hp0 hp1 hK hκ hκ1 hν hδ m n hshape).trans
      (hm₁ m n hm1 hn)
  · exact (class_kernel_finite hp0 hp1 hK hκ hκ1 hν hδ m n hshape).trans
      (hm₂ m n hm2 hn)

end

end NearFair.Compressible
