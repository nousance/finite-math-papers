module

public import Review.NearFair.RefinedCompressible.Estimate
public import Review.NearFair.RefinedCompressible.Trichotomy

@[expose] public section

/-! # Closed second- and third-scale compressible class bounds -/

namespace NearFair.RefinedCompressible

open Finset Tikhomirov Compressible TailSmallBall

noncomputable section

def HasScaleABKernel {m n : ℕ} (M : ℕ) (K δ : ℝ) (W : Fin m → Fin n → Bool) : Prop :=
  ∃ x ∈ Comp n δ (scaleNu K M), (ScaleA M K x ∨ ScaleB M K x) ∧ signAction W x = 0

theorem scaleNu_le_one {K : ℝ} (hK : 64 ≤ K) (M : ℕ) : scaleNu K M ≤ 1 := by
  obtain ⟨_, hlambda, _, _⟩ := scale_parameters hK
  have h := scaleNu_le_tail hK (Nat.zero_le M)
  simp only [pow_zero, mul_one] at h
  refine h.trans ?_
  apply (div_le_one (show 0 < 1000 * K by linarith)).mpr
  linarith

theorem seven_scale_small_ball {p K : ℝ} (hp0 : (99 : ℝ) / 200 ≤ p)
    (hp1 : p ≤ (101 : ℝ) / 200) (hK : 64 ≤ K) {n : ℕ}
    (x y : Fin n → ℝ) (hclass : ScaleA 7 K x ∨ ScaleB 7 K x)
    (hd : l2norm (x - y) ≤ 2 * scaleNu K 7) :
    signLevy p y (22 * K * scaleNu K 7) ≤ (733 : ℝ) / 2500 := by
  rcases hclass with hA | hB
  · have h := scaleA_small_ball (p := p) (by linarith) (by linarith) hK (by norm_num : 0 < 7) x y hA hd
    norm_num [Nat.choose] at h
    exact h.trans (seven_coordinate_rate hp0 hp1)
  · exact (scaleB_small_ball hp0 hp1 hK 7 x y hB hd).trans (by norm_num)

theorem nine_scale_small_ball {p K : ℝ} (hp0 : (499 : ℝ) / 1000 ≤ p)
    (hp1 : p ≤ (501 : ℝ) / 1000) (hK : 64 ≤ K) {n : ℕ}
    (x y : Fin n → ℝ) (hclass : ScaleA 9 K x ∨ ScaleB 9 K x)
    (hd : l2norm (x - y) ≤ 2 * scaleNu K 9) :
    signLevy p y (22 * K * scaleNu K 9) ≤ (1253 : ℝ) / 5000 := by
  rcases hclass with hA | hB
  · have h := scaleA_small_ball (p := p) (by linarith) (by linarith) hK (by norm_num : 0 < 9) x y hA hd
    norm_num [Nat.choose] at h
    exact h.trans (nine_coordinate_rate hp0 hp1)
  · exact (scaleB_small_ball (p := p) (by linarith) (by linarith) hK 9 x y hB hd).trans (by norm_num)

theorem scaleAB_kernel_finite {p K δ ρ a : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 64 ≤ K) (M : ℕ) (hρ : 0 < ρ) (hδ : δ ≤ sparsity (scaleNu K M))
    (hbase : tensorBase (1 / 100) ρ ≤ a) {m n : ℕ} (hshape : n ≤ 2 * m)
    (hsmall : ∀ x y : Fin n → ℝ, (ScaleA M K x ∨ ScaleB M K x) →
      l2norm (x - y) ≤ 2 * scaleNu K M → signLevy p y (22 * K * scaleNu K M) ≤ ρ) :
    prob (bernMat p (Fin m) (Fin n)) (HasScaleABKernel M K δ) ≤
      (1 / 4 : ℝ) ^ m + (4 * (n : ℝ) + 3) * Real.exp ((n : ℝ) / 10000) * a ^ m := by
  let S : Set (Fin n → ℝ) := {x | x ∈ Comp n δ (scaleNu K M) ∧ (ScaleA M K x ∨ ScaleB M K x)}
  have h := kernel_subset_finite hp0 hp1 (by norm_num : (0 : ℝ) < 22)
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (1 : ℝ) / 100 < 1)
    hK (scaleNu_pos hK M) (scaleNu_le_one hK M) hρ hδ hbase (geometry_hundred hK)
    hshape S (fun _ hx => hx.1) (fun x hx y hd => hsmall x y hx.2 hd)
  have he : (fun W : Fin m → Fin n → Bool => ∃ x ∈ S, signAction W x = 0) =
      HasScaleABKernel M K δ := by
    funext W
    apply propext
    constructor
    · rintro ⟨x, hx, hx0⟩
      exact ⟨x, hx.1, hx.2, hx0⟩
    · rintro ⟨x, hx, hclass, hx0⟩
      exact ⟨x, ⟨hx, hclass⟩, hx0⟩
  rwa [he] at h

/-- S2 Proposition 3.1, strengthened to every fixed rectangular deficit. -/
theorem exists_second_scale_kernel_bound (d : ℕ) :
    ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → n ≤ m + d →
      ∀ p K δ : ℝ, (99 : ℝ) / 200 ≤ p → p ≤ (101 : ℝ) / 200 →
      64 ≤ K → δ ≤ sparsity (scaleNu K 7) →
      prob (bernMat p (Fin m) (Fin n)) (HasScaleABKernel 7 K δ) ≤ ((67 : ℝ) / 200) ^ m := by
  obtain ⟨m₁, hm₁⟩ := net_polynomial_remainder
    (by norm_num : (0 : ℝ) < 63 / 200)
    (by norm_num : (5001 : ℝ) / 5000 * (63 / 200) < 67 / 200)
    (by norm_num : (1 : ℝ) / 4 < 67 / 200) d
  refine ⟨max d m₁, ?_⟩
  intro m n hm hn p K δ hp0 hp1 hK hδ
  have hm1 : m₁ ≤ m := (le_max_right _ _).trans hm
  have hmd : d ≤ m := (le_max_left _ _).trans hm
  have hshape : n ≤ 2 * m := by omega
  exact (scaleAB_kernel_finite (by linarith) (by linarith) hK 7
    (by norm_num : (0 : ℝ) < 733 / 2500) hδ tensorBase_second_le hshape
    (seven_scale_small_ball hp0 hp1 hK)).trans (hm₁ m n hm1 hn)

/-- S3 Proposition 3.1, with the spread-out tail supplied by proved Rogozin. -/
theorem exists_third_scale_kernel_bound (d : ℕ) :
    ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → n ≤ m + d →
      ∀ p K δ : ℝ, (499 : ℝ) / 1000 ≤ p → p ≤ (501 : ℝ) / 1000 →
      64 ≤ K → δ ≤ sparsity (scaleNu K 9) →
      prob (bernMat p (Fin m) (Fin n)) (HasScaleABKernel 9 K δ) ≤ ((69 : ℝ) / 250) ^ m := by
  obtain ⟨m₁, hm₁⟩ := net_polynomial_remainder
    (by norm_num : (0 : ℝ) < 27 / 100)
    (by norm_num : (5001 : ℝ) / 5000 * (27 / 100) < 69 / 250)
    (by norm_num : (1 : ℝ) / 4 < 69 / 250) d
  refine ⟨max d m₁, ?_⟩
  intro m n hm hn p K δ hp0 hp1 hK hδ
  have hm1 : m₁ ≤ m := (le_max_right _ _).trans hm
  have hmd : d ≤ m := (le_max_left _ _).trans hm
  have hshape : n ≤ 2 * m := by omega
  exact (scaleAB_kernel_finite (by linarith) (by linarith) hK 9
    (by norm_num : (0 : ℝ) < 1253 / 5000) hδ tensorBase_third_le hshape
    (nine_scale_small_ball hp0 hp1 hK)).trans (hm₁ m n hm1 hn)

end

end NearFair.RefinedCompressible
