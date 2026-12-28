module

public import Review.ExpansionProjection.Cell

@[expose] public section

namespace RareZero.Projection

open Tikhomirov Tikhomirov.Compressible Tikhomirov.TheoremA Finset

noncomputable section

/-! # From a normal with prescribed image subspace to a pair of net points -/

def ProjectedLevel {m : ℕ} (V : Target m) (ρ L δ ν T : ℝ)
    {n : ℕ} (M : Fin m → Fin n → Option Bool) : Prop :=
  ∃ x ∈ Incomp n δ ν, WithLp.toLp 2 ((ternaryRealMat M).mulVec x) ∈ V ∧
    T / 2 ≤ ternaryThreshold ρ x L ∧ ternaryThreshold ρ x L ≤ T

theorem scaled_image {m n : ℕ} {K T τ : ℝ}
    (hK : 0 ≤ K) (hbase : (1 / 2 : ℝ) ^ n ≤ T) (hlo : T / 2 ≤ τ)
    (M : Fin m → Fin n → Option Bool) (hnorm : Bounded K M)
    (x : Fin n → ℝ) (hx : x ∈ sphere n) :
    l2norm ((ternaryRealMat M).mulVec ((Real.sqrt n / τ) • x)) ≤
       2 * K * n * 2 ^ n := by
  have hpos : 0 < τ :=
    lt_of_lt_of_le (by positivity : 0 < (1 / 2 : ℝ) ^ n / 2)
      ((div_le_div_of_nonneg_right hbase (by norm_num)).trans hlo)
  have hτ : 1 / τ ≤ 2 * 2 ^ n := by
    have h : (1 / 2 : ℝ) ^ n / 2 ≤ τ :=
      (div_le_div_of_nonneg_right hbase (by norm_num)).trans hlo
    refine (one_div_le_one_div_of_le (by positivity) h).trans (le_of_eq ?_)
    rw [div_pow, one_pow]
    field_simp
  apply (hnorm _).trans
  rw [l2norm_smul, mem_sphere_iff.mp hx, mul_one, abs_of_nonneg (by positivity)]
  calc K * Real.sqrt n * (Real.sqrt n / τ) = K * n * (1 / τ) := by
        rw [← mul_div_assoc, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
        ring
    _ ≤ K * n * (2 * 2 ^ n) := mul_le_mul_of_nonneg_left hτ (by positivity)
    _ = _ := by ring

theorem exists_cell {ρ L δ ν T L₄ K : ℝ} {m n : ℕ}
    (hn : 2 ≤ n) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L)
    (hδn : 1 / (n : ℝ) ≤ δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν)
    (hT : 0 < T) (hT2 : T ≤ ν / 2) (hK : 0 ≤ K)
    (hL₄ : 6 * L₄ ≤ (1 / 8 : ℝ) * L * ν)
    (V : Target m) (Z : Finset (EuclideanSpace ℝ (Fin m)))
    (hnet : ∀ z ∈ V, ‖z‖ ≤ 2 * K * n * 2 ^ n →
      ∃ z' ∈ Z, ‖z - z'‖ ≤ 4 * K * n)
    (hbase : (1 / 2 : ℝ) ^ n ≤ T)
    (M : Fin m → Fin n → Option Bool)
    (hnorm : ∀ z, l2norm ((ternaryRealMat M).mulVec z) ≤ K * Real.sqrt n * l2norm z)
    (hlevel : ProjectedLevel V ρ L δ ν T M) :
    ∃ σ ∈ Lattice5.sortPerms n,
      ∃ y ∈ netD ρ L₄ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T),
        ∃ z ∈ Z, Cell ρ (L * T / Real.sqrt n) K (zvec σ y) z M := by
  obtain ⟨x, hx, hker, hTl, hTu⟩ := hlevel
  obtain ⟨Y, hclose, _, hlev⟩ := ternary_scaledVector_exists hρ0 hρ1 (by omega) hL x
  obtain ⟨σ, hσ, hmem⟩ := rounded_box_permutation hn hδn hδ1 hν hT hx hTl hTu hclose
  have hz : zvec σ (fun i => Y (σ i)) = fun i => (Y i : ℝ) := by
    funext i
    simp only [zvec, Equiv.apply_symm_apply]
  refine ⟨σ, hσ, fun i => Y (σ i), ?_, ?_⟩
  · unfold netD
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨hmem, ?_⟩
    rw [ternaryLevy_perm ρ σ (fun i => (Y i : ℝ))]
    obtain ⟨N, hN, hN1, -, -, -⟩ := Lattice5.floor_facts hT hT2
    have hhalf := Lattice5.half_threshold_ge hT hT2
    rw [hN] at hhalf ⊢
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
    have h1 : L₄ / N ≤ (1 / 8 : ℝ) * L * (ν / (6 * N)) := by
      rw [div_le_iff₀ hNp]
      have he : (1 / 8 : ℝ) * L * (ν / (6 * N)) * N = (1 / 8 : ℝ) * L * ν / 6 := by
        field_simp
      rw [he]
      linarith only [hL₄]
    have h2 := mul_le_mul_of_nonneg_left (hhalf.trans hTl)
      (show 0 ≤ (1 / 8 : ℝ) * L by positivity)
    exact h1.trans (h2.trans hlev)
  · let a := Real.sqrt n / ternaryThreshold ρ x L
    let u := a • x
    let z : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((ternaryRealMat M).mulVec u)
    have hzV : z ∈ V := by
      dsimp only [z, u]
      rw [Matrix.mulVec_smul]
      exact V.smul_mem a hker
    have hzR : ‖z‖ ≤ 2 * K * n * 2 ^ n := by
      dsimp only [z]
      rw [← l2norm_eq_norm]
      exact scaled_image hK hbase hTl M hnorm x hx.1
    obtain ⟨z', hz', hd⟩ := hnet z hzV hzR
    refine ⟨z', hz', hnorm, u, ⟨scaled_small x (by omega) hρ0 hρ1 hL hTu, ?_⟩, ?_⟩
    · rw [hz]
      unfold l2norm
      apply Real.sqrt_le_sqrt
      calc ∑ i, (u - fun i => (Y i : ℝ)) i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
            sum_le_sum fun i _ => (sq_le_one_iff_abs_le_one _).mpr (hclose i)
        _ = (n : ℝ) := by simp
    · rw [l2norm_eq_norm]
      exact hd

end

end RareZero.Projection
