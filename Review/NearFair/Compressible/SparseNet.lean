module

public import Review.NearFair.Compressible.NetPoint
public import Review.Tikhomirov.Nets.Sparse

@[expose] public section

/-!
# Radius-two sparse-ball nets with the required `2ν` approximation radius

Normalizing a sparse approximant would enlarge the distance. Instead, cover
the radius-two ball in each coordinate subspace. The resulting net has at most
`choose(n,k) (5/ν)^k` points and approximates every vector in `Comp(n,δ,ν)`
within `2ν`, exactly the radius used by the net-point small-ball estimates.
-/

namespace NearFair.Compressible

open Finset Tikhomirov Tikhomirov.Nets

noncomputable section

theorem exists_sparse_ball_net_euclidean {n k : ℕ} (hk : k ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
      (N.card : ℝ) ≤ (n.choose k : ℝ) * (5 / ε) ^ k ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 2 →
        (univ.filter fun i => x i ≠ 0).card ≤ k → ∃ y ∈ N, ‖x - y‖ < ε := by
  classical
  have hbase : (1 : ℝ) ≤ 1 + 4 / ε := by
    have : (0 : ℝ) ≤ 4 / ε := by positivity
    linarith
  have hbase' : 1 + 4 / ε ≤ 5 / ε := by
    apply (le_div_iff₀ hε).mpr
    have he : (1 + 4 / ε) * ε = ε + 4 := by field_simp
    rw [he]
    linarith
  have key : ∀ J : Finset (Fin n), ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
      (N.card : ℝ) ≤ (5 / ε) ^ J.card ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 2 →
        (∀ i, i ∉ J → x i = 0) → ∃ y ∈ N, ‖x - y‖ < ε := by
    intro J
    obtain ⟨N, -, hcard, -, hnet⟩ := exists_net_of_mem (coordSubspace J) hε (by norm_num : (0 : ℝ) ≤ 2)
      {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 2 ∧ ∀ i, i ∉ J → x i = 0}
      (fun x hx => hx.2) (fun x hx => hx.1)
    refine ⟨N, ?_, fun x hx hs => hnet x ⟨hx, hs⟩⟩
    calc (N.card : ℝ) ≤ (1 + 4 / ε) ^ Module.finrank ℝ (coordSubspace J) := by
          simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using hcard
      _ ≤ (1 + 4 / ε) ^ J.card := pow_le_pow_right₀ hbase (finrank_coordSubspace_le J)
      _ ≤ (5 / ε) ^ J.card := pow_le_pow_left₀ (zero_le_one.trans hbase) hbase' _
  choose Nf hc hn using key
  refine ⟨(powersetCard k (univ : Finset (Fin n))).biUnion Nf, ?_, ?_⟩
  · have hcard : (((powersetCard k (univ : Finset (Fin n))).biUnion Nf).card : ℝ) ≤
        ∑ J ∈ powersetCard k (univ : Finset (Fin n)), ((Nf J).card : ℝ) := by
      exact_mod_cast (card_biUnion_le : ((powersetCard k (univ : Finset (Fin n))).biUnion Nf).card ≤
        ∑ J ∈ powersetCard k (univ : Finset (Fin n)), (Nf J).card)
    refine hcard.trans ?_
    calc (∑ J ∈ powersetCard k (univ : Finset (Fin n)), ((Nf J).card : ℝ))
        ≤ ∑ _J ∈ powersetCard k (univ : Finset (Fin n)), (5 / ε) ^ k := by
          apply sum_le_sum
          intro J hJ
          simpa only [(mem_powersetCard.mp hJ).2] using hc J
      _ = (n.choose k : ℝ) * (5 / ε) ^ k := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro x hx hs
    obtain ⟨J, hTJ, -, hJ⟩ := exists_subsuperset_card_eq
      (subset_univ (univ.filter fun i => x i ≠ 0)) hs (by simpa using hk)
    have hxJ : ∀ i, i ∉ J → x i = 0 := by
      intro i hi
      by_contra hne
      exact hi (hTJ (mem_filter.mpr ⟨mem_univ i, hne⟩))
    obtain ⟨y, hy, hxy⟩ := hn J x hx hxJ
    exact ⟨y, mem_biUnion.mpr ⟨J, mem_powersetCard.mpr ⟨subset_univ J, hJ⟩, hy⟩, hxy⟩

theorem exists_sparse_ball_net {n k : ℕ} (hk : k ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset (Fin n → ℝ), (N.card : ℝ) ≤ (n.choose k : ℝ) * (5 / ε) ^ k ∧
      ∀ x : Fin n → ℝ, l2norm x ≤ 2 → suppCard x ≤ k →
        ∃ y ∈ N, l2norm (x - y) < ε := by
  classical
  obtain ⟨N, hc, hn⟩ := exists_sparse_ball_net_euclidean hk hε hε1
  refine ⟨N.image (fun y => (WithLp.ofLp y : Fin n → ℝ)), ?_, ?_⟩
  · exact (Nat.cast_le.mpr card_image_le).trans hc
  · intro x hx hs
    obtain ⟨y, hy, hxy⟩ := hn (WithLp.toLp 2 x)
      (by simpa only [← Tikhomirov.Compressible.l2norm_eq_norm] using hx) hs
    refine ⟨WithLp.ofLp y, mem_image_of_mem _ hy, ?_⟩
    rw [Tikhomirov.Compressible.l2norm_eq_norm]
    exact hxy

/-- This actual sparse-ball net supplies the approximation used in P §4. -/
theorem exists_compressible_approximating_net {n : ℕ} {δ ν : ℝ}
    (hδ : δ ≤ 1) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ N : Finset (Fin n → ℝ),
      (N.card : ℝ) ≤ (n.choose ⌊δ * n⌋₊ : ℝ) * (5 / ν) ^ ⌊δ * n⌋₊ ∧
      ∀ x ∈ Comp n δ ν, ∃ y ∈ N, l2norm (x - y) ≤ 2 * ν := by
  have hk : ⌊δ * (n : ℝ)⌋₊ ≤ n :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg n) hδ)
  obtain ⟨N, hc, hn⟩ := exists_sparse_ball_net hk hν hν1
  refine ⟨N, hc, ?_⟩
  rintro x ⟨hxs, z, hzs, hxz⟩
  have hx1 : l2norm x = 1 := Tikhomirov.Compressible.mem_sphere_iff.mp hxs
  have hz2 : l2norm z ≤ 2 := by
    have hd := Tikhomirov.Compressible.abs_l2norm_sub_le x z
    rw [hx1] at hd
    have hdiff := (abs_le.mp (hd.trans hxz)).1
    linarith
  obtain ⟨y, hy, hzy⟩ := hn z hz2 (Nat.le_floor hzs)
  refine ⟨y, hy, ?_⟩
  have htri := Tikhomirov.Compressible.l2norm_triangle x z y
  linarith

end

end NearFair.Compressible
