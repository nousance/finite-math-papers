module

public import Review.Tikhomirov.Compressible.Bridge
public import Review.Tikhomirov.Nets.Sparse

@[expose] public section

/-!
# Nets inside sets of compressible vectors

The paper says (TeX 455-460): "a standard volumetric argument, together with
the definition of compressible vectors, implies that for any `ℓ ∈ ℤ` the set
`S_ℓ`" has "a Euclidean `(γ/(16 L) + 2 ν)`-net `𝒩_ℓ ⊂ S_ℓ` of cardinality at
most `C(n, ⌊δ n⌋) (C' L / γ)^{⌊δ n⌋}`". This file gives the argument, for an
arbitrary subset `S` of `Comp_n(δ, ν)` (`exists_comp_net`):

1. `exists_sparse_unit_near`: a vector of `Comp_n(δ, ν)`, `ν < 1`, is within
   `2 ν` of a *unit* vector with at most `⌊δ n⌋` nonzero coordinates (normalize
   the sparse approximant `y`: `|‖y‖₂ - 1| ≤ ν`);
2. `exists_sparse_net_plain`: the sparse unit vectors have an `η`-net of
   cardinality at most `C(n, k) (3/η)^k` (`Nets.exists_sparse_net_fin`,
   transported from `EuclideanSpace ℝ (Fin n)` to `Fin n → ℝ`);
3. `net_transfer`: if every point of `S` is within `ρ` of a finite set `N'`,
   then `S` contains a `2 ρ`-net of itself with at most `|N'|` points (choose
   one point of `S` near each point of `N'` that has one).

The resulting net is a `2 (2 ν + η)`-net contained in `S`. With `η = γ/(16 L)`
this is `γ/(8 L) + 4 ν`, twice the radius `γ/(16 L) + 2 ν` written in the
paper; the proof of Proposition 3.6 has room for the factor (`Prop36.lean`).
The paper's radius is obtained in the same way from an `η = γ/(32 L)`-net of
the ball of radius `1 + ν` in the sparse vectors, with a larger constant `C'`.
-/

namespace Tikhomirov.Compressible

noncomputable section

/-- Nets for sparse unit vectors, for plain functions: for `k ≤ n` and
`0 < η ≤ 1` there is a finite set `N` with at most `C(n, k) (3/η)^k` elements
such that every unit vector with at most `k` nonzero coordinates is at
distance `< η` from a point of `N`. -/
theorem exists_sparse_net_plain {n k : ℕ} (hk : k ≤ n) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ N : Finset (Fin n → ℝ), (N.card : ℝ) ≤ (n.choose k : ℝ) * (3 / η) ^ k ∧
      ∀ u ∈ sphere n, suppCard u ≤ k → ∃ y ∈ N, l2norm (u - y) < η := by
  classical
  obtain ⟨N, -, hcard, hnet⟩ := Nets.exists_sparse_net_fin (n := n) hk hη hη1
  refine ⟨N.image fun y : EuclideanSpace ℝ (Fin n) => (WithLp.ofLp y : Fin n → ℝ), ?_, ?_⟩
  · refine le_trans ?_ hcard
    exact_mod_cast Finset.card_image_le
  · intro u hu hk'
    have hmem : (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)) ∈ Nets.sparseSphere (Fin n) k := by
      refine ⟨?_, ?_⟩
      · rw [← l2norm_eq_norm]
        exact mem_sphere_iff.mp hu
      · unfold suppCard at hk'
        refine le_trans (Finset.card_le_card ?_) hk'
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact hi
    obtain ⟨y, hy, hlt⟩ := hnet _ hmem
    refine ⟨WithLp.ofLp y, Finset.mem_image_of_mem _ hy, ?_⟩
    have e : l2norm (u - WithLp.ofLp y)
        = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)) - y‖ := l2norm_eq_norm _
    rw [e]
    exact hlt

/-- A compressible vector is close to a sparse *unit* vector: if
`x ∈ Comp_n(δ, ν)` and `ν < 1`, there is a unit vector `u` with at most
`⌊δ n⌋` nonzero coordinates and `‖x - u‖₂ ≤ 2 ν`. -/
theorem exists_sparse_unit_near {n : ℕ} {δ ν : ℝ} (hν : ν < 1) {x : Fin n → ℝ}
    (hx : x ∈ Comp n δ ν) :
    ∃ u ∈ sphere n, suppCard u ≤ ⌊δ * n⌋₊ ∧ l2norm (x - u) ≤ 2 * ν := by
  obtain ⟨hxs, y, hy, hxy⟩ := hx
  have hx1 : l2norm x = 1 := mem_sphere_iff.mp hxs
  have hdiff : |l2norm x - l2norm y| ≤ l2norm (x - y) := abs_l2norm_sub_le x y
  rw [hx1] at hdiff
  have hd2 := abs_le.mp (hdiff.trans hxy)
  have hypos : 0 < l2norm y := by linarith [hd2.2]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (l2norm y)⁻¹ := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact inv_pos.mpr hypos
  have hcy : c * l2norm y = 1 := by
    rw [hc]
    exact inv_mul_cancel₀ hypos.ne'
  refine ⟨c • y, ?_, ?_, ?_⟩
  · rw [mem_sphere_iff, l2norm_smul, abs_of_pos hcpos, hcy]
  · have h1 : suppCard (c • y) ≤ suppCard y := by
      unfold suppCard
      refine Finset.card_le_card fun i hi => ?_
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, fun h0 => hi.2 ?_⟩
      rw [Pi.smul_apply, h0, smul_zero]
    exact h1.trans (Nat.le_floor hy)
  · have h2 : l2norm (y - c • y) = |1 - c| * l2norm y := by
      have e : y - c • y = (1 - c) • y := by
        rw [sub_smul, one_smul]
      rw [e, l2norm_smul]
    have h3 : |1 - c| * l2norm y = |l2norm y - 1| := by
      have e : (1 - c) * l2norm y = l2norm y - 1 := by
        rw [sub_mul, one_mul, hcy]
      rw [← e, abs_mul, abs_of_pos hypos]
    have h4 := l2norm_triangle x y (c • y)
    rw [h2, h3] at h4
    have h5 : |l2norm y - 1| ≤ ν := by
      rw [abs_sub_comm]
      exact hdiff.trans hxy
    linarith

/-- Transfer of a net into the set: if every point of `S` is within `ρ` of
the finite set `N'`, then `S` contains a finite subset `N` with at most
`|N'|` points such that every point of `S` is within `2 ρ` of `N`. -/
theorem net_transfer {n : ℕ} (S : Set (Fin n → ℝ)) (N' : Finset (Fin n → ℝ)) {ρ : ℝ}
    (h : ∀ x ∈ S, ∃ y ∈ N', l2norm (x - y) ≤ ρ) :
    ∃ N : Finset (Fin n → ℝ), (↑N : Set (Fin n → ℝ)) ⊆ S ∧ N.card ≤ N'.card ∧
      ∀ x ∈ S, ∃ x' ∈ N, l2norm (x - x') ≤ 2 * ρ := by
  classical
  have hch : ∀ y : Fin n → ℝ, ∃ z : Fin n → ℝ,
      (∃ x ∈ S, l2norm (x - y) ≤ ρ) → z ∈ S ∧ l2norm (z - y) ≤ ρ := by
    intro y
    by_cases hy : ∃ x ∈ S, l2norm (x - y) ≤ ρ
    · obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨x, fun _ => ⟨hx, hxy⟩⟩
    · exact ⟨y, fun h' => absurd h' hy⟩
  choose f hf using hch
  refine ⟨(N'.filter fun y => ∃ x ∈ S, l2norm (x - y) ≤ ρ).image f, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact (hf y (Finset.mem_filter.mp hy).2).1
  · exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := h x hx
    have hP : ∃ x ∈ S, l2norm (x - y) ≤ ρ := ⟨x, hx, hxy⟩
    refine ⟨f y, Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hy, hP⟩), ?_⟩
    have h1 := l2norm_triangle x y (f y)
    have h2 : l2norm (y - f y) = l2norm (f y - y) := l2norm_sub_comm _ _
    have h3 := (hf y hP).2
    linarith

/-- **Nets inside sets of compressible vectors** (TeX 455-460). Every subset
`S` of `Comp_n(δ, ν)`, with `δ ≤ 1` and `ν < 1`, contains for every
`η ∈ (0, 1]` a finite subset `N` with
`|N| ≤ C(n, ⌊δ n⌋) (3/η)^{⌊δ n⌋}` such that every point of `S` is within
`2 (2 ν + η)` of a point of `N`. -/
theorem exists_comp_net {n : ℕ} {δ ν η : ℝ} (hδ1 : δ ≤ 1) (hν : ν < 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (S : Set (Fin n → ℝ)) (hS : S ⊆ Comp n δ ν) :
    ∃ N : Finset (Fin n → ℝ), (↑N : Set (Fin n → ℝ)) ⊆ S ∧
      (N.card : ℝ) ≤ (n.choose ⌊δ * n⌋₊ : ℝ) * (3 / η) ^ ⌊δ * n⌋₊ ∧
      ∀ x ∈ S, ∃ x' ∈ N, l2norm (x - x') ≤ 2 * (2 * ν + η) := by
  have hk : ⌊δ * n⌋₊ ≤ n :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg n) hδ1)
  obtain ⟨N', hN'card, hN'net⟩ := exists_sparse_net_plain hk hη hη1
  obtain ⟨N, hNS, hNcard, hNnet⟩ := net_transfer S N' (ρ := 2 * ν + η) (fun x hx => by
    obtain ⟨u, hu, hsupp, hxu⟩ := exists_sparse_unit_near hν (hS hx)
    obtain ⟨y, hy, huy⟩ := hN'net u hu hsupp
    refine ⟨y, hy, ?_⟩
    have h1 := l2norm_triangle x u y
    linarith)
  have hNcard' : (N.card : ℝ) ≤ (N'.card : ℝ) := by exact_mod_cast hNcard
  exact ⟨N, hNS, hNcard'.trans hN'card, hNnet⟩

end

end Tikhomirov.Compressible
