module

public import Review.Tikhomirov.Nets.Net
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Nets for sparse unit vectors (N3)

Deterministic net bound for sparse vectors, for Tikhomirov, "Singularity of
random Bernoulli matrices". Nothing here is probabilistic.

* `coordSubspace J`: the subspace of `EuclideanSpace ℝ ι` of vectors vanishing
  outside the finite set `J` of coordinates; `finrank_coordSubspace_le` bounds
  its dimension by `J.card`.
* `sparseSphere ι k`: the unit vectors of `EuclideanSpace ℝ ι` with at most
  `k` nonzero coordinates.
* `exists_sparse_net`: for `k ≤ card ι` and `0 < ε ≤ 1` the set
  `sparseSphere ι k` contains a finite `N` with
  `N.card ≤ (card ι).choose k * (3 / ε) ^ k` such that every point of
  `sparseSphere ι k` is at distance `< ε` from a point of `N`.
  `exists_sparse_net_fin` is the case `ι = Fin n`.

The net is the union, over the supports `J` with exactly `k` elements, of nets
(from `exists_net_of_mem`) of the unit vectors supported in `J`; the relevant
dimension is that of `coordSubspace J`.
-/

namespace Tikhomirov.Nets

open Module

variable {ι : Type*} [Fintype ι]

/-- The coordinate subspace of vectors of `EuclideanSpace ℝ ι` that vanish
outside `J`. -/
def coordSubspace (J : Finset ι) : Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {x | ∀ i, i ∉ J → x i = 0}
  add_mem' := by
    intro a b ha hb i hi
    rw [PiLp.add_apply, ha i hi, hb i hi, add_zero]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c x hx i hi
    rw [PiLp.smul_apply, hx i hi, smul_zero]

omit [Fintype ι] in
theorem mem_coordSubspace {J : Finset ι} {x : EuclideanSpace ℝ ι} :
    x ∈ coordSubspace J ↔ ∀ i, i ∉ J → x i = 0 :=
  Iff.rfl

/-- The coordinate subspace of `J` has dimension at most `J.card` (restriction
to the coordinates in `J` is injective on it). -/
theorem finrank_coordSubspace_le (J : Finset ι) : finrank ℝ (coordSubspace J) ≤ J.card := by
  let f : coordSubspace J →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun x j => (x : EuclideanSpace ℝ ι) j
      map_add' := fun x y => by
        funext j
        rfl
      map_smul' := fun c x => by
        funext j
        rfl }
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ J
    · exact congrFun hxy ⟨i, hi⟩
    · rw [mem_coordSubspace.1 x.2 i hi, mem_coordSubspace.1 y.2 i hi]
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h

/-- The unit vectors of `EuclideanSpace ℝ ι` with at most `k` nonzero
coordinates. -/
def sparseSphere (ι : Type*) [Fintype ι] (k : ℕ) : Set (EuclideanSpace ℝ ι) :=
  {x | ‖x‖ = 1 ∧ (Finset.univ.filter fun i => x i ≠ 0).card ≤ k}

theorem mem_sparseSphere {k : ℕ} {x : EuclideanSpace ℝ ι} :
    x ∈ sparseSphere ι k ↔ ‖x‖ = 1 ∧ (Finset.univ.filter fun i => x i ≠ 0).card ≤ k :=
  Iff.rfl

/-- A unit vector vanishing outside a set `J` of `k` coordinates is in
`sparseSphere ι k`. -/
theorem mem_sparseSphere_of_support {k : ℕ} {x : EuclideanSpace ℝ ι} (hx : ‖x‖ = 1)
    {J : Finset ι} (hJ : J.card ≤ k) (hxJ : ∀ i, i ∉ J → x i = 0) : x ∈ sparseSphere ι k := by
  refine ⟨hx, le_trans (Finset.card_le_card ?_) hJ⟩
  intro i hi
  by_contra hiJ
  exact (Finset.mem_filter.1 hi).2 (hxJ i hiJ)

/-- **Nets for sparse unit vectors.** For `k ≤ card ι` and `0 < ε ≤ 1`, the
set of unit vectors of `EuclideanSpace ℝ ι` with at most `k` nonzero
coordinates contains a finite set `N` with
`N.card ≤ (card ι).choose k * (3 / ε) ^ k` such that every such vector is at
distance `< ε` from a point of `N`. -/
theorem exists_sparse_net (ι : Type*) [Fintype ι] {k : ℕ} (hk : k ≤ Fintype.card ι) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset (EuclideanSpace ℝ ι), (↑N : Set (EuclideanSpace ℝ ι)) ⊆ sparseSphere ι k ∧
      (N.card : ℝ) ≤ ((Fintype.card ι).choose k : ℝ) * (3 / ε) ^ k ∧
      ∀ x ∈ sparseSphere ι k, ∃ y ∈ N, ‖x - y‖ < ε := by
  classical
  have h1 : (1 : ℝ) ≤ 1 + 2 / ε := by
    have : (0 : ℝ) ≤ 2 / ε := div_nonneg zero_le_two hε.le
    linarith
  have key : ∀ J : Finset ι, ∃ N : Finset (EuclideanSpace ℝ ι),
      (∀ y ∈ N, ‖y‖ = 1 ∧ ∀ i, i ∉ J → y i = 0) ∧ (N.card : ℝ) ≤ (3 / ε) ^ J.card ∧
      ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 → (∀ i, i ∉ J → x i = 0) → ∃ y ∈ N, ‖x - y‖ < ε := by
    intro J
    obtain ⟨N, hNS, hNcard, -, hNnet⟩ := exists_net_of_mem (coordSubspace J) hε zero_le_one
      {x : EuclideanSpace ℝ ι | ‖x‖ = 1 ∧ ∀ i, i ∉ J → x i = 0} (fun x hx => hx.2)
      (fun x hx => le_of_eq hx.1)
    refine ⟨N, fun y hy => hNS (Finset.mem_coe.2 hy), ?_, fun x hx1 hx2 => hNnet x ⟨hx1, hx2⟩⟩
    rw [mul_one] at hNcard
    calc (N.card : ℝ) ≤ (1 + 2 / ε) ^ finrank ℝ (coordSubspace J) := hNcard
      _ ≤ (1 + 2 / ε) ^ J.card := pow_le_pow_right₀ h1 (finrank_coordSubspace_le J)
      _ ≤ (3 / ε) ^ J.card :=
        pow_le_pow_left₀ (zero_le_one.trans h1) (one_add_two_div_le hε hε1) _
  choose Nf hNf1 hNf2 hNf3 using key
  refine ⟨(Finset.powersetCard k Finset.univ).biUnion Nf, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨J, hJ, hyJ⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hy)
    exact mem_sparseSphere_of_support (hNf1 J y hyJ).1 (le_of_eq (Finset.mem_powersetCard.1 hJ).2)
      (hNf1 J y hyJ).2
  · have hnat : ((Finset.powersetCard k Finset.univ).biUnion Nf).card ≤
        ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset ι), (Nf J).card :=
      Finset.card_biUnion_le
    have hcast : (((Finset.powersetCard k Finset.univ).biUnion Nf).card : ℝ) ≤
        ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset ι), ((Nf J).card : ℝ) := by
      exact_mod_cast hnat
    refine hcast.trans ?_
    have hsum : ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset ι), ((Nf J).card : ℝ) ≤
        ∑ _J ∈ Finset.powersetCard k (Finset.univ : Finset ι), (3 / ε) ^ k := by
      refine Finset.sum_le_sum fun J hJ => ?_
      have := hNf2 J
      rwa [(Finset.mem_powersetCard.1 hJ).2] at this
    refine hsum.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
  · intro x hx
    obtain ⟨J, hTJ, -, hJ⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (Finset.univ.filter fun i => x i ≠ 0)) hx.2
      (by rwa [Finset.card_univ])
    have hxJ : ∀ i, i ∉ J → x i = 0 := by
      intro i hi
      by_contra hne
      exact hi (hTJ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩))
    obtain ⟨y, hy, hxy⟩ := hNf3 J x hx.1 hxJ
    exact ⟨y, Finset.mem_biUnion.2 ⟨J, Finset.mem_powersetCard.2 ⟨Finset.subset_univ J, hJ⟩, hy⟩,
      hxy⟩

/-- Nets for sparse unit vectors of `EuclideanSpace ℝ (Fin n)`: for `k ≤ n`
and `0 < ε ≤ 1`, cardinality at most `n.choose k * (3 / ε) ^ k`. -/
theorem exists_sparse_net_fin {n k : ℕ} (hk : k ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
      (↑N : Set (EuclideanSpace ℝ (Fin n))) ⊆ sparseSphere (Fin n) k ∧
      (N.card : ℝ) ≤ (n.choose k : ℝ) * (3 / ε) ^ k ∧
      ∀ x ∈ sparseSphere (Fin n) k, ∃ y ∈ N, ‖x - y‖ < ε := by
  have h := exists_sparse_net (Fin n) (k := k) (by rwa [Fintype.card_fin]) hε hε1
  rwa [Fintype.card_fin] at h

end Tikhomirov.Nets
