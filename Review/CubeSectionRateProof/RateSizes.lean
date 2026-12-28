module

public import Review.CubeSectionRateProof.RateFinal
public import Review.CubeSectionProof.Sparsity
public import Review.CubeSectionThresholdProof.IntegerTests

@[expose] public section
/-! # The rate for sizes of sections -/

noncomputable section
namespace CubeRate
open Finset Filter Module
open scoped Classical Topology

lemma toNat_sum {k : ℕ} (c : Fin k → ℝ) (x : Finset (Fin k)) :
    ∑ i, c i * ((decide (i ∈ x)).toNat : ℝ) = ∑ i ∈ x, c i := by
  rw [← sum_subset (subset_univ x) (fun i _ hi => by simp [hi])]
  exact sum_congr rfl fun i hi => by simp [hi]

lemma mem_sols {ι J : Type*} [Fintype ι] (a : J → ι → ℚ) (b : J → ℚ) (x : Finset ι) :
    x ∈ sols a b ↔ ∀ j, b j + ∑ i ∈ x, a j i = 0 ∨ b j + ∑ i ∈ x, a j i = 1 := by
  simp [sols]

/-- Every size of a section counts the solutions of rational tests. -/
lemma sizes_tests {k a : ℕ} (h : a ∈ CubeSections.sizes k) :
    ∃ (J : Type) (_ : Fintype J) (A : J → Fin k → ℚ) (b : J → ℚ), a = #(sols A b) := by
  obtain ⟨n, V, o, hV, rfl⟩ := h
  obtain ⟨I, _, coord, e, he, hI⟩ := CubeSections.project V
  obtain ⟨a, b, hab⟩ := CubeSections.coordinates V o coord e he
  let σ : Fin k ≃ I := (Fintype.equivFinOfCardEq (hI.trans hV)).symm
  have hint : ∀ j, ∃ (d₀ : ℤ) (d : Fin k → ℤ) (e : ℤ), 1 ≤ e ∧ ∀ x : Finset (Fin k),
      (b j + ∑ i ∈ x, a j (σ i) = 0 ∨ b j + ∑ i ∈ x, a j (σ i) = 1) ↔
      ((d₀:ℝ) + ∑ i ∈ x, (d i : ℝ) = 0 ∨ (d₀:ℝ) + ∑ i ∈ x, (d i : ℝ) = e) := by
    intro j
    obtain ⟨d₀, d, e, he, hd⟩ := FiniteMath.Verification.CubeSectionThresholds.Thr.integer_tests_proof
      (b j) (fun i => a j (σ i))
    refine ⟨d₀, d, e, he, fun x => ?_⟩
    have h1 := hd fun i => decide (i ∈ x)
    have h2 := toNat_sum (fun i => a j (σ i)) x
    have h3 := toNat_sum (fun i => (d i : ℝ)) x
    rw [h2] at h1
    rw [h1, ← h3]
    norm_cast
  choose d₀ d f hf hd using hint
  refine ⟨Fin n, inferInstance, fun j i => (d j i : ℚ) / f j, fun j => (d₀ j : ℚ) / f j, ?_⟩
  rw [hab]
  symm
  refine card_bij (fun x _ => x.map σ.toEmbedding) ?_ (fun x _ y _ h => map_injective _ h) ?_
  all_goals
    have key : ∀ x : Finset (Fin k), x.map σ.toEmbedding ∈ CubeSections.solutions univ a b ↔
        x ∈ sols (fun j i => (d j i : ℚ) / f j) (fun j => (d₀ j : ℚ) / f j) := by
      intro x
      rw [CubeSections.mem_solutions, mem_sols]
      refine (and_iff_right (subset_univ _)).trans (forall_congr' fun j => ?_)
      unfold CubeSections.bit
      rw [sum_map]
      change (b j + ∑ i ∈ x, a j (σ i) = 0 ∨ b j + ∑ i ∈ x, a j (σ i) = 1) ↔ _
      rw [hd j x]
      have hf0 : (0:ℚ) < f j := by exact_mod_cast (by have := hf j; omega : 0 < f j)
      rw [← sum_div, ← add_div, div_eq_zero_iff, div_eq_one_iff_eq hf0.ne']
      have e1 : (d₀ j : ℝ) + ∑ i ∈ x, (d j i : ℝ) = ((d₀ j + ∑ i ∈ x, d j i : ℤ) : ℝ) := by push_cast; rfl
      have e2 : (d₀ j : ℚ) + ∑ i ∈ x, (d j i : ℚ) = ((d₀ j + ∑ i ∈ x, d j i : ℤ) : ℚ) := by push_cast; rfl
      rw [e1, e2]
      constructor
      · rintro (h | h)
        · left; left; exact_mod_cast h
        · right; exact_mod_cast h
      · rintro ((h | h) | h)
        · left; exact_mod_cast h
        · exact absurd h hf0.ne'
        · right; exact_mod_cast h
  · intro x hx; exact (key x).mpr hx
  · intro z hz
    refine ⟨z.map σ.symm.toEmbedding, ?_, ?_⟩
    · rw [← key, Finset.map_map]; convert hz; ext i; simp
    · rw [Finset.map_map]; ext i; simp

/-- The first assertion of the theorem. -/
theorem rate_proof (H : InverseLO) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ k : ℕ in atTop,
    (({q ∈ CubeSections.linearSizes k | M * (k:ℝ)^(-(3/2):ℝ) * 2^k ≤ (q:ℝ)}).ncard : ℝ) ≤
      (2:ℝ)^((k:ℝ) - (k:ℝ)^(9/10:ℝ)) := by
  obtain ⟨M, hM, h⟩ := rate_tests H
  refine ⟨M, by linarith, ?_⟩
  filter_upwards [h] with k hk
  refine (hk _ fun a ha => ?_).2
  obtain ⟨J, i, A, b, hab⟩ := sizes_tests (CubeSections.linear_subset k ha.1)
  exact ⟨J, i, A, b, hab, ha.2⟩

/-- The second assertion. -/
theorem density_proof (H : InverseLO) :
    (fun k : ℕ => ((CubeSections.linearSizes k).ncard : ℝ)) =O[atTop]
      fun k : ℕ => (2:ℝ)^k * (k:ℝ)^(-(3/2):ℝ) := by
  obtain ⟨M, hM, h⟩ := rate_proof H
  refine Asymptotics.IsBigO.of_bound (M + 2) ?_
  have h1 : ∀ᶠ k : ℕ in atTop, (3/2) * Real.logb 2 k ≤ (k:ℝ)^(9/10:ℝ) := by
    have h3 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 9/10 by norm_num)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h4 := (h3.const_mul_left ((3/2) / Real.log 2)).bound (show (0:ℝ) < 1 by norm_num)
    filter_upwards [h4] with k hk
    simp only [Function.comp, one_mul, Real.norm_eq_abs] at hk
    rw [abs_of_nonneg (show (0:ℝ) ≤ (k:ℝ)^(9/10:ℝ) by positivity)] at hk
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hk)
    unfold Real.logb; ring
  filter_upwards [h, h1, eventually_ge_atTop 1] with k hk hk1 hk2
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  set th := M * (k:ℝ)^(-(3/2):ℝ) * 2^k with hth
  have hth0 : 0 ≤ th := by positivity
  have hfin : (CubeSections.linearSizes k).Finite :=
    (CubeSections.finite_sizes k).subset (CubeSections.linear_subset k)
  have hsub : CubeSections.linearSizes k ⊆
      {q ∈ CubeSections.linearSizes k | th ≤ (q:ℝ)} ∪ (range (⌊th⌋₊ + 1) : Finset ℕ) := by
    intro q hq
    by_cases hqt : th ≤ (q:ℝ)
    · exact Or.inl ⟨hq, hqt⟩
    · push Not at hqt
      exact Or.inr (mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hqt.le))))
  have h2 := (Set.ncard_le_ncard hsub ((hfin.subset (Set.sep_subset _ _)).union (Finset.finite_toSet _))).trans
    (Set.ncard_union_le _ _)
  rw [Set.ncard_coe_finset, card_range] at h2
  have h3 : ((CubeSections.linearSizes k).ncard : ℝ) ≤
      (2:ℝ)^((k:ℝ) - (k:ℝ)^(9/10:ℝ)) + (th + 1) := by
    have h4 : ((CubeSections.linearSizes k).ncard : ℝ) ≤
      ({q ∈ CubeSections.linearSizes k | th ≤ (q:ℝ)}.ncard : ℝ) + ((⌊th⌋₊:ℝ) + 1) := by exact_mod_cast h2
    have := Nat.floor_le hth0
    linarith
  have h5 : (2:ℝ)^((k:ℝ) - (k:ℝ)^(9/10:ℝ)) ≤ 2^k * (k:ℝ)^(-(3/2):ℝ) := by
    have h6 : (k:ℝ)^(-(3/2):ℝ) = (2:ℝ)^(Real.logb 2 k * (-(3/2))) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hk0]
    rw [h6, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h7 : 1 ≤ (2:ℝ)^k * (k:ℝ)^(-(3/2):ℝ) := by
    refine le_trans ?_ h5
    refine Real.one_le_rpow (by norm_num) ?_
    have : (k:ℝ)^(9/10:ℝ) ≤ (k:ℝ)^(1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk2) (by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have h8 : th = M * (2^k * (k:ℝ)^(-(3/2):ℝ)) := by rw [hth]; ring
  rw [h8] at h3
  nlinarith

end CubeRate
