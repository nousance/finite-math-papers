module

public import Review.Tikhomirov.L2Update.Mixture
public import Review.Tikhomirov.L2Update.Averaging
public import Review.Tikhomirov.L2Update.Intervals
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The `ℓ₂` update (TeX 1013, proof TeX 1119-1201)

Proposition `prop: ell 2 update` of Tikhomirov, "Singularity of random Bernoulli
matrices", with the explicit constants `c = 1 / 2` and `C = 1024`.

Let `R > 0`, `p ∈ (0, 1)`, `μ ∈ (0, 1 / 64]`, `N ≥ 1`, and let `g₁, g₂ ≥ 0` be
summable functions on `ℤ` such that `log₂ g₁` is `μ ^ 4`-Lipschitz, the sum of
`g₁` over any integer interval of cardinality `N` is at most `R N`, and some
interval `I₀` of cardinality `N` has at least `μ N` points with `g₁ ≥ 8 R`. Then
for all but `1024 μ |J|` shifts `y` in an integer interval `J` with `|J| ≥ N`,

`‖(1 - p) g₁ + p g₂(· + y)‖₂² ≤ (1 - p) ‖g₁‖₂² + p ‖g₂‖₂² - (1 / 2) p (1 - p) μ ^ 6 R² N`.

* `exists_good_intervals`: the family of intervals `I'_k`, `k ∈ G`, of the paper
  with the properties needed for the averaging lemma (TeX 1120-1179).
* `card_heavy_le`: the Markov step (TeX 1183-1192) as a double count.
* `card_far_ge`: many far points for a shift that is good for most intervals
  (TeX 1194-1196).
* `tsum_update_le`: the application of TeX 1033.
* `l2_update`: the proposition.
-/

namespace Tikhomirov.L2Update

/-! ### Numerical facts about `q = 2 ^ (μ ^ 2)` -/

/-- `2 ^ (μ ^ 2) ≥ 1 + μ ^ 2 / 2`, and `⌊1 / μ ^ 2⌋` multiplicative steps of size
`2 ^ (μ ^ 2)` do not exceed the factor `2`. -/
theorem two_rpow_sq_bounds {μ : ℝ} (hμ0 : 0 < μ) :
    1 + μ ^ 2 / 2 ≤ (2 : ℝ) ^ (μ ^ 2) ∧ ((2 : ℝ) ^ (μ ^ 2)) ^ ⌊1 / μ ^ 2⌋₊ ≤ 2 := by
  have hpos : 0 < μ ^ 2 := by positivity
  constructor
  · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := Real.add_one_le_exp (Real.log 2 * μ ^ 2)
    have h2 : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have h3 : 1 / 2 * μ ^ 2 ≤ Real.log 2 * μ ^ 2 :=
      mul_le_mul_of_nonneg_right h2.le hpos.le
    linarith
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hfl : ((⌊1 / μ ^ 2⌋₊ : ℕ) : ℝ) ≤ 1 / μ ^ 2 := Nat.floor_le (by positivity)
    have h : μ ^ 2 * ((⌊1 / μ ^ 2⌋₊ : ℕ) : ℝ) ≤ 1 := by
      calc μ ^ 2 * ((⌊1 / μ ^ 2⌋₊ : ℕ) : ℝ) ≤ μ ^ 2 * (1 / μ ^ 2) :=
            mul_le_mul_of_nonneg_left hfl hpos.le
        _ = 1 := by field_simp
    calc (2 : ℝ) ^ (μ ^ 2 * ((⌊1 / μ ^ 2⌋₊ : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h
      _ = 2 := Real.rpow_one 2

/-- `K = ⌊1 / μ ^ 2⌋` satisfies `K ≥ 1` and `K μ ^ 2 ≥ 1 / 2`. -/
theorem floor_inv_sq_bounds {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 64) :
    1 ≤ ⌊1 / μ ^ 2⌋₊ ∧ (1 : ℝ) / 2 ≤ ((⌊1 / μ ^ 2⌋₊ : ℕ) : ℝ) * μ ^ 2 := by
  have hpos : 0 < μ ^ 2 := by positivity
  have hμ2 : μ ^ 2 ≤ 1 / 2 := by nlinarith
  constructor
  · rw [Nat.one_le_floor_iff, le_div_iff₀ hpos]
    linarith
  · have h := Nat.lt_floor_add_one (1 / μ ^ 2)
    rw [div_lt_iff₀ hpos] at h
    have e : (((⌊1 / μ ^ 2⌋₊ : ℕ) : ℝ) + 1) * μ ^ 2 =
        ((⌊1 / μ ^ 2⌋₊ : ℕ) : ℝ) * μ ^ 2 + μ ^ 2 := by ring
    linarith

/-- Property (c), first half (TeX 1158-1160): to the right of a point where
`g ≥ 2 ^ (μ ^ 2) a`, the next `⌈1 / μ ^ 2⌉` values of `g` exceed `a`. -/
theorem LogLip.lt_of_mul_le {μ : ℝ} (hμ0 : 0 < μ) {g : ℤ → ℝ} (hlip : LogLip (μ ^ 4) g)
    {a : ℝ} (t : ℤ) (ht : (2 : ℝ) ^ (μ ^ 2) * a ≤ g t) (j : ℕ) (hj : j < ⌈1 / μ ^ 2⌉₊) :
    a < g (t + j) := by
  have hjR : (j : ℝ) < 1 / μ ^ 2 := Nat.lt_ceil.mp hj
  have hpos : 0 < μ ^ 2 := by positivity
  have hexp : μ ^ 4 * (j : ℝ) < μ ^ 2 := by
    rw [lt_div_iff₀ hpos] at hjR
    calc μ ^ 4 * (j : ℝ) = μ ^ 2 * ((j : ℝ) * μ ^ 2) := by ring
      _ < μ ^ 2 * 1 := mul_lt_mul_of_pos_left hjR hpos
      _ = μ ^ 2 := mul_one _
  have h1 := hlip.le_rpow_mul_add t j
  have h2 : (2 : ℝ) ^ (μ ^ 4 * (j : ℝ)) < (2 : ℝ) ^ (μ ^ 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
  have hgpos := hlip.pos (t + j)
  have h3 : (2 : ℝ) ^ (μ ^ 4 * (j : ℝ)) * g (t + j) < (2 : ℝ) ^ (μ ^ 2) * g (t + j) :=
    mul_lt_mul_of_pos_right h2 hgpos
  have h4 : (2 : ℝ) ^ (μ ^ 2) * a < (2 : ℝ) ^ (μ ^ 2) * g (t + j) := by linarith
  exact lt_of_mul_lt_mul_left h4 (Real.rpow_pos_of_pos (by norm_num) _).le

/-! ### The family of intervals -/

/-- **The intervals `I'_k`, `k ∈ G` (TeX 1120-1179).** There are a level `a ≥ 4 R`,
lengths `m t ≤ N` and a finite set `G` of left end points such that the intervals
`Ico t (t + m t)`, `t ∈ G`, are pairwise disjoint, have total length at least
`μ N / 2`, and in each of them, with `δ = 8 μ`: the number of points with `g ≤ a`
lies in `[δ m t / 2, δ m t]`, and at most `δ m t` points have
`a < g < 2 ^ (μ ^ 2) a`. -/
theorem exists_good_intervals {R μ : ℝ} (hR : 0 < R) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 64)
    {N : ℕ} (hN : 1 ≤ N) {g : ℤ → ℝ} (hlip : LogLip (μ ^ 4) g)
    (hmass : ∀ a : ℤ, ∑ t ∈ Finset.Ico a (a + N), g t ≤ R * N) (a₀ : ℤ)
    (hspike : μ * N ≤
      ((Finset.filter (fun t => 8 * R ≤ g t) (Finset.Ico a₀ (a₀ + N))).card : ℝ)) :
    ∃ (a : ℝ) (m : ℤ → ℕ) (G : Finset ℤ), 4 * R ≤ a ∧
      ((G : Set ℤ).PairwiseDisjoint fun t => Finset.Ico t (t + m t)) ∧
      (∀ t ∈ G, m t ≤ N) ∧
      (∀ t ∈ G,
        8 * μ * m t / 2 ≤ (((Finset.Ico t (t + m t)).filter (fun s => g s ≤ a)).card : ℝ) ∧
        (((Finset.Ico t (t + m t)).filter (fun s => g s ≤ a)).card : ℝ) ≤ 8 * μ * m t ∧
        (((Finset.Ico t (t + m t)).filter
          (fun s => a < g s ∧ g s < (2 : ℝ) ^ (μ ^ 2) * a)).card : ℝ) ≤ 8 * μ * m t) ∧
      μ * N / 2 ≤ ∑ t ∈ G, (m t : ℝ) := by
  have hg0 : ∀ t, 0 ≤ g t := fun t => (hlip.pos t).le
  obtain ⟨hq1, hqK⟩ := two_rpow_sq_bounds hμ0
  obtain ⟨hK1, hKμ⟩ := floor_inv_sq_bounds hμ0 hμ1
  have hq1' : 1 ≤ (2 : ℝ) ^ (μ ^ 2) := by
    have : 0 ≤ μ ^ 2 := sq_nonneg μ
    linarith
  -- the level `a`
  obtain ⟨a, ha4, ha8, hmid⟩ := exists_threshold hR hq1' hK1 hqK g
    (Finset.Ico a₀ (a₀ + ((2 * N : ℕ) : ℤ)))
  have hUcard : (Finset.Ico a₀ (a₀ + ((2 * N : ℕ) : ℤ))).card = 2 * N := by
    rw [Int.card_Ico]
    omega
  have h2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  rw [hUcard, h2N] at hmid
  -- the number of guaranteed high points to the right of a spike
  have hL1 : 1 ≤ ⌈1 / μ ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hδL : 2 ≤ 8 * μ * ((⌈1 / μ ^ 2⌉₊ : ℕ) : ℝ) := by
    have hpos : 0 < μ ^ 2 := by positivity
    have hLR : 1 / μ ^ 2 ≤ ((⌈1 / μ ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hpos] at hLR
    by_contra hcon
    have h1 := mul_lt_mul_of_pos_right (not_le.mp hcon) hμ0
    nlinarith
  -- one interval for every spike
  have hloc : ∀ t : ℤ, ∃ m : ℕ, (2 : ℝ) ^ (μ ^ 2) * a ≤ g t →
      (⌈1 / μ ^ 2⌉₊ ≤ m ∧ m < N ∧
        8 * μ * m / 2 ≤ (((Finset.Ico t (t + m)).filter (fun s => g s ≤ a)).card : ℝ) ∧
        (((Finset.Ico t (t + m)).filter (fun s => g s ≤ a)).card : ℝ) ≤ 8 * μ * m) := by
    intro t
    by_cases ht : (2 : ℝ) ^ (μ ^ 2) * a ≤ g t
    · obtain ⟨m, h⟩ := exists_interval hg0 hR ha4 (by positivity : (0 : ℝ) < 8 * μ)
        (by linarith) hN t (hmass t) ⌈1 / μ ^ 2⌉₊
        (fun j hj => hlip.lt_of_mul_le hμ0 t ht j hj) hL1 hδL
      exact ⟨m, fun _ => h⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose m hm using hloc
  -- the spikes in `I₀` and the greedy choice
  obtain ⟨H, hHdef⟩ : ∃ H : Finset ℤ, H =
      (Finset.Ico a₀ (a₀ + N)).filter (fun t => (2 : ℝ) ^ (μ ^ 2) * a ≤ g t) := ⟨_, rfl⟩
  have hHq : ∀ t ∈ H, (2 : ℝ) ^ (μ ^ 2) * a ≤ g t := fun t ht => by
    rw [hHdef] at ht
    exact (Finset.mem_filter.mp ht).2
  have hHI : ∀ t ∈ H, a₀ ≤ t ∧ t < a₀ + N := fun t ht => by
    rw [hHdef] at ht
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
  obtain ⟨T, hTH, hTdis, hTcov⟩ :=
    exists_greedy m H (fun t ht => le_trans hL1 (hm t (hHq t ht)).1)
  -- (a): the total length is at least `μ N`
  have hTsum : μ * N ≤ ∑ t ∈ T, (m t : ℝ) := by
    have h1 : H ⊆ T.biUnion (fun t => Finset.Ico t (t + m t)) := by
      intro s hs
      obtain ⟨t, ht, hst⟩ := hTcov s hs
      exact Finset.mem_biUnion.mpr ⟨t, ht, hst⟩
    have h2 : H.card ≤ ∑ t ∈ T, m t := by
      calc H.card ≤ (T.biUnion (fun t => Finset.Ico t (t + m t))).card :=
            Finset.card_le_card h1
        _ ≤ ∑ t ∈ T, (Finset.Ico t (t + m t)).card := Finset.card_biUnion_le
        _ = ∑ t ∈ T, m t := Finset.sum_congr rfl (fun t _ => by simp)
    have h3 : (Finset.filter (fun t => 8 * R ≤ g t) (Finset.Ico a₀ (a₀ + N))).card ≤
        H.card := by
      apply Finset.card_le_card
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [hHdef]
      exact Finset.mem_filter.mpr ⟨ht.1, ha8.trans ht.2⟩
    have h4 : ((Finset.filter (fun t => 8 * R ≤ g t) (Finset.Ico a₀ (a₀ + N))).card : ℝ) ≤
        ∑ t ∈ T, (m t : ℝ) := by
      exact_mod_cast h3.trans h2
    linarith
  -- the middle parts
  obtain ⟨mid, hmid_def⟩ : ∃ mid : ℤ → Finset ℤ, ∀ t, mid t =
      (Finset.Ico t (t + m t)).filter (fun s => a < g s ∧ g s < (2 : ℝ) ^ (μ ^ 2) * a) :=
    ⟨_, fun _ => rfl⟩
  have hmidU : ∀ t ∈ T, mid t ⊆ (Finset.Ico a₀ (a₀ + ((2 * N : ℕ) : ℤ))).filter
      (fun s => a < g s ∧ g s ≤ (2 : ℝ) ^ (μ ^ 2) * a) := by
    intro t ht
    have h1 := hHI t (hTH ht)
    have h2 := (hm t (hHq t (hTH ht))).2.1
    intro s hs
    rw [hmid_def, Finset.mem_filter, Finset.mem_Ico] at hs
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hs.2.1, hs.2.2.le⟩
  have hmid_dis : (T : Set ℤ).PairwiseDisjoint mid := by
    refine hTdis.mono (fun t => ?_)
    rw [hmid_def]
    exact Finset.filter_subset _ _
  have hmid_sum : ((⌊1 / μ ^ 2⌋₊ : ℕ) : ℝ) * ∑ t ∈ T, ((mid t).card : ℝ) ≤ 2 * N := by
    have h1 : ∑ t ∈ T, (mid t).card ≤ ((Finset.Ico a₀ (a₀ + ((2 * N : ℕ) : ℤ))).filter
        (fun s => a < g s ∧ g s ≤ (2 : ℝ) ^ (μ ^ 2) * a)).card := by
      rw [← Finset.card_biUnion hmid_dis]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr hmidU)
    have h1R : ∑ t ∈ T, ((mid t).card : ℝ) ≤ (((Finset.Ico a₀ (a₀ + ((2 * N : ℕ) : ℤ))).filter
        (fun s => a < g s ∧ g s ≤ (2 : ℝ) ^ (μ ^ 2) * a)).card : ℝ) := by
      exact_mod_cast h1
    have h2 := mul_le_mul_of_nonneg_left h1R (Nat.cast_nonneg ⌊1 / μ ^ 2⌋₊)
    linarith
  -- the intervals with a large middle part are short in total
  have hbad : 8 * μ * ∑ t ∈ T.filter (fun t => ¬ ((mid t).card : ℝ) ≤ 8 * μ * m t), (m t : ℝ) ≤
      ∑ t ∈ T, ((mid t).card : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ t ∈ T.filter (fun t => ¬ ((mid t).card : ℝ) ≤ 8 * μ * m t), 8 * μ * (m t : ℝ)
        ≤ ∑ t ∈ T.filter (fun t => ¬ ((mid t).card : ℝ) ≤ 8 * μ * m t), ((mid t).card : ℝ) :=
          Finset.sum_le_sum (fun t ht => (not_le.mp (Finset.mem_filter.mp ht).2).le)
      _ ≤ ∑ t ∈ T, ((mid t).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun t _ _ => Nat.cast_nonneg _)
  have hsplit := Finset.sum_filter_add_sum_filter_not T
    (fun t => ((mid t).card : ℝ) ≤ 8 * μ * m t) (fun t => (m t : ℝ))
  have hX0 : 0 ≤ ∑ t ∈ T.filter (fun t => ¬ ((mid t).card : ℝ) ≤ 8 * μ * m t), (m t : ℝ) :=
    Finset.sum_nonneg (fun t _ => Nat.cast_nonneg _)
  have hX : ∑ t ∈ T.filter (fun t => ¬ ((mid t).card : ℝ) ≤ 8 * μ * m t), (m t : ℝ) ≤
      μ * N / 2 := by
    have h1 : ((⌊1 / μ ^ 2⌋₊ : ℕ) : ℝ) *
        (8 * μ * ∑ t ∈ T.filter (fun t => ¬ ((mid t).card : ℝ) ≤ 8 * μ * m t), (m t : ℝ)) ≤
        2 * N :=
      le_trans (mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg _)) hmid_sum
    have h2 := mul_le_mul_of_nonneg_left h1 hμ0.le
    have h3 : 0 ≤ (((⌊1 / μ ^ 2⌋₊ : ℕ) : ℝ) * μ ^ 2 - 1 / 2) *
        ∑ t ∈ T.filter (fun t => ¬ ((mid t).card : ℝ) ≤ 8 * μ * m t), (m t : ℝ) :=
      mul_nonneg (by linarith) hX0
    nlinarith
  refine ⟨a, m, T.filter (fun t => ((mid t).card : ℝ) ≤ 8 * μ * m t), ha4,
    hTdis.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)), ?_, ?_, ?_⟩
  · intro t ht
    exact (hm t (hHq t (hTH (Finset.mem_filter.mp ht).1))).2.1.le
  · intro t ht
    have hmem := Finset.mem_filter.mp ht
    have h := hm t (hHq t (hTH hmem.1))
    refine ⟨h.2.2.1, h.2.2.2, ?_⟩
    rw [← hmid_def]
    exact hmem.2
  · linarith

/-! ### The Markov step and the count of far points -/

/-- **Markov step (TeX 1183-1192).** If every event `E t`, `t ∈ G`, contains at most
`β` points of `J`, then at most `2 β` points `y ∈ J` have more than half of the
total weight of `G` on the events containing `y`. -/
theorem card_heavy_le {ι : Type*} (G : Finset ι) (J : Finset ℤ) (w : ι → ℝ)
    (hw : ∀ t ∈ G, 0 ≤ w t) (E : ι → ℤ → Prop) [∀ t y, Decidable (E t y)] {β : ℝ}
    (hE : ∀ t ∈ G, ((J.filter (fun y => E t y)).card : ℝ) ≤ β) (hM : 0 < ∑ t ∈ G, w t) :
    ((J.filter (fun y => (∑ t ∈ G, w t) / 2 < ∑ t ∈ G.filter (fun t => E t y), w t)).card : ℝ) ≤
      2 * β := by
  have hW0 : ∀ y, 0 ≤ ∑ t ∈ G.filter (fun t => E t y), w t := fun y =>
    Finset.sum_nonneg (fun t ht => hw t (Finset.mem_filter.mp ht).1)
  have htotal : ∑ y ∈ J, ∑ t ∈ G.filter (fun t => E t y), w t ≤ β * ∑ t ∈ G, w t := by
    calc ∑ y ∈ J, ∑ t ∈ G.filter (fun t => E t y), w t
        = ∑ y ∈ J, ∑ t ∈ G, (if E t y then w t else 0) :=
          Finset.sum_congr rfl (fun y _ => Finset.sum_filter _ _)
      _ = ∑ t ∈ G, ∑ y ∈ J, (if E t y then w t else 0) := Finset.sum_comm
      _ = ∑ t ∈ G, ((J.filter (fun y => E t y)).card : ℝ) * w t :=
          Finset.sum_congr rfl (fun t _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul])
      _ ≤ ∑ t ∈ G, β * w t :=
          Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_right (hE t ht) (hw t ht))
      _ = β * ∑ t ∈ G, w t := by rw [← Finset.mul_sum]
  have hmarkov : ((J.filter (fun y => (∑ t ∈ G, w t) / 2 <
      ∑ t ∈ G.filter (fun t => E t y), w t)).card : ℝ) * ((∑ t ∈ G, w t) / 2) ≤
      ∑ y ∈ J, ∑ t ∈ G.filter (fun t => E t y), w t := by
    calc ((J.filter (fun y => (∑ t ∈ G, w t) / 2 <
          ∑ t ∈ G.filter (fun t => E t y), w t)).card : ℝ) * ((∑ t ∈ G, w t) / 2)
        = ∑ _y ∈ J.filter (fun y => (∑ t ∈ G, w t) / 2 <
            ∑ t ∈ G.filter (fun t => E t y), w t), (∑ t ∈ G, w t) / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ J.filter (fun y => (∑ t ∈ G, w t) / 2 <
            ∑ t ∈ G.filter (fun t => E t y), w t), ∑ t ∈ G.filter (fun t => E t y), w t :=
          Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp hy).2.le)
      _ ≤ ∑ y ∈ J, ∑ t ∈ G.filter (fun t => E t y), w t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun y _ _ => hW0 y)
  have hfin : ((J.filter (fun y => (∑ t ∈ G, w t) / 2 <
      ∑ t ∈ G.filter (fun t => E t y), w t)).card : ℝ) * ((∑ t ∈ G, w t) / 2) ≤
      (2 * β) * ((∑ t ∈ G, w t) / 2) := by
    have e : (2 * β) * ((∑ t ∈ G, w t) / 2) = β * ∑ t ∈ G, w t := by ring
    rw [e]
    exact hmarkov.trans htotal
  exact le_of_mul_le_mul_right hfin (by linarith)

/-- **Far points (TeX 1194-1196).** For a shift `y`, the intervals `Ico t (t + m t)`,
`t ∈ G`, on which `y` is not bad contribute at least `δ / 4` times their total
length to the set of points where `g₁` and the shift of `g₂` differ by `κ / 2`. -/
theorem card_far_ge (g₁ g₂ : ℤ → ℝ) (κ δ : ℝ) (m : ℤ → ℕ) (G : Finset ℤ)
    (hdis : (G : Set ℤ).PairwiseDisjoint fun t => Finset.Ico t (t + m t)) (y : ℤ) :
    ∃ D : Finset ℤ, (∀ s ∈ D, κ / 2 ≤ |g₁ s - g₂ (s + y)|) ∧
      δ / 4 * ∑ t ∈ G.filter (fun t =>
        ¬ ((farSet g₁ g₂ κ (Finset.Ico t (t + m t)) y).card : ℝ) < δ * m t / 4), (m t : ℝ) ≤
        (D.card : ℝ) := by
  refine ⟨(G.filter (fun t =>
      ¬ ((farSet g₁ g₂ κ (Finset.Ico t (t + m t)) y).card : ℝ) < δ * m t / 4)).biUnion
      (fun t => farSet g₁ g₂ κ (Finset.Ico t (t + m t)) y), ?_, ?_⟩
  · intro s hs
    obtain ⟨t, _, hst⟩ := Finset.mem_biUnion.mp hs
    exact (mem_farSet.mp hst).2
  · have hdis' : ((G.filter (fun t =>
        ¬ ((farSet g₁ g₂ κ (Finset.Ico t (t + m t)) y).card : ℝ) < δ * m t / 4) : Finset ℤ) :
        Set ℤ).PairwiseDisjoint (fun t => farSet g₁ g₂ κ (Finset.Ico t (t + m t)) y) :=
      (hdis.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))).mono
        (fun t => farSet_subset _ _ _ _ _)
    rw [Finset.card_biUnion hdis', Finset.mul_sum]
    push_cast
    refine Finset.sum_le_sum (fun t ht => ?_)
    have := not_lt.mp (Finset.mem_filter.mp ht).2
    linarith

/-- **TeX 1033 applied to a shift (TeX 1197-1199).** -/
theorem tsum_update_le {g₁ g₂ : ℤ → ℝ} (h1nn : ∀ t, 0 ≤ g₁ t) (h2nn : ∀ t, 0 ≤ g₂ t)
    (h1s : Summable g₁) (h2s : Summable g₂) {p κ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hκ : 0 < κ) (y : ℤ) (D : Finset ℤ) (hD : ∀ s ∈ D, κ ≤ |g₁ s - g₂ (s + y)|) :
    ∑' t, ((1 - p) * g₁ t + p * g₂ (t + y)) ^ 2 ≤
      (1 - p) * ∑' t, g₁ t ^ 2 + p * ∑' t, g₂ t ^ 2 - p * (1 - p) * κ ^ 2 * D.card := by
  have hs1 := summable_sq_of_nonneg h1s h1nn
  have hs2 : Summable (fun t => g₂ (t + y) ^ 2) :=
    summable_shift (summable_sq_of_nonneg h2s h2nn) y
  have h := tsum_mix_sq_le hs2 hs1 hp0 hp1 hκ D (fun s hs => by
    rw [abs_sub_comm]
    exact hD s hs)
  have e1 : ∑' t, ((1 - p) * g₁ t + p * g₂ (t + y)) ^ 2 =
      ∑' t, (p * g₂ (t + y) + (1 - p) * g₁ t) ^ 2 := tsum_congr (fun t => by ring)
  have e2 : ∑' t, g₂ (t + y) ^ 2 = ∑' t, g₂ t ^ 2 := tsum_shift (fun t => g₂ t ^ 2) y
  rw [e1]
  rw [e2] at h
  linarith

/-! ### The proposition -/

/-- **Proposition `prop: ell 2 update` (TeX 1013)** with `c = 1 / 2`, `C = 1024`.
`I₀ = Ico a₀ (a₀ + N)`, `J = Ico b (b + n)` with `n ≥ N`; the conclusion counts the
shifts `y ∈ J` for which the squared `ℓ₂` norm of `(1 - p) g₁ + p g₂(· + y)` drops
by at least `(1 / 2) p (1 - p) μ ^ 6 R ^ 2 N` below the convex combination of the
squared norms. -/
theorem l2_update {R p μ : ℝ} (hR : 0 < R) (hp0 : 0 < p) (hp1 : p < 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1 / 64) {N : ℕ} (hN : 1 ≤ N) {g₁ g₂ : ℤ → ℝ} (h1nn : ∀ t, 0 ≤ g₁ t)
    (h2nn : ∀ t, 0 ≤ g₂ t) (h1s : Summable g₁) (h2s : Summable g₂)
    (hlip : LogLip (μ ^ 4) g₁)
    (hmass : ∀ a : ℤ, ∑ t ∈ Finset.Ico a (a + N), g₁ t ≤ R * N) (a₀ : ℤ)
    (hspike : μ * N ≤
      ((Finset.filter (fun t => 8 * R ≤ g₁ t) (Finset.Ico a₀ (a₀ + N))).card : ℝ))
    (b : ℤ) (n : ℕ) (hNn : N ≤ n) :
    (1 - 1024 * μ) * n ≤
      ((Finset.filter (fun y => ∑' t, ((1 - p) * g₁ t + p * g₂ (t + y)) ^ 2 ≤
          (1 - p) * ∑' t, g₁ t ^ 2 + p * ∑' t, g₂ t ^ 2 -
            1 / 2 * p * (1 - p) * μ ^ 6 * R ^ 2 * N)
        (Finset.Ico b (b + n))).card : ℝ) := by
  obtain ⟨hq1, -⟩ := two_rpow_sq_bounds hμ0
  obtain ⟨a, m, G, ha4, hdis, hmN, hG, hM⟩ :=
    exists_good_intervals hR hμ0 hμ1 hN hlip hmass a₀ hspike
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  -- `κ = (2 ^ (μ ^ 2) - 1) * 4 R`
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = ((2 : ℝ) ^ (μ ^ 2) - 1) * (4 * R) := ⟨_, rfl⟩
  have hκlow : 2 * (R * μ ^ 2) ≤ κ := by
    have h1 : μ ^ 2 / 2 * (4 * R) ≤ ((2 : ℝ) ^ (μ ^ 2) - 1) * (4 * R) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [hκdef]
    linarith
  have hRμ : 0 < R * μ ^ 2 := mul_pos hR hμ2
  have hκpos : 0 < κ := by linarith
  -- the averaging lemma on every interval
  have hE : ∀ t ∈ G, ((Finset.filter
      (fun y => ((farSet g₁ g₂ κ (Finset.Ico t (t + m t)) y).card : ℝ) < 8 * μ * m t / 4)
      (Finset.Ico b (b + n))).card : ℝ) ≤ 64 * (8 * μ) * n := by
    intro t ht
    obtain ⟨h3l, h3u, h2⟩ := hG t ht
    refine card_bad_shift_le (f := g₁) (g := g₂) (δ := 8 * μ) (κ := κ) (by positivity) t (m t)
      ((Finset.Ico t (t + m t)).filter (fun s => (2 : ℝ) ^ (μ ^ 2) * a ≤ g₁ s))
      ((Finset.Ico t (t + m t)).filter (fun s => a < g₁ s ∧ g₁ s < (2 : ℝ) ^ (μ ^ 2) * a))
      ((Finset.Ico t (t + m t)).filter (fun s => g₁ s ≤ a)) ?_ h3l h3u h2 ?_ b n
      ((hmN t ht).trans hNn)
    · ext s
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hs
        rcases le_or_gt (g₁ s) a with h1 | h1
        · exact Or.inr ⟨hs, h1⟩
        · rcases le_or_gt ((2 : ℝ) ^ (μ ^ 2) * a) (g₁ s) with h2 | h2
          · exact Or.inl (Or.inl ⟨hs, h2⟩)
          · exact Or.inl (Or.inr ⟨hs, h1, h2⟩)
    · intro t₁ h₁ t₃ h₃
      have h1 := (Finset.mem_filter.mp h₁).2
      have h3 := (Finset.mem_filter.mp h₃).2
      have h4 : ((2 : ℝ) ^ (μ ^ 2) - 1) * (4 * R) ≤ ((2 : ℝ) ^ (μ ^ 2) - 1) * a :=
        mul_le_mul_of_nonneg_left ha4 (by linarith)
      rw [hκdef]
      linarith
  -- the Markov step
  have hMpos : 0 < ∑ t ∈ G, (m t : ℝ) := by
    have : 0 < μ * N := by positivity
    linarith
  have hheavy := card_heavy_le G (Finset.Ico b (b + n)) (fun t => (m t : ℝ))
    (fun t _ => Nat.cast_nonneg _)
    (fun t y => ((farSet g₁ g₂ κ (Finset.Ico t (t + m t)) y).card : ℝ) < 8 * μ * m t / 4)
    hE hMpos
  -- a shift that is not heavy satisfies the inequality
  have hgood : ∀ y : ℤ, ¬ ((∑ t ∈ G, (m t : ℝ)) / 2 < ∑ t ∈ G.filter (fun t =>
      ((farSet g₁ g₂ κ (Finset.Ico t (t + m t)) y).card : ℝ) < 8 * μ * m t / 4), (m t : ℝ)) →
      ∑' t, ((1 - p) * g₁ t + p * g₂ (t + y)) ^ 2 ≤
        (1 - p) * ∑' t, g₁ t ^ 2 + p * ∑' t, g₂ t ^ 2 -
          1 / 2 * p * (1 - p) * μ ^ 6 * R ^ 2 * N := by
    intro y hy
    obtain ⟨D, hD1, hD2⟩ := card_far_ge g₁ g₂ κ (8 * μ) m G hdis y
    have hsplit := Finset.sum_filter_add_sum_filter_not G
      (fun t => ((farSet g₁ g₂ κ (Finset.Ico t (t + m t)) y).card : ℝ) < 8 * μ * m t / 4)
      (fun t => (m t : ℝ))
    have hDcard : μ ^ 2 * N / 2 ≤ (D.card : ℝ) := by
      have h1 : μ * N / 4 ≤ ∑ t ∈ G.filter (fun t =>
          ¬ ((farSet g₁ g₂ κ (Finset.Ico t (t + m t)) y).card : ℝ) < 8 * μ * m t / 4),
          (m t : ℝ) := by
        linarith [not_lt.mp hy]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * μ / 4)
      have e : 8 * μ / 4 * (μ * N / 4) = μ ^ 2 * N / 2 := by ring
      linarith
    have h := tsum_update_le h1nn h2nn h1s h2s hp0 hp1 (half_pos hκpos) y D hD1
    have hk2 : (R * μ ^ 2) ^ 2 ≤ (κ / 2) ^ 2 :=
      pow_le_pow_left₀ hRμ.le (by linarith) 2
    have hprod : (R * μ ^ 2) ^ 2 * (μ ^ 2 * N / 2) ≤ (κ / 2) ^ 2 * (D.card : ℝ) :=
      mul_le_mul hk2 hDcard (by positivity) (by positivity)
    have hpp : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (by linarith)
    have hfin := mul_le_mul_of_nonneg_left hprod hpp
    have e : p * (1 - p) * ((R * μ ^ 2) ^ 2 * (μ ^ 2 * N / 2)) =
        1 / 2 * p * (1 - p) * μ ^ 6 * R ^ 2 * N := by ring
    have e' : p * (1 - p) * ((κ / 2) ^ 2 * (D.card : ℝ)) =
        p * (1 - p) * (κ / 2) ^ 2 * (D.card : ℝ) := by ring
    rw [e, e'] at hfin
    linarith
  -- count
  have hcover : (Finset.Ico b (b + (n : ℤ))).card ≤
      (Finset.filter (fun y => ∑' t, ((1 - p) * g₁ t + p * g₂ (t + y)) ^ 2 ≤
          (1 - p) * ∑' t, g₁ t ^ 2 + p * ∑' t, g₂ t ^ 2 -
            1 / 2 * p * (1 - p) * μ ^ 6 * R ^ 2 * N)
        (Finset.Ico b (b + n))).card +
      ((Finset.Ico b (b + (n : ℤ))).filter (fun y => (∑ t ∈ G, (m t : ℝ)) / 2 <
        ∑ t ∈ G.filter (fun t =>
          ((farSet g₁ g₂ κ (Finset.Ico t (t + m t)) y).card : ℝ) < 8 * μ * m t / 4),
          (m t : ℝ))).card := by
    refine le_trans (Finset.card_le_card (fun y hy => ?_)) (Finset.card_union_le _ _)
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : (∑ t ∈ G, (m t : ℝ)) / 2 < ∑ t ∈ G.filter (fun t =>
        ((farSet g₁ g₂ κ (Finset.Ico t (t + m t)) y).card : ℝ) < 8 * μ * m t / 4), (m t : ℝ)
    · exact Or.inr ⟨hy, h⟩
    · exact Or.inl ⟨hy, hgood y h⟩
  have hJcard : (Finset.Ico b (b + (n : ℤ))).card = n := by simp
  rw [hJcard] at hcover
  have hcoverR : (n : ℝ) ≤
      ((Finset.filter (fun y => ∑' t, ((1 - p) * g₁ t + p * g₂ (t + y)) ^ 2 ≤
          (1 - p) * ∑' t, g₁ t ^ 2 + p * ∑' t, g₂ t ^ 2 -
            1 / 2 * p * (1 - p) * μ ^ 6 * R ^ 2 * N)
        (Finset.Ico b (b + n))).card : ℝ) +
      (((Finset.Ico b (b + (n : ℤ))).filter (fun y => (∑ t ∈ G, (m t : ℝ)) / 2 <
        ∑ t ∈ G.filter (fun t =>
          ((farSet g₁ g₂ κ (Finset.Ico t (t + m t)) y).card : ℝ) < 8 * μ * m t / 4),
          (m t : ℝ))).card : ℝ) := by
    exact_mod_cast hcover
  linarith

end Tikhomirov.L2Update
