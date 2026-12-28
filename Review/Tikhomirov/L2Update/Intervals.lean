module

public import Review.Tikhomirov.L2Update.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Pairwise.Lattice

@[expose] public section

/-!
# The interval construction in the proof of the `ℓ₂` update (TeX 1120-1167)

Three independent combinatorial ingredients of the proof of Proposition
`prop: ell 2 update` of Tikhomirov, "Singularity of random Bernoulli matrices".

* `exists_threshold` (TeX 1121-1125): a pigeonhole choice of a level `a` with
  `4 R ≤ a`, `q a ≤ 8 R`, such that few points of a given finite set `U` have
  `g` in `(a, q a]`.
* `exists_interval` (properties (b), (c), (d), TeX 1153-1165): to the right of a
  point `t` followed by `L` points where `g > a`, there is an interval
  `Ico t (t + m)` with `L ≤ m < N` in which the proportion of points with `g ≤ a`
  is between `δ / 2` and `δ`.
* `exists_greedy` (the left-to-right construction, TeX 1126-1151): given a length
  `m t ≥ 1` for every point `t` of a finite set `H`, there are pairwise disjoint
  intervals `Ico t (t + m t)`, `t ∈ T ⊆ H`, covering `H`.

Differences from the paper's construction. The right end of an interval is the
largest `t + m - 1` with `m ≤ N` (rather than the largest point of
`Ĩ = I₀ + {0, …, N}`) such that the low points have proportion at most `δ`; the
bound `m < N` then follows from the mass bound on the single interval
`Ico t (t + N)`, and failure of the proportion bound at `m + 1` is available
without the detour through `max Ĩ`.
-/

namespace Tikhomirov.L2Update

/-- **Pigeonhole choice of the level (TeX 1121-1125).** If `q ≥ 1` and `q ^ K ≤ 2`,
one of the `K` levels `a = 4 R q ^ j`, `j < K`, has at most `|U| / K` points of `U`
with `a < g ≤ q a`. -/
theorem exists_threshold {R q : ℝ} (hR : 0 < R) (hq : 1 ≤ q) {K : ℕ} (hK : 1 ≤ K)
    (hqK : q ^ K ≤ 2) (g : ℤ → ℝ) (U : Finset ℤ) :
    ∃ a : ℝ, 4 * R ≤ a ∧ q * a ≤ 8 * R ∧
      (K : ℝ) * ((U.filter (fun s => a < g s ∧ g s ≤ q * a)).card : ℝ) ≤ U.card := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ → Finset ℤ, ∀ j, B j =
      U.filter (fun s => 4 * R * q ^ j < g s ∧ g s ≤ q * (4 * R * q ^ j)) :=
    ⟨_, fun _ => rfl⟩
  have hdisj : ∀ i j, i < j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro s hi hj
    rw [hBdef, Finset.mem_filter] at hi hj
    have h1 : q * (4 * R * q ^ i) = 4 * R * q ^ (i + 1) := by ring
    have h2 : q ^ (i + 1) ≤ q ^ j := pow_le_pow_right₀ hq hij
    have h3 : 4 * R * q ^ (i + 1) ≤ 4 * R * q ^ j :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith [hi.2.2, hj.2.1]
  have hpd : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdisj i j h
    · exact (hdisj j i h).symm
  have hsum : ∑ j ∈ Finset.range K, (B j).card ≤ U.card := by
    rw [← Finset.card_biUnion hpd]
    refine Finset.card_le_card (Finset.biUnion_subset.mpr (fun j _ => ?_))
    rw [hBdef]
    exact Finset.filter_subset _ _
  have hsumR : ∑ j ∈ Finset.range K, (K : ℝ) * ((B j).card : ℝ) ≤
      ∑ _j ∈ Finset.range K, (U.card : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (Nat.cast_nonneg K)
  obtain ⟨j, hj, hle⟩ :=
    Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr (by omega)) hsumR
  rw [Finset.mem_range] at hj
  rw [hBdef] at hle
  refine ⟨4 * R * q ^ j, ?_, ?_, hle⟩
  · have h1 : 1 ≤ q ^ j := one_le_pow₀ hq
    have h2 : 4 * R * 1 ≤ 4 * R * q ^ j := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  · have h1 : q ^ (j + 1) ≤ q ^ K := pow_le_pow_right₀ hq hj
    have h2 : q * (4 * R * q ^ j) = 4 * R * q ^ (j + 1) := by ring
    have h3 : 4 * R * q ^ (j + 1) ≤ 4 * R * 2 :=
      mul_le_mul_of_nonneg_left (h1.trans hqK) (by linarith)
    rw [h2]
    linarith

/-- **One interval (properties (b), (c), (d), TeX 1153-1165).** Let `g ≥ 0` have
mass at most `R N` on `Ico t (t + N)`, let `a ≥ 4 R`, `δ ≤ 1 / 2`, and assume
`g > a` at the `L` points `t, …, t + L - 1`, where `δ L ≥ 2`. Then there is
`m` with `L ≤ m < N` such that the number of points `s ∈ Ico t (t + m)` with
`g s ≤ a` lies in `[δ m / 2, δ m]`. -/
theorem exists_interval {g : ℤ → ℝ} (hg0 : ∀ t, 0 ≤ g t) {R a δ : ℝ} (hR : 0 < R)
    (ha : 4 * R ≤ a) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {N : ℕ} (hN : 1 ≤ N) (t : ℤ)
    (hsum : ∑ s ∈ Finset.Ico t (t + N), g s ≤ R * N)
    (L : ℕ) (hL : ∀ j : ℕ, j < L → a < g (t + j)) (hL1 : 1 ≤ L) (hδL : 2 ≤ δ * L) :
    ∃ m : ℕ, L ≤ m ∧ m < N ∧
      δ * m / 2 ≤ (((Finset.Ico t (t + m)).filter (fun s => g s ≤ a)).card : ℝ) ∧
      (((Finset.Ico t (t + m)).filter (fun s => g s ≤ a)).card : ℝ) ≤ δ * m := by
  -- `c j`: the number of low points among the first `j` points
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ j : ℕ,
      c j = ((Finset.Ico t (t + (j : ℤ))).filter (fun s => g s ≤ a)).card :=
    ⟨_, fun _ => rfl⟩
  have hc_zero : ∀ j : ℕ, j ≤ L → c j = 0 := by
    intro j hj
    rw [hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs
    rw [Finset.mem_Ico] at hs
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, s = t + i := ⟨(s - t).toNat, by omega⟩
    exact not_le.mpr (hL i (by omega))
  have hc_succ : ∀ j : ℕ, c (j + 1) ≤ c j + 1 := by
    intro j
    have e : Finset.Ico t (t + ((j + 1 : ℕ) : ℤ)) =
        insert (t + (j : ℤ)) (Finset.Ico t (t + (j : ℤ))) := by
      ext s
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      omega
    rw [hc, hc, e, Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_le _ _
    · exact Nat.le_succ _
  -- `P j`: the low points among the first `j` points have proportion at most `δ`
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Prop, ∀ j : ℕ, P j ↔ (c j : ℝ) ≤ δ * j :=
    ⟨fun j => (c j : ℝ) ≤ δ * j, fun _ => Iff.rfl⟩
  have : DecidablePred P := Classical.decPred P
  have hP1 : P 1 := by
    rw [hP, hc_zero 1 hL1]
    simp only [Nat.cast_zero, Nat.cast_one, mul_one]
    exact hδ0.le
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  -- (b): the proportion bound fails at length `N`
  have hnotN : ¬ P N := by
    intro hPN
    rw [hP, hc] at hPN
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Ico t (t + (N : ℤ)))
      (fun s => g s ≤ a)
    have hcardI : (Finset.Ico t (t + (N : ℤ))).card = N := by simp
    rw [hcardI] at hsplit
    have hsplitR : (((Finset.Ico t (t + (N : ℤ))).filter (fun s => g s ≤ a)).card : ℝ) +
        (((Finset.Ico t (t + (N : ℤ))).filter (fun s => ¬ g s ≤ a)).card : ℝ) = N := by
      exact_mod_cast hsplit
    have hhigh : a * (((Finset.Ico t (t + (N : ℤ))).filter (fun s => ¬ g s ≤ a)).card : ℝ) ≤
        ∑ s ∈ Finset.Ico t (t + (N : ℤ)), g s := by
      calc a * (((Finset.Ico t (t + (N : ℤ))).filter (fun s => ¬ g s ≤ a)).card : ℝ)
          = ∑ _s ∈ (Finset.Ico t (t + (N : ℤ))).filter (fun s => ¬ g s ≤ a), a := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ s ∈ (Finset.Ico t (t + (N : ℤ))).filter (fun s => ¬ g s ≤ a), g s :=
            Finset.sum_le_sum (fun s hs => (not_le.mp (Finset.mem_filter.mp hs).2).le)
        _ ≤ ∑ s ∈ Finset.Ico t (t + (N : ℤ)), g s :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun s _ _ => hg0 s)
    have hδN : δ * N ≤ 1 / 2 * N := mul_le_mul_of_nonneg_right hδ1 (by positivity)
    have h1 : (N : ℝ) / 2 ≤
        (((Finset.Ico t (t + (N : ℤ))).filter (fun s => ¬ g s ≤ a)).card : ℝ) := by
      linarith
    have h2 : 4 * R * (((Finset.Ico t (t + (N : ℤ))).filter (fun s => ¬ g s ≤ a)).card : ℝ) ≤
        a * (((Finset.Ico t (t + (N : ℤ))).filter (fun s => ¬ g s ≤ a)).card : ℝ) :=
      mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
    have h3 : 4 * R * ((N : ℝ) / 2) ≤
        4 * R * (((Finset.Ico t (t + (N : ℤ))).filter (fun s => ¬ g s ≤ a)).card : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h4 : 0 < R * N := by positivity
    linarith
  -- the maximal admissible length
  obtain ⟨m, hm⟩ : ∃ m, Nat.findGreatest P N = m := ⟨_, rfl⟩
  have hPm : P m := hm ▸ Nat.findGreatest_spec hN hP1
  have hmN : m ≤ N := hm ▸ Nat.findGreatest_le N
  have hm_lt : m < N := lt_of_le_of_ne hmN (fun h => hnotN (h ▸ hPm))
  have hnP : ¬ P (m + 1) :=
    Nat.findGreatest_is_greatest (by rw [hm]; exact Nat.lt_succ_self m) hm_lt
  -- (c): the interval reaches past the first `L` points
  have hLm : L ≤ m := by
    by_contra hlt
    apply hnP
    rw [hP, hc_zero (m + 1) (by omega), Nat.cast_zero]
    positivity
  refine ⟨m, hLm, hm_lt, ?_, ?_⟩
  · -- (d)
    have h1 : δ * ((m : ℝ) + 1) < (c (m + 1) : ℝ) := by
      have := not_le.mp (fun h => hnP ((hP (m + 1)).mpr h))
      push_cast at this
      exact this
    have h2 : (c (m + 1) : ℝ) ≤ (c m : ℝ) + 1 := by exact_mod_cast hc_succ m
    have h3 : (L : ℝ) ≤ m := by exact_mod_cast hLm
    have h4 : δ * L ≤ δ * m := mul_le_mul_of_nonneg_left h3 hδ0.le
    rw [← hc]
    linarith
  · rw [← hc]
    exact (hP m).mp hPm

/-- **Greedy disjoint covering (TeX 1126-1151).** Every point `t` of the finite set
`H` comes with a length `m t ≥ 1`. Then there is `T ⊆ H` such that the intervals
`Ico t (t + m t)`, `t ∈ T`, are pairwise disjoint and cover `H`. -/
theorem exists_greedy (m : ℤ → ℕ) (H : Finset ℤ) (hm : ∀ t ∈ H, 1 ≤ m t) :
    ∃ T : Finset ℤ, T ⊆ H ∧
      ((T : Set ℤ).PairwiseDisjoint fun t => Finset.Ico t (t + m t)) ∧
      ∀ s ∈ H, ∃ t ∈ T, s ∈ Finset.Ico t (t + m t) := by
  induction H using Finset.strongInduction with
  | H H ih =>
    rcases H.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    have ht₀H : H.min' hne ∈ H := H.min'_mem hne
    obtain ⟨t₀, ht₀⟩ : ∃ t₀, H.min' hne = t₀ := ⟨_, rfl⟩
    rw [ht₀] at ht₀H
    have hmin : ∀ s ∈ H, t₀ ≤ s := fun s hs => by
      rw [← ht₀]
      exact H.min'_le s hs
    have hsub : H.filter (fun s => t₀ + m t₀ ≤ s) ⊆ H := Finset.filter_subset _ _
    have hss : H.filter (fun s => t₀ + m t₀ ≤ s) ⊂ H := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => ?_⟩
      have h1 : t₀ ∈ H.filter (fun s => t₀ + m t₀ ≤ s) := by
        rw [h]
        exact ht₀H
      have h2 := (Finset.mem_filter.mp h1).2
      have h3 := hm t₀ ht₀H
      omega
    obtain ⟨T', hT'sub, hT'dis, hT'cov⟩ := ih _ hss (fun t ht => hm t (hsub ht))
    refine ⟨insert t₀ T', Finset.insert_subset ht₀H (hT'sub.trans hsub), ?_, ?_⟩
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨hT'dis, fun t ht _ => ?_⟩
      have h1 : t₀ + m t₀ ≤ t := (Finset.mem_filter.mp (hT'sub (Finset.mem_coe.mp ht))).2
      show Disjoint (Finset.Ico t₀ (t₀ + m t₀)) (Finset.Ico t (t + m t))
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rw [Finset.mem_Ico] at hs1 hs2
      omega
    · intro s hs
      by_cases h : t₀ + m t₀ ≤ s
      · obtain ⟨t, ht, hst⟩ := hT'cov s (Finset.mem_filter.mpr ⟨hs, h⟩)
        exact ⟨t, Finset.mem_insert_of_mem ht, hst⟩
      · exact ⟨t₀, Finset.mem_insert_self _ _,
          Finset.mem_Ico.mpr ⟨hmin s hs, by omega⟩⟩

end Tikhomirov.L2Update
