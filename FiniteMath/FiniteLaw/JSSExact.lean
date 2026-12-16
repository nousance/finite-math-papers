module

public import FiniteMath.FiniteLaw.JSSLimit

@[expose] public section

/-!
# Exact corank has the same exponential base

For a fixed nontrivial law, the exponential base decreases strictly
with each extra missing dimension. Consequently the extra tail is
exponentially small even relative to the tail at the requested corank.
-/

namespace JSS
open Filter Finset
open scoped Classical Topology
noncomputable section

variable {F : Type*} [Field F] {ι : Type} [Fintype ι]

namespace Exact

def base (a : ι → F) (w : ι → ℝ) (k : ℕ) : ℝ :=
  max ((∑ i, if a i = 0 then w i else 0)^k) (∑ i, w i^(k+1))

def tail (a : ι → F) (w : ι → ℝ) (k n : ℕ) : ℝ :=
  ∑ X : Matrix (Fin n) (Fin n) ι,
    if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0

def mass (a : ι → F) (w : ι → ℝ) (k n : ℕ) : ℝ :=
  ∑ X : Matrix (Fin n) (Fin n) ι,
    if (X.map a).rank + k = n then ∏ i, ∏ j, w (X i j) else 0

theorem split_tail (a : ι → F) (w : ι → ℝ) (k n : ℕ) :
    tail a w k n = mass a w k n + tail a w (k+1) n := by
  unfold tail mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro X _
  split_ifs <;> first | omega | simp

theorem tail_nonneg (a : ι → F) {w : ι → ℝ} (hpos : ∀ i, 0 < w i) (k n : ℕ) :
    0 ≤ tail a w k n := by
  apply sum_nonneg
  intro X _
  split
  · exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => (hpos _).le
  · exact le_rfl

variable [Nontrivial ι]

theorem base_pos (a : ι → F) {w : ι → ℝ} (hpos : ∀ i, 0 < w i) (k : ℕ) :
    0 < base a w k :=
  (sum_pos (fun i _ => pow_pos (hpos i) (k+1)) univ_nonempty).trans_le (le_max_right _ _)

/-- The collision mass and the zero-letter alternative both lie strictly
below the preceding maximum. This also covers an absent zero letter. -/
theorem base_drop (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (k : ℕ) :
    base a w (k+1) < base a w k := by
  have proper (E : ι → Prop) [DecidablePred E] (j : ι) (hj : ¬ E j) :
      (∑ i, if E i then w i else 0) < 1 := by
    rw [← hsum]
    apply sum_lt_sum
    · intro i _
      split
      · exact le_rfl
      · exact (hpos i).le
    · exact ⟨j, mem_univ _, by rw [ite_eq_right hj]; exact hpos j⟩
  have hw (i : ι) : w i < 1 := by
    obtain ⟨j, hj⟩ := exists_ne i
    simpa using proper (fun x => x = i) j hj
  have hnonzero : ∃ j, a j ≠ 0 := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    by_contra! hall
    exact hij (ha ((hall i).trans (hall j).symm))
  obtain ⟨j, hj⟩ := hnonzero
  let p : ℝ := ∑ i, if a i = 0 then w i else 0
  have hp : 0 ≤ p := sum_nonneg fun i _ => by
    split
    · exact (hpos i).le
    · exact le_rfl
  have hp' : p < 1 := proper (fun x => a x = 0) j hj
  apply max_lt
  · rcases hp.eq_or_lt with he | hp0
    · change p ^ (k+1) < _
      rw [← he, zero_pow (Nat.succ_ne_zero _)]
      exact base_pos a hpos k
    · refine lt_of_lt_of_le ?_ (le_max_left _ _)
      change p ^ (k+1) < p ^ k
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hp0 _) hp'
  · refine lt_of_lt_of_le ?_ (le_max_right _ _)
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro i _
    rw [pow_succ (w i) (k+1)]
    exact mul_lt_of_lt_one_right (pow_pos (hpos i) _) (hw i)

variable [Algebra ℚ F]

theorem smaller_tail (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (k : ℕ) :
    ∃ T : ℝ, 0 < T ∧ T < base a w k ∧
      ∀ᶠ n : ℕ in atTop, tail a w (k+1) n ≤ T^n := by
  obtain ⟨T, hT, hTM⟩ := exists_between (base_drop a ha w hpos hsum k)
  refine ⟨T, (base_pos a hpos _).trans hT, hTM, ?_⟩
  exact product_upper a ha w hpos hsum (k+1) (Nat.succ_pos _) T
    ((le_max_left _ _).trans_lt hT) ((le_max_right _ _).trans_lt hT)

end Exact

open Exact
variable [Algebra ℚ F] [Nontrivial ι]

/-- The relative error between the exact mass and the tail is exponentially small. -/
theorem exact_corank_relative (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ n : ℕ in atTop,
      (1-c^n) * tail a w k n ≤ mass a w k n ∧ mass a w k n ≤ tail a w k n := by
  obtain ⟨T, hT, hTM, hnext⟩ := smaller_tail a ha w hpos hsum k
  have hM := base_pos a hpos k
  refine ⟨T / base a w k, div_pos hT hM, (div_lt_one hM).mpr hTM, ?_⟩
  filter_upwards [hnext, eventually_ge_atTop (k+1)] with n hn hkn
  have hl : base a w k ^ n ≤ tail a w k n :=
    product_lower_of_weights a w (fun i => (hpos i).le) hsum k n hkn
  have hcharge : tail a w (k+1) n ≤ (T / base a w k)^n * tail a w k n := by
    refine hn.trans ?_
    rw [div_pow]
    exact (div_mul_cancel₀ _ (pow_pos hM n).ne').ge.trans
      (mul_le_mul_of_nonneg_left hl (div_nonneg (pow_pos hT n).le (pow_pos hM n).le))
  have he := split_tail a w k n
  constructor
  · rw [sub_mul, one_mul]
    linarith only [he, hcharge]
  · linarith only [he, tail_nonneg a hpos (k+1) n]

/-- The nth root of the probability of rank exactly n−k tends to the same
base as the nth root for rank at most n−k. -/
theorem exact_corank_limit (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ =>
      (∑ X : Matrix (Fin n) (Fin n) ι,
        if (X.map a).rank + k = n then ∏ i, ∏ j, w (X i j) else 0) ^ (n:ℝ)⁻¹)
      atTop (𝓝 (max ((∑ i, if a i = 0 then w i else 0)^k) (∑ i, w i^(k+1)))) := by
  change Tendsto (fun n : ℕ => mass a w k n ^ (n:ℝ)⁻¹) atTop (𝓝 (base a w k))
  obtain ⟨T, hT, hTM, hnext⟩ := smaller_tail a ha w hpos hsum k
  have hM := base_pos a hpos k
  have hlim : Tendsto (fun n : ℕ => tail a w k n ^ (n:ℝ)⁻¹) atTop (𝓝 (base a w k)) :=
    fixed_corank_limit a ha w hpos hsum k hk
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let Y := max T (base a w k - ε/2)
  have hY : 0 < Y := hT.trans_le (le_max_left _ _)
  have hYM : Y < base a w k := max_lt hTM (sub_lt_self _ (half_pos hε))
  have hsmall := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hY hM).le
    ((div_lt_one hM).mpr hYM)
  filter_upwards [hnext, eventually_ge_atTop (k+1),
    hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlim.eventually (gt_mem_nhds (lt_add_of_pos_right (base a w k) hε))]
    with n hn hkn hhalf hu
  have hl : base a w k ^ n ≤ tail a w k n :=
    product_lower_of_weights a w (fun i => (hpos i).le) hsum k n hkn
  have hcharge := hn.trans (pow_le_pow_left₀ hT.le (show T ≤ Y from le_max_left _ _) n)
  have he := split_tail a w k n
  have hlower : Y^n ≤ mass a w k n := by
    change (Y / base a w k)^n < 1 / 2 at hhalf
    rw [div_pow, div_lt_iff₀ (pow_pos hM n)] at hhalf
    linarith only [hhalf, hl, hcharge, he]
  have hupper : mass a w k n ≤ tail a w k n := by
    linarith only [he, tail_nonneg a hpos (k+1) n]
  have hl' := Real.rpow_le_rpow (pow_pos hY n).le hlower
    (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  have hu' := Real.rpow_le_rpow ((pow_pos hY n).le.trans hlower) hupper
    (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast hY.le (by omega : n ≠ 0)] at hl'
  change tail a w k n ^ (n:ℝ)⁻¹ < base a w k + ε at hu
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith only [hl', show base a w k - ε / 2 ≤ Y from le_max_right _ _, hε]
  · linarith only [hu, hu']

end
end JSS
