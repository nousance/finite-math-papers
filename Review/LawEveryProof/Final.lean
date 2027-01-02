module

public import Review.LawEveryProof.Append
public import Review.LawEveryProof.Exact
public import Review.LawEveryProof.Sup
public import Review.FiniteLaw.Solution

@[expose] public section

/-!
# Corollary 16.3 and Theorem 1.2 from Propositions 16.1 and 16.2

The two propositions are hypotheses here, in the form of the statement file `LawEverySteps`. The rate for each fixed
corank is Theorem 1.1, proved in `Review.FiniteLaw`.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset Filter Matrix
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

/-- The assertion of Proposition 16.1. -/
def LargeBound (a : ι → F) (w : ι → ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ n → k ≤ n →
    tail a w n n k ≤ (n + 1) * C ^ n * largest w ^ ((n : ℝ) * k - γ * (n : ℝ) ^ 2)

/-- The assertion of Proposition 16.2. -/
def SmallBound (a : ι → F) (w : ι → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 8 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ ρ * n →
    tail a w n n k ≤ largest w ^ ((1 - 6 * δ) * n * k)

/-- The assertion of Corollary 16.3. -/
def EveryBound (a : ι → F) (w : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ k : ℕ, 1 ≤ k → k ≤ n →
    tail a w n n k ≤ largest w ^ ((1 - ε) * n * k)

/-- The factor `(n+1) C^n` is absorbed by the exponent. -/
theorem absorb (p C γ : ℝ) (hp : 0 < p) (hp' : p < 1) (hC : 0 < C) (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ n ≥ N, ((n : ℝ) + 1) * C ^ n ≤ p ^ (-(γ * (n : ℝ) ^ 2)) := by
  have hL : 0 < -Real.log p := neg_pos.2 (Real.log_neg hp hp')
  obtain ⟨N, hN⟩ := exists_nat_ge ((1 + |Real.log C|) / (γ * -Real.log p))
  refine ⟨N, fun n hn => ?_⟩
  have h1 : 1 + |Real.log C| ≤ n * (γ * -Real.log p) := by
    rw [← div_le_iff₀ (mul_pos hγ hL)]
    exact hN.trans (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : C ^ n = Real.exp (n * Real.log C) := by rw [Real.exp_natCast_mul, Real.exp_log hC]
  rw [Real.rpow_def_of_pos hp, h2]
  calc ((n : ℝ) + 1) * Real.exp (n * Real.log C) ≤ Real.exp n * Real.exp (n * Real.log C) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = Real.exp (n * (1 + Real.log C)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h3 : (n : ℝ) * (1 + Real.log C) ≤ n * (n * (γ * -Real.log p)) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self (Real.log C)]) hn0
        linarith

/-- Corollary 16.3. -/
theorem every_of_large_small [Nontrivial ι] (a : ι → F) (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1)
    (h1 : LargeBound a w) (h2 : SmallBound a w) : EveryBound a w := by
  have hp0 := largest_pos w hw
  have hp1 := largest_lt_one w hw hs
  intro ε hε hε1
  obtain ⟨ρ, hρ, nB, h4⟩ := h2 (ε / 8) (by linarith) (by linarith)
  set ρ' : ℝ := min ρ (1 / 2)
  have hρ0 : 0 < ρ' := lt_min hρ (by norm_num)
  have hρ1 : ρ' ≤ 1 / 2 := min_le_right _ _
  have hρρ : ρ' ≤ ρ := min_le_left _ _
  have hγ : 0 < ε * ρ' / 2 := by positivity
  obtain ⟨C, hC, h3⟩ := h1 (ε * ρ' / 2) hγ (by nlinarith)
  obtain ⟨nA, hA⟩ := absorb (largest w) C (ε * ρ' / 2) hp0 hp1 hC hγ
  refine ⟨max (max nA nB) 1, fun n hn k hk hkn => ?_⟩
  have hnA : nA ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnB : nB ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_cases hsmall : (k : ℝ) ≤ ρ * n
  · refine (h4 n hnB k hk hsmall).trans (Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le ?_)
    nlinarith [mul_nonneg hn0 hk0]
  · have hbig : ρ * n < (k : ℝ) := not_le.mp hsmall
    refine (h3 n k hn1 hkn).trans ((mul_le_mul_of_nonneg_right (hA n hnA) (Real.rpow_nonneg hp0.le _)).trans ?_)
    rw [← Real.rpow_add hp0]
    refine Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le ?_
    have h5 : ρ' * n ≤ (k : ℝ) := le_trans (mul_le_mul_of_nonneg_right hρρ hn0) hbig.le
    have h6 : ε * (ρ' * n * n) ≤ ε * (k * n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 hn0) hε.le
    nlinarith

theorem tail_nonneg (a : ι → F) (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) (m n k : ℕ) : 0 ≤ tail a w m n k := by
  rw [tail_eq_mass]
  exact mass_nonneg w hw _

theorem exactMass_nonneg (a : ι → F) (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) (m n k : ℕ) : 0 ≤ exactMass a w m n k := by
  rw [exactMass_eq_mass]
  exact mass_nonneg w hw _

theorem exactMass_le_tail (a : ι → F) (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) (m n k : ℕ) :
    exactMass a w m n k ≤ tail a w m n k := by
  rw [tail_eq_mass, exactMass_eq_mass]
  exact mass_mono w hw fun X hX => hX.le

variable [Nontrivial ι]

/-- A statement for all large `n` at each `k`, and one for all `k ≥ k₀` with a common cutoff, give a common cutoff. -/
theorem common_cutoff (Q : ℕ → ℕ → Prop) (k₀ : ℕ) (h1 : ∀ k, 1 ≤ k → ∀ᶠ n in atTop, Q n k)
    (h2 : ∃ N, ∀ n ≥ N, ∀ k ≥ k₀, k ≤ n - 1 → Q n k) : ∃ N, ∀ n ≥ N, ∀ k, 1 ≤ k → k ≤ n - 1 → Q n k := by
  obtain ⟨N, hN⟩ := h2
  have h3 : ∀ᶠ n in atTop, ∀ k ∈ Finset.Ico 1 k₀, Q n k :=
    (Finset.eventually_all _).2 fun k hk => h1 k (Finset.mem_Ico.1 hk).1
  obtain ⟨N', hN'⟩ := eventually_atTop.1 h3
  refine ⟨max N N', fun n hn k hk hkn => ?_⟩
  by_cases h : k < k₀
  · exact hN' n (le_trans (le_max_right _ _) hn) k (Finset.mem_Ico.2 ⟨hk, h⟩)
  · exact hN n (le_trans (le_max_left _ _) hn) k (not_lt.1 h) hkn

/-- The upper bound of Theorem 1.2 for square matrices. -/
theorem upper_tail [Algebra ℚ F] (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (h : EveryBound a w) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k, 1 ≤ k → k ≤ n - 1 → tail a w n n k ≤ base a w k ^ ((1 - ε) * n) := by
  have hp0 := largest_pos w hw
  have hp1 := largest_lt_one w hw hs
  refine common_cutoff _ ⌈2 / ε⌉₊ (fun k hk => ?_) ?_
  · obtain ⟨hM0, hM1⟩ := base_mem a ha w hw hs k hk
    have hlt : base a w k < base a w k ^ (1 - ε) := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt hM0 hM1 (show 1 - ε < 1 by linarith)
    have hrate : Tendsto (fun n : ℕ => tail a w n n k ^ (n : ℝ)⁻¹) atTop (𝓝 (base a w k)) :=
      FiniteMath.Review.FiniteLaw.weighted_rate a ha w hw hs k hk
    filter_upwards [hrate.eventually_lt_const hlt, eventually_ge_atTop 1] with n h1 hn1
    have hn : (0 : ℝ) < n := by exact_mod_cast hn1
    have h0 := tail_nonneg a w (fun s => (hw s).le) n n k
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h1.le hn.le
    rwa [← Real.rpow_mul h0, ← Real.rpow_mul hM0.le, inv_mul_cancel₀ hn.ne', Real.rpow_one] at h2
  · obtain ⟨N, hN⟩ := h (ε / 2) (by linarith) (by linarith)
    refine ⟨N, fun n hn k hk hkn => ?_⟩
    have hkε : 2 ≤ ε * k := by
      have h1 : 2 / ε ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
      rw [div_le_iff₀ hε] at h1
      linarith
    have hk1 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      simp [this] at hkε
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine (hN n hn k hk1 (by omega)).trans ?_
    calc largest w ^ ((1 - ε / 2) * n * k) ≤ largest w ^ (((k + 1 : ℕ) : ℝ) * ((1 - ε) * n)) := by
          refine Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le ?_
          push_cast
          have h5 : ((k : ℝ) + 1) * (1 - ε) ≤ (1 - ε / 2) * k := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right h5 hn0]
      _ = (largest w ^ (k + 1)) ^ ((1 - ε) * n) := by rw [Real.rpow_mul hp0.le, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hp0.le _) (base_bounds a ha w hw hs k).1
          (mul_nonneg (by linarith) hn0)

/-- The lower bound of Theorem 1.2 for exact corank. It needs neither proposition. -/
theorem lower_exact [Algebra ℚ F] (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k, 1 ≤ k → k ≤ n - 1 → base a w k ^ ((1 + ε) * n) ≤ exactMass a w n n k := by
  have hp0 := largest_pos w hw
  have hp1 := largest_lt_one w hw hs
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1
  have hq : 0 < (1 - largest w) * (1 / 2) := mul_pos (by linarith) (by norm_num)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (hpow.eventually_lt_const hq)
  refine common_cutoff _ (max k₁ 1) (fun k hk => ?_) ?_
  · obtain ⟨hM0, hM1⟩ := base_mem a ha w hw hs k hk
    have hlt : base a w k ^ (1 + ε) < base a w k := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt hM0 hM1 (show 1 < 1 + ε by linarith)
    have hrate : Tendsto (fun n : ℕ => exactMass a w n n k ^ (n : ℝ)⁻¹) atTop (𝓝 (base a w k)) :=
      FiniteMath.Review.FiniteLaw.exact_rate a ha w hw hs k hk
    filter_upwards [hrate.eventually_const_lt hlt, eventually_ge_atTop 1] with n h1 hn1
    have hn : (0 : ℝ) < n := by exact_mod_cast hn1
    have h0 := exactMass_nonneg a w (fun s => (hw s).le) n n k
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) h1.le hn.le
    rwa [← Real.rpow_mul h0, ← Real.rpow_mul hM0.le, inv_mul_cancel₀ hn.ne', Real.rpow_one] at h2
  · have hpε : largest w ^ ε < 1 := Real.rpow_lt_one hp0.le hp1 hε
    have h4 := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp0.le ε) hpε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hpow.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).and
      (h4.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)))
    refine ⟨max N 1, fun n hn k hk hkn => ?_⟩
    obtain ⟨h5, h6⟩ := hN n (le_trans (le_max_left _ _) hn)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
    obtain ⟨hM0, hM1⟩ := base_mem a ha w hw hs k hk1
    have h7 : largest w ^ (k + 1) / (1 - largest w) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith), mul_comm]
      exact (hk₁ (k + 1) (by have := le_trans (le_max_left _ _) hk; omega)).le
    refine le_trans ?_ (exact_ge a ha w hw hs hp1 n k (by omega) h7 h5.le)
    have h8 : base a w k ≤ largest w :=
      (base_bounds a ha w hw hs k).2.trans (pow_le_of_le_one hp0.le hp1.le (by omega))
    have h9 : base a w k ^ (ε * n) ≤ 1 / 4 := by
      rw [Real.rpow_mul hM0.le, Real.rpow_natCast]
      exact (pow_le_pow_left₀ (Real.rpow_nonneg hM0.le _) (Real.rpow_le_rpow hM0.le h8 hε.le) n).trans h6.le
    rw [add_mul, one_mul, Real.rpow_add hM0, Real.rpow_natCast, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h9 (pow_nonneg hM0.le n)

/-- Theorem 1.2 from the bound with base `p`. -/
theorem every_corank [Algebra ℚ F] (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (h : EveryBound a w) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ k, 1 ≤ k → k ≤ n - 1 →
        base a w k ^ n ≤ tail a w n n k ∧ tail a w n n k ≤ base a w k ^ ((1 - ε) * n)) ∧
      (∀ k, 1 ≤ k → k ≤ n - 1 →
        base a w k ^ ((1 + ε) * n) ≤ exactMass a w n n k ∧ exactMass a w n n k ≤ base a w k ^ ((1 - ε) * n)) ∧
      ∀ m k, 1 ≤ k → k < m → m ≤ n →
        base a w k ^ n ≤ tail a w m n k ∧ tail a w m n k ≤ base a w k ^ ((1 - ε) * n) := by
  have hw' := fun s => (hw s).le
  obtain ⟨N₁, h1⟩ := upper_tail a ha w hw hs h ε hε hε'
  obtain ⟨N₂, h2⟩ := lower_exact a ha w hw hs ε hε
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h3 := h1 n (le_trans (le_max_left _ _) hn)
  have h4 := h2 n (le_trans (le_max_right _ _) hn)
  exact ⟨fun k hk hkn => ⟨lower_bound a w hw' hs n n k (by omega), h3 k hk hkn⟩,
    fun k hk hkn => ⟨h4 k hk hkn, (exactMass_le_tail a w hw' n n k).trans (h3 k hk hkn)⟩,
    fun m k hk hkm hmn => ⟨lower_bound a w hw' hs m n k hkm,
      (tail_le_square a w hw hs m n k hmn).trans (h3 k hk (by omega))⟩⟩

/-- The supremum form of Theorem 1.2 from the bound with base `p`. -/
theorem relative_error [Algebra ℚ F] (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (h : EveryBound a w) :
    Tendsto (error a w fun n k => tail a w n n k) atTop (𝓝 0) ∧
    Tendsto (error a w fun n k => exactMass a w n n k) atTop (𝓝 0) := by
  refine relative_error_of_bounds a ha w hw hs fun ε hε hε' => ?_
  obtain ⟨n₀, h1⟩ := every_corank a ha w hw hs h ε hε hε'
  exact ⟨n₀, fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.1⟩⟩

end FiniteMath.LawEvery
