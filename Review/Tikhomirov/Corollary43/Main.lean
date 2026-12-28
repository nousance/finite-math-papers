module

public import Review.Tikhomirov.Statements
public import Review.Tikhomirov.Corollary43.TestFunction
public import Review.Tikhomirov.Corollary43.Average
public import Review.Tikhomirov.Corollary43.Box

@[expose] public section

/-!
# Corollary 4.3 from Theorem 4.2

The deduction of TeX 621-666, in three forms.

* Pointwise in all parameters, with explicit constants
  (`anticoncentration_explicit`): if the conclusion of Theorem 4.2 holds at
  `(δ, p, ε', K, M)` with constants `L, n₀, η`, then the conclusion of
  Corollary 4.3 holds at `(δ, p, ε, K, M)` for every `ε ≥ ε'`, with
  `L_{4.3} = 32 L` and threshold `max(n₀, 1, ⌈1/η²⌉)`. The number `32` is
  `2/c`, `c = 1/16` being the constant of TeX 645 (`testFun_ge`).
* Pointwise in `δ, p, K` (`anticoncentrationAt_of_two`,
  `anticoncentrationAt_of_forall_averagingAt`): `AveragingAt δ p ε' K` is the
  body of `Statements.averaging` at fixed parameters and
  `AnticoncentrationAt δ ε p K` the body of `Statements.anticoncentration`.
  For `ε < p` the theorem is used at `ε' = ε`, for `ε ≥ p` at `ε' = p/2`.
* Global: `anticoncentration_of_averaging :
  Statements.averaging → Statements.anticoncentration`.

The range of `ε`. Corollary 4.3 is stated for `ε ∈ (0, 1]` and Theorem 4.2 for
`ε ∈ (0, p)`. The hypothesis `N ≤ (1 - p + ε)^{-n}` is monotone in `ε`: it
implies `N ≤ (1 - p + ε')^{-n}` for every `0 < ε' ≤ ε` (`le_inv_pow_of_le`).
So the corollary at `ε` follows from the theorem at any `ε' ≤ ε`, `ε' < p`.
For `ε ≥ p` the hypothesis says `N = 1` (`eq_one_of_le_inv_pow`); this fact is
not needed for the deduction.

The non-strict inequality. The proof in the paper ends with the set
`{x : L(…) > L_{4.2}/(c N)}` (TeX 661-664; `card_filter_lt_le_of_prob_le`
with `1/c = 16`); the statement has `≥ L_{4.3} N^{-1}`, which is contained in
it when `L_{4.3} > L_{4.2}/c` (`card_filter_le_of_prob_le`, `L_{4.3} = 32 L_{4.2}`).
-/

namespace Tikhomirov.Corollary43

open Finset

noncomputable section

/-! ## The statements at fixed parameters -/

/-- The body of `Statements.averaging` (Theorem 4.2) at fixed `δ, p, ε, K`:
there is `L > 0` such that for every `M ≥ 1` there are `n₀ ≥ 1`, `η ∈ (0, 1]`
with the probability bound. No range of the parameters is assumed. -/
def AveragingAt (δ p ε K : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ M : ℝ, 1 ≤ M →
    ∃ n₀ : ℕ, ∃ η : ℝ, 1 ≤ n₀ ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ n N : ℕ, n₀ ≤ n → 1 ≤ N → (N : ℝ) ≤ ((1 - p + ε) ^ n)⁻¹ →
      ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
      ∀ f : ℤ → ℝ, IsL1Density f → LogLipschitz η f →
        prob (unifBox A)
            (fun X => L / (N * Real.sqrt n) < linfNorm (bernAvg p f fun i => (X i : ℤ)))
          ≤ Real.exp (-(M * n))

open Classical in
/-- The body of `Statements.anticoncentration` (Corollary 4.3) at fixed
`δ, ε, p, K`. No range of the parameters is assumed. -/
def AnticoncentrationAt (δ ε p K : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ M : ℝ, 1 ≤ M →
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ n N : ℕ, n₀ ≤ n → 1 ≤ N → (N : ℝ) ≤ ((1 - p + ε) ^ n)⁻¹ →
      ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
        (((Fintype.piFinset A).filter fun x : Fin n → ℤ =>
            L / N ≤ bernLevy p (fun i => (x i : ℝ)) (Real.sqrt n)).card : ℝ)
          ≤ Real.exp (-(M * n)) * ((Fintype.piFinset A).card : ℝ)

/-- `Statements.averaging` is `AveragingAt` on the range of Theorem 4.2. -/
theorem averaging_iff :
    Statements.averaging ↔
      ∀ δ p ε K : ℝ, 0 < δ → δ ≤ 1 → 0 < p → p ≤ 1 / 2 → 0 < ε → ε < p → 1 ≤ K →
        AveragingAt δ p ε K :=
  Iff.rfl

/-- `Statements.anticoncentration` is `AnticoncentrationAt` on the range of
Corollary 4.3. -/
theorem anticoncentration_iff :
    Statements.anticoncentration ↔
      ∀ δ ε p K : ℝ, 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 → 0 < p → p ≤ 1 / 2 → 1 ≤ K →
        AnticoncentrationAt δ ε p K :=
  Iff.rfl

/-! ## The range of `ε` -/

/-- The hypothesis `N ≤ (1 - p + ε)^{-n}` is monotone in `ε`. -/
theorem le_inv_pow_of_le {p ε ε' : ℝ} (hp1 : p ≤ 1) (hε' : 0 < ε') (hε : ε' ≤ ε) {n : ℕ}
    {N : ℝ} (h : N ≤ ((1 - p + ε) ^ n)⁻¹) : N ≤ ((1 - p + ε') ^ n)⁻¹ := by
  have h0 : 0 < 1 - p + ε' := by linarith
  exact h.trans (inv_anti₀ (pow_pos h0 n) (pow_le_pow_left₀ h0.le (by linarith) n))

/-- For `ε ≥ p` the hypothesis `1 ≤ N ≤ (1 - p + ε)^{-n}` of Corollary 4.3
forces `N = 1`. -/
theorem eq_one_of_le_inv_pow {p ε : ℝ} (hε : p ≤ ε) {n N : ℕ} (hN : 1 ≤ N)
    (h : (N : ℝ) ≤ ((1 - p + ε) ^ n)⁻¹) : N = 1 := by
  have h1 : (1 : ℝ) ≤ (1 - p + ε) ^ n := one_le_pow₀ (by linarith)
  have h2 : (N : ℝ) ≤ 1 := h.trans (inv_le_one_of_one_le₀ h1)
  have h3 : N ≤ 1 := by exact_mod_cast h2
  omega

/-! ## The counting step (TeX 631-665) -/

open Classical in
/-- TeX 635-664 for the test function: a bound for the probability that
`‖f_{𝒜,p,n}‖_∞ > L (N√n)^{-1}` is a bound for the proportion of `x ∈ 𝒜` with
`L(∑ b_i x_i, √n) > 16 L / N`. Here `16 = 1/c` (TeX 661-664). -/
theorem card_filter_lt_le_of_prob_le {p L B : ℝ} {n N : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 1 ≤ n) (hN : 1 ≤ N) (A : Fin n → Finset ℤ)
    (H : prob (unifBox A)
        (fun X => L / (N * Real.sqrt n) < linfNorm (bernAvg p (testFun n) fun i => (X i : ℤ)))
      ≤ B) :
    (((Fintype.piFinset A).filter fun x : Fin n → ℤ =>
        16 * L / N < bernLevy p (fun i => (x i : ℝ)) (Real.sqrt n)).card : ℝ)
      ≤ B * ((Fintype.piFinset A).card : ℝ) := by
  have hs0 := sqrt_cast_pos hn
  have hs0' := hs0.ne'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0' := hN0.ne'
  have key : ∀ x : Fin n → ℤ, 16 * L / N < bernLevy p (fun i => (x i : ℝ)) (Real.sqrt n) →
      L / (N * Real.sqrt n) < linfNorm (bernAvg p (testFun n) x) := by
    intro x hx
    have h := mul_bernLevy_le_linfNorm hp0 hp1 (f := testFun n) (a := 1 / (16 * Real.sqrt n))
      (B := 1 / mass n) (H := Real.sqrt n) (testFun_nonneg hn) (testFun_le hn) (testFun_ge hn)
      (by positivity) x
    have hc : (0 : ℝ) < 1 / (16 * Real.sqrt n) := one_div_pos.mpr (mul_pos (by norm_num) hs0)
    have e : 1 / (16 * Real.sqrt n) * (16 * L / N) = L / (N * Real.sqrt n) := by
      field_simp
    calc L / (N * Real.sqrt n) = 1 / (16 * Real.sqrt n) * (16 * L / N) := e.symm
      _ < 1 / (16 * Real.sqrt n) * bernLevy p (fun i => (x i : ℝ)) (Real.sqrt n) :=
          mul_lt_mul_of_pos_left hx hc
      _ ≤ linfNorm (bernAvg p (testFun n) x) := h
  have hE := prob_unifBox_mul_card A
    (fun x : Fin n → ℤ => L / (N * Real.sqrt n) < linfNorm (bernAvg p (testFun n) x))
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (le_of_eq_of_le hE.symm (mul_le_mul_of_nonneg_right H (Nat.cast_nonneg _)))
  exact monotone_filter_right _ fun x _ hx => key x hx

open Classical in
/-- The same with the non-strict inequality of the statement of Corollary 4.3
(TeX 617-619) and the constant `32 L` in place of `16 L`. -/
theorem card_filter_le_of_prob_le {p L B : ℝ} {n N : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 1 ≤ n) (hN : 1 ≤ N) (hL : 0 < L) (A : Fin n → Finset ℤ)
    (H : prob (unifBox A)
        (fun X => L / (N * Real.sqrt n) < linfNorm (bernAvg p (testFun n) fun i => (X i : ℤ)))
      ≤ B) :
    (((Fintype.piFinset A).filter fun x : Fin n → ℤ =>
        32 * L / N ≤ bernLevy p (fun i => (x i : ℝ)) (Real.sqrt n)).card : ℝ)
      ≤ B * ((Fintype.piFinset A).card : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (card_filter_lt_le_of_prob_le hp0 hp1 hn hN A H)
  refine monotone_filter_right _ fun x _ hx => lt_of_lt_of_le ?_ hx
  have h1 : 0 < L / N := div_pos hL hN0
  have e1 : 16 * L / N = 16 * (L / N) := by ring
  have e2 : 32 * L / N = 32 * (L / N) := by ring
  rw [e1, e2]
  linarith

/-! ## The deduction with explicit constants -/

open Classical in
/-- **Corollary 4.3 from Theorem 4.2, at fixed parameters and with explicit
constants** (TeX 621-666). Suppose the conclusion of Theorem 4.2 holds at
`(δ, p, ε', K, M)` with constants `L > 0`, `n₀`, `η > 0` (hypothesis `H`).
Then for every `ε ≥ ε'` the conclusion of Corollary 4.3 holds at
`(δ, p, ε, K, M)` with `L_{4.3} = 32 L` and for
`n ≥ max(n₀, 1, ⌈1/η²⌉)`. Only `0 < p ≤ 1` and `ε' > 0` are used; `δ`, `K`,
`M` are arbitrary, and admissibility is used only to apply `H`. -/
theorem anticoncentration_explicit {δ p ε ε' K L M η : ℝ} {n₀ : ℕ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε' : 0 < ε') (hε : ε' ≤ ε) (hL : 0 < L) (hη : 0 < η)
    (H : ∀ n N : ℕ, n₀ ≤ n → 1 ≤ N → (N : ℝ) ≤ ((1 - p + ε') ^ n)⁻¹ →
      ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
      ∀ f : ℤ → ℝ, IsL1Density f → LogLipschitz η f →
        prob (unifBox A)
            (fun X => L / (N * Real.sqrt n) < linfNorm (bernAvg p f fun i => (X i : ℤ)))
          ≤ Real.exp (-(M * n)))
    (n N : ℕ) (hn : max (max n₀ 1) ⌈1 / η ^ 2⌉₊ ≤ n) (hN : 1 ≤ N)
    (hNle : (N : ℝ) ≤ ((1 - p + ε) ^ n)⁻¹)
    (A : Fin n → Finset ℤ) (hA : Admissible N n K δ A) :
    (((Fintype.piFinset A).filter fun x : Fin n → ℤ =>
        32 * L / N ≤ bernLevy p (fun i => (x i : ℝ)) (Real.sqrt n)).card : ℝ)
      ≤ Real.exp (-(M * n)) * ((Fintype.piFinset A).card : ℝ) := by
  have hn0 : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnη : 1 / η ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
  exact card_filter_le_of_prob_le hp0.le hp1 hn1 hN hL A
    (H n N hn0 hN (le_inv_pow_of_le hp1 hε' hε hNle) A hA (testFun n)
      (isL1Density_testFun hn1) (logLipschitz_testFun_of_le hn1 hη hnη))

/-! ## The deduction at fixed `δ, p, K` -/

/-- Theorem 4.2 at `(δ, p, ε', K)` gives Corollary 4.3 at `(δ, p, ε, K)` for
every `ε ≥ ε'`, with `L_{4.3}(δ, ε, p, K) = 32 L_{4.2}(δ, ε', p, K)`. -/
theorem anticoncentrationAt_of_averagingAt {δ p ε ε' K : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε' : 0 < ε') (hε : ε' ≤ ε) (h : AveragingAt δ p ε' K) : AnticoncentrationAt δ ε p K := by
  obtain ⟨L, hL, hM⟩ := h
  refine ⟨32 * L, by positivity, fun M hM1 => ?_⟩
  obtain ⟨n₀, η, _, hη0, _, H⟩ := hM M hM1
  exact ⟨max (max n₀ 1) ⌈1 / η ^ 2⌉₊, le_max_of_le_left (le_max_right _ _),
    fun n N hn hN hNle A hA =>
      anticoncentration_explicit hp0 hp1 hε' hε hL hη0 H n N hn hN hNle A hA⟩

/-- Corollary 4.3 at `(δ, p, ε, K)`, `ε > 0`, from Theorem 4.2 at
`(δ, p, ε, K)` if `ε < p` and at `(δ, p, p/2, K)` if `ε ≥ p`. So
`L_{4.3}(δ, ε, p, K) = 32 L_{4.2}(δ, ε, p, K)` for `ε < p` and
`= 32 L_{4.2}(δ, p/2, p, K)` for `ε ≥ p`. -/
theorem anticoncentrationAt_of_two {δ p ε K : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (h1 : ε < p → AveragingAt δ p ε K) (h2 : p ≤ ε → AveragingAt δ p (p / 2) K) :
    AnticoncentrationAt δ ε p K := by
  by_cases hεp : ε < p
  · exact anticoncentrationAt_of_averagingAt hp0 hp1 hε le_rfl (h1 hεp)
  · have hpε : p ≤ ε := not_lt.mp hεp
    exact anticoncentrationAt_of_averagingAt hp0 hp1 (half_pos hp0) (by linarith) (h2 hpε)

/-- **Corollary 4.3 from Theorem 4.2, at fixed `δ, p, K`.** If the body of
Theorem 4.2 holds at `(δ, p, ε', K)` for every `ε' ∈ (0, p)` then the body of
Corollary 4.3 holds at `(δ, p, ε, K)` for every `ε > 0`. Nothing is assumed
about `δ` and `K`. -/
theorem anticoncentrationAt_of_forall_averagingAt {δ p K : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (h : ∀ ε' : ℝ, 0 < ε' → ε' < p → AveragingAt δ p ε' K) {ε : ℝ} (hε : 0 < ε) :
    AnticoncentrationAt δ ε p K :=
  anticoncentrationAt_of_two hp0 hp1 hε (fun hεp => h ε hε hεp)
    (fun _ => h (p / 2) (half_pos hp0) (by linarith))

/-! ## The global deduction -/

/-- **Corollary 4.3 follows from Theorem 4.2** (TeX 621-666). -/
theorem anticoncentration_of_averaging (h : Statements.averaging) :
    Statements.anticoncentration := by
  intro δ ε p K hδ0 hδ1 hε0 _ hp0 hp1 hK
  exact anticoncentrationAt_of_forall_averagingAt hp0 (by linarith)
    (fun ε' h0 h1 => h δ p ε' K hδ0 hδ1 hp0 hp1 h0 h1 hK) hε0

end

end Tikhomirov.Corollary43
