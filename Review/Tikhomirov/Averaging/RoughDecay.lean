module

public import Review.Tikhomirov.Averaging.Union
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-!
# Proposition 4.5: rough decay of `‖f_{𝒜,p,ℓ}‖_∞` (TeX 731-747, 843-945)

`roughDecay_of_lkrBernoulli : Statements.lkrBernoulli → Statements.roughDecay`.

With `C` the constant of the Lévy–Kolmogorov–Rogozin inequality, `κ` the
constant of Lemma 4.6, `η = min(δ, κ)`, `δ₀ = η/2`:

* `L = max(1, 32 C p / (ε √(δ₀ p)) · exp(4 (M + 10)/η))`,
* `n₀ = ⌈4/η⌉`.

The proof is the paper's: Lemma 4.6 puts the event inside a union over
`t ∈ D`, `v ∈ {0,1}ⁿ` of the events "at least `r` non-decay times
`i + 1 > δ₀ n`" (`exists_manyNoDecay_of_large`); each has probability at most
`2ⁿ qʳ` by Lemma 4.4, Markov's inequality and the sequential bound
(`prob_manyNoDecay_le`); `|D| 4ⁿ qʳ ≤ e^{10 n} e^{-(M+10) n}`.

No upper bound on `δ` is used: `roughDecay_le_one_of_lkrBernoulli` is the
statement with `δ ≤ 1` in place of `δ < 1`.
-/

namespace Tikhomirov.Averaging

open Finset

noncomputable section

/-! ## Arithmetic -/

/-- `|D| ≤ e⁸` for `e = exp n`: here `Nr = N ≤ e`, `nr = n ≤ e`, `sq = √n`,
`Fc = |F|`, `Dc = |D|`. -/
theorem card_arith {e Nr nr sq Fc Dc : ℝ} (he2 : 2 ≤ e) (hN0 : 0 ≤ Nr) (hNe : Nr ≤ e)
    (hn0 : 0 ≤ nr) (hne : nr ≤ e) (hsq0 : 0 ≤ sq) (hsq : sq ≤ nr)
    (hF : Fc ≤ Nr * sq) (hD : Dc ≤ Fc * (4 * nr ^ 2 * Nr + 1)) : Dc ≤ e ^ 8 := by
  have he0 : 0 ≤ e := by linarith
  have h1 : Fc ≤ e ^ 2 := by
    calc Fc ≤ Nr * sq := hF
      _ ≤ e * e := mul_le_mul hNe (hsq.trans hne) hsq0 he0
      _ = e ^ 2 := by ring
  have h2 : nr ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hn0 hne 2
  have h3 : nr ^ 2 * Nr ≤ e ^ 2 * e := mul_le_mul h2 hNe hN0 (by positivity)
  have h4 : (8 : ℝ) ≤ e ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he2 3
    norm_num at this
    exact this
  have h5 : 4 * nr ^ 2 * Nr + 1 ≤ e ^ 6 := by
    have h6 : e ^ 6 = e ^ 3 * e ^ 3 := by ring
    have h7 : e ^ 2 * e = e ^ 3 := by ring
    rw [h6]
    nlinarith
  calc Dc ≤ Fc * (4 * nr ^ 2 * Nr + 1) := hD
    _ ≤ e ^ 2 * e ^ 6 := mul_le_mul h1 h5 (by positivity) (by positivity)
    _ = e ^ 8 := by ring

/-- The conditional bound `q` of TeX 925 in closed form. -/
theorem q_eq {C p ε L Nr sn s : ℝ} (hp : p ≠ 0) (hε : ε ≠ 0) (hL : L ≠ 0) (hN : Nr ≠ 0)
    (hsn : sn ≠ 0) (hs : s ≠ 0) :
    8 * (2 * C / (sn * s)) / (Nr * (ε * L / (2 * p) / (Nr * sn)))
      = 32 * C * p / (ε * s) / L := by
  field_simp
  ring

theorem div_le_exp_neg {c L Θ : ℝ} (hL : 0 < L) (h : c * Real.exp Θ ≤ L) :
    c / L ≤ Real.exp (-Θ) := by
  rw [div_le_iff₀ hL]
  calc c = Real.exp (-Θ) * (c * Real.exp Θ) := by
        rw [mul_comm c, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-Θ) * L := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

theorem pow_le_exp_neg {q Θ η M nr : ℝ} {r : ℕ} (hq0 : 0 ≤ q) (hq : q ≤ Real.exp (-Θ))
    (hΘ : Θ = 4 * (M + 10) / η) (hη : 0 < η) (hM : 0 ≤ M + 10) (hr : η * nr / 4 ≤ r) :
    q ^ r ≤ Real.exp (-((M + 10) * nr)) := by
  have hη' : η ≠ 0 := hη.ne'
  have hΘ0 : 0 ≤ Θ := by
    rw [hΘ]
    exact div_nonneg (mul_nonneg (by norm_num) hM) hη.le
  have h1 : Θ * (η * nr / 4) ≤ Θ * r := mul_le_mul_of_nonneg_left hr hΘ0
  have h2 : Θ * (η * nr / 4) = (M + 10) * nr := by
    rw [hΘ]
    field_simp
  calc q ^ r ≤ Real.exp (-Θ) ^ r := pow_le_pow_left₀ hq0 hq r
    _ = Real.exp (r * -Θ) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (-((M + 10) * nr)) := Real.exp_le_exp.mpr (by linarith)

/-! ## The probability estimate with explicit parameters -/

open Classical in
/-- Proposition 4.5 with explicit parameters: `η` at most `δ` and at most the
constant of Lemma 4.6, `L ≥ 1` and `L ≥ 32 C p/(ε √(η p/2)) exp(4 (M+10)/η)`,
`η n ≥ 4`. -/
theorem prob_large_le {C : ℝ} (hC : 0 < C) (hlkr : LkrWith C) {M p δ ε η L K : ℝ} (hM : 0 < M)
    (hp : 0 < p) (hp2 : p ≤ 1 / 2) (hε : 0 < ε) (hεp : ε < p) (hη0 : 0 < η) (hηδ : η ≤ δ)
    (hηκ : η ≤ -Real.log ((1 - p + ε) / (1 - p + ε / 2)) / (2 * Real.log (1 - p + ε / 2)))
    (hL1 : 1 ≤ L)
    (hLc : 32 * C * p / (ε * Real.sqrt (η / 2 * p)) * Real.exp (4 * (M + 10) / η) ≤ L)
    {f : ℤ → ℝ} (hf : IsL1Density f) {n ℓ N : ℕ} (hℓ : ℓ ≤ n) (hn : 4 ≤ η * n)
    (hnℓ : (n : ℝ) / 2 ≤ ℓ) (hN : 1 ≤ N) (hN2 : N ≤ 2 ^ n) {A : Fin n → Finset ℤ}
    (hA : Admissible N n K δ A) :
    prob (unifBox A) (fun X => max (L / (N * Real.sqrt n)) ((1 - p + ε) ^ ℓ * linfNorm f)
        < linfNorm (fAvg p f (fun i => (X i : ℤ)) ℓ hℓ)) ≤ Real.exp (-(M * n)) := by
  have hLpos : 0 < L := by linarith
  have hnpos : (0 : ℝ) < n := by
    by_contra hcon
    have h0 : (n : ℝ) ≤ 0 := not_lt.mp hcon
    linarith [mul_nonneg hη0.le (neg_nonneg.mpr h0)]
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := by exact_mod_cast hnpos
    exact_mod_cast this
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hs : 0 < Real.sqrt (η / 2 * p) := Real.sqrt_pos.mpr (by positivity)
  -- parameters
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = ε * L / (2 * p) / (N * Real.sqrt n) := ⟨_, rfl⟩
  have hτ : 0 < τ := by
    rw [hτdef]
    exact div_pos (div_pos (mul_pos hε hLpos) (by linarith)) (mul_pos hNr hsn)
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = 2 * C / Real.sqrt (η / 2 * n * min p (1 - p)) := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = ⌈η * n - η / 2 * n - 1⌉₊ := ⟨_, rfl⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = 4 * (M + 10) / η := ⟨_, rfl⟩
  have hδ₀n : 1 ≤ η / 2 * n := by linarith
  have hθ : 0 < L / (N * Real.sqrt n) := div_pos hLpos (mul_pos hNr hsn)
  obtain ⟨F, hF, hFc⟩ := exists_finset_large hf hθ
  obtain ⟨D, hDdef⟩ : ∃ D, D = F.biUnion (fun s =>
      Icc (s - 2 * (n : ℤ) * ((n : ℤ) * N)) (s + 2 * (n : ℤ) * ((n : ℤ) * N))) := ⟨_, rfl⟩
  have hlaw : ∀ X : ∀ i, ↥(A i), 0 ≤ unifBox A X :=
    piW_nonneg fun i a => by unfold unif; positivity
  -- the union bound
  have hstep1 : prob (unifBox A) (fun X => max (L / (N * Real.sqrt n))
        ((1 - p + ε) ^ ℓ * linfNorm f) < linfNorm (fAvg p f (fun i => (X i : ℤ)) ℓ hℓ))
      ≤ prob (unifBox A) (fun X => ∃ t ∈ D, ∃ v ∈ (univ : Finset (Fin n → Bool)),
          ManyNoDecay p f A τ (η / 2 * n) ℓ r t v X) := by
    refine prob_mono hlaw fun X hX => ?_
    rw [hDdef, hτdef, hrdef]
    exact exists_manyNoDecay_of_large hp hp2 hε hεp hLpos.le hℓ hnℓ hηκ (by positivity) hf hA
      hF X hX
  have hstep2 : prob (unifBox A) (fun X => ∃ t ∈ D, ∃ v ∈ (univ : Finset (Fin n → Bool)),
        ManyNoDecay p f A τ (η / 2 * n) ℓ r t v X)
      ≤ ∑ t ∈ D, prob (unifBox A) (fun X => ∃ v ∈ (univ : Finset (Fin n → Bool)),
          ManyNoDecay p f A τ (η / 2 * n) ℓ r t v X) :=
    prob_exists_le hlaw D fun t X => ∃ v ∈ (univ : Finset (Fin n → Bool)),
      ManyNoDecay p f A τ (η / 2 * n) ℓ r t v X
  have hstep3 : ∀ t : ℤ, prob (unifBox A) (fun X => ∃ v ∈ (univ : Finset (Fin n → Bool)),
        ManyNoDecay p f A τ (η / 2 * n) ℓ r t v X)
      ≤ ∑ v : Fin n → Bool, prob (unifBox A) (ManyNoDecay p f A τ (η / 2 * n) ℓ r t v) :=
    fun t => prob_exists_le hlaw univ fun v X => ManyNoDecay p f A τ (η / 2 * n) ℓ r t v X
  have hstep4 : ∀ (t : ℤ) (v : Fin n → Bool),
      prob (unifBox A) (ManyNoDecay p f A τ (η / 2 * n) ℓ r t v)
        ≤ (2 : ℝ) ^ n * (8 * B₁ / (N * τ)) ^ r := fun t v =>
    prob_manyNoDecay_le hC hlkr ℓ hp (by linarith) hN hδ₀n (by linarith) hτ hB₁ hf hA v t r
  have hcardv : ((univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have htot : prob (unifBox A) (fun X => max (L / (N * Real.sqrt n))
        ((1 - p + ε) ^ ℓ * linfNorm f) < linfNorm (fAvg p f (fun i => (X i : ℤ)) ℓ hℓ))
      ≤ (D.card : ℝ) * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * (8 * B₁ / (N * τ)) ^ r)) := by
    refine hstep1.trans (hstep2.trans ?_)
    calc ∑ t ∈ D, prob (unifBox A) (fun X => ∃ v ∈ (univ : Finset (Fin n → Bool)),
          ManyNoDecay p f A τ (η / 2 * n) ℓ r t v X)
        ≤ ∑ _t ∈ D, ∑ _v : Fin n → Bool, (2 : ℝ) ^ n * (8 * B₁ / (N * τ)) ^ r :=
          sum_le_sum fun t _ => (hstep3 t).trans (sum_le_sum fun v _ => hstep4 t v)
      _ = (D.card : ℝ) * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * (8 * B₁ / (N * τ)) ^ r)) := by
          rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hcardv]
  -- the bound on `q`
  have hq0 : 0 ≤ 8 * B₁ / (N * τ) := by
    have hB0 : 0 ≤ B₁ := by
      rw [hB₁]
      exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
    exact div_nonneg (mul_nonneg (by norm_num) hB0) (mul_pos hNr hτ).le
  have hq : 8 * B₁ / (N * τ) ≤ Real.exp (-Θ) := by
    have hmin : min p (1 - p) = p := min_eq_left (by linarith)
    have hsq : Real.sqrt (η / 2 * n * p) = Real.sqrt n * Real.sqrt (η / 2 * p) := by
      have e : η / 2 * n * p = n * (η / 2 * p) := by ring
      rw [e, Real.sqrt_mul (Nat.cast_nonneg n)]
    have hqe : 8 * B₁ / (N * τ) = 32 * C * p / (ε * Real.sqrt (η / 2 * p)) / L := by
      rw [hB₁, hτdef, hmin, hsq]
      exact q_eq hp.ne' hε.ne' hLpos.ne' hNr.ne' hsn.ne' hs.ne'
    rw [hqe]
    rw [← hΘ] at hLc
    exact div_le_exp_neg hLpos hLc
  have hr : η * n / 4 ≤ r := by
    have h1 : η * n - η / 2 * n - 1 ≤ r := by
      rw [hrdef]
      exact Nat.le_ceil _
    linarith
  have hqr : (8 * B₁ / (N * τ)) ^ r ≤ Real.exp (-((M + 10) * n)) :=
    pow_le_exp_neg hq0 hq hΘ hη0 (by linarith) hr
  -- the bound on `|D|`
  have he_n : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  have he2 : (2 : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  have h2n : (2 : ℝ) ^ n ≤ Real.exp n := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2e n
      _ = Real.exp n := by rw [← Real.exp_natCast_mul, mul_one]
  have hNe : (N : ℝ) ≤ Real.exp n := by
    have : (N : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hN2
    exact this.trans h2n
  have hsqn : Real.sqrt n ≤ n := (Real.sqrt_le_left hnpos.le).mpr (by nlinarith)
  have hFN : (F.card : ℝ) ≤ N * Real.sqrt n := by
    have h1 : (F.card : ℝ) * L ≤ N * Real.sqrt n := by
      have h2 : (F.card : ℝ) * L / (N * Real.sqrt n) ≤ 1 := by
        rw [mul_div_assoc]
        exact hFc
      exact (div_le_one (mul_pos hNr hsn)).mp h2
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hL1).trans h1
  have hDF : (D.card : ℝ) ≤ F.card * (4 * (n : ℝ) ^ 2 * N + 1) := by
    have h1 := card_biUnion_Icc_le F (m := 2 * (n : ℤ) * ((n : ℤ) * N)) (by positivity)
    rw [← hDdef] at h1
    refine h1.trans (le_of_eq ?_)
    push_cast
    ring
  have hD8 : (D.card : ℝ) ≤ Real.exp n ^ 8 :=
    card_arith he2 hNr.le hNe hnpos.le he_n hsn.le hsqn hFN hDF
  -- conclusion
  have he0 : 0 ≤ Real.exp n := (Real.exp_pos _).le
  have hfin : Real.exp n ^ 8 * (Real.exp n * (Real.exp n * Real.exp (-((M + 10) * n))))
      = Real.exp (-(M * n)) := by
    have h10 : Real.exp n ^ 8 * (Real.exp n * (Real.exp n * Real.exp (-((M + 10) * n))))
        = Real.exp n ^ 10 * Real.exp (-((M + 10) * n)) := by ring
    have hten : ((10 : ℕ) : ℝ) = 10 := by norm_num
    rw [h10, ← Real.exp_natCast_mul, ← Real.exp_add, hten]
    congr 1
    ring
  calc prob (unifBox A) (fun X => max (L / (N * Real.sqrt n))
        ((1 - p + ε) ^ ℓ * linfNorm f) < linfNorm (fAvg p f (fun i => (X i : ℤ)) ℓ hℓ))
      ≤ (D.card : ℝ) * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * (8 * B₁ / (N * τ)) ^ r)) := htot
    _ ≤ Real.exp n ^ 8 * (Real.exp n * (Real.exp n * Real.exp (-((M + 10) * n)))) :=
        mul_le_mul hD8
          (mul_le_mul h2n (mul_le_mul h2n hqr (pow_nonneg hq0 r) he0)
            (mul_nonneg (by positivity) (pow_nonneg hq0 r)) he0)
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg hq0 r)))
          (by positivity)
    _ = Real.exp (-(M * n)) := hfin

/-! ## Proposition 4.5 -/

/-- **Proposition 4.5 for `δ ∈ (0, 1]`** (TeX 731-747) from the
Lévy–Kolmogorov–Rogozin inequality: the statement `Statements.roughDecay` with
`δ < 1` replaced by `δ ≤ 1`. (The proof uses no upper bound on `δ`, and not
`K > 0`.) -/
theorem roughDecay_le_one_of_lkrBernoulli (h : Statements.lkrBernoulli) :
    ∀ M p δ ε : ℝ, 0 < M → 0 < p → p ≤ 1 / 2 → 0 < δ → δ ≤ 1 → 0 < ε → ε < p →
      ∃ L : ℝ, ∃ n₀ : ℕ, 0 < L ∧
        ∀ f : ℤ → ℝ, IsL1Density f →
        ∀ (n ℓ N : ℕ) (hℓ : ℓ ≤ n) (K : ℝ), n₀ ≤ n → (n : ℝ) / 2 ≤ ℓ → 1 ≤ N → N ≤ 2 ^ n →
          0 < K →
        ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
          prob (unifBox A)
              (fun X => max (L / (N * Real.sqrt n)) ((1 - p + ε) ^ ℓ * linfNorm f)
                < linfNorm (fAvg p f (fun i => (X i : ℤ)) ℓ hℓ))
            ≤ Real.exp (-(M * n)) := by
  obtain ⟨C, hC, hlkr⟩ := h
  intro M p δ ε hM hp hp2 hδ _ hε hεp
  have hρ2 : 0 < 1 - p + ε / 2 := by linarith
  have hρ21 : 1 - p + ε / 2 < 1 := by linarith
  have hρ12 : 1 - p + ε / 2 < 1 - p + ε := by linarith
  have hlog2 : Real.log (1 - p + ε / 2) < 0 := Real.log_neg hρ2 hρ21
  have hlog1 : 0 < Real.log ((1 - p + ε) / (1 - p + ε / 2)) :=
    Real.log_pos ((one_lt_div hρ2).mpr hρ12)
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = -Real.log ((1 - p + ε) / (1 - p + ε / 2))
      / (2 * Real.log (1 - p + ε / 2)) := ⟨_, rfl⟩
  have hκ : 0 < κ := by
    rw [hκdef]
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  obtain ⟨η, hηdef⟩ : ∃ η, η = min δ κ := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hηdef]
    exact lt_min hδ hκ
  have hηδ : η ≤ δ := by
    rw [hηdef]
    exact min_le_left _ _
  have hηκ : η ≤ κ := by
    rw [hηdef]
    exact min_le_right _ _
  obtain ⟨c, hcdef⟩ : ∃ c, c = 32 * C * p / (ε * Real.sqrt (η / 2 * p))
      * Real.exp (4 * (M + 10) / η) := ⟨_, rfl⟩
  refine ⟨max 1 c, ⌈4 / η⌉₊, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro f hf n ℓ N hℓ K hn hnℓ hN hN2 _ A hA
  have hn4 : 4 ≤ η * n := by
    have h1 : 4 / η ≤ (n : ℝ) := Nat.ceil_le.mp hn
    have h2 := (div_le_iff₀ hη0).mp h1
    linarith
  rw [hκdef] at hηκ
  exact prob_large_le hC hlkr hM hp hp2 hε hεp hη0 hηδ hηκ (le_max_left _ _)
    (by rw [← hcdef]; exact le_max_right _ _) hf hℓ hn4 hnℓ hN hN2 hA

/-- **Proposition 4.5** (rough decay; TeX 731-747) from the
Lévy–Kolmogorov–Rogozin inequality for weighted Bernoulli sums. -/
theorem roughDecay_of_lkrBernoulli (h : Statements.lkrBernoulli) : Statements.roughDecay := by
  intro M p δ ε hM hp hp2 hδ hδ1 hε hεp
  exact roughDecay_le_one_of_lkrBernoulli h M p δ ε hM hp hp2 hδ hδ1.le hε hεp

end

end Tikhomirov.Averaging
