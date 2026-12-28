module

public import Review.Tikhomirov.Statements
public import Review.Tikhomirov.Statements4
public import Review.Tikhomirov.Theorem42.Params
public import Review.Tikhomirov.Theorem42.Blocks

@[expose] public section

/-!
# Proof of Theorem 4.2 from Lemma 4.4, Proposition 4.5 and Proposition 4.10

TeX 1465-1522. The proof is organized around a core for fixed `δ, p, ε, K`
(`averaging_core`), whose two inputs that depend on `δ` are explicit
hypotheses:

* `RoughDecayAt δ p ε K θ` (RD): the conclusion of Proposition 4.5 for the
  given `δ, p, ε, K` and all `ℓ` with `θ n ≤ ℓ ≤ n`;
* `IntervalBoundAt δ p K θ R̃ n₁` (AC): the deterministic bound
  `∑_{t ∈ I} f_{𝒜,p,ℓ}(t) ≤ R̃/√n` of Lemma 4.4 for every integer interval `I`
  of cardinality `N`, for `n ≥ n₁` and all `ℓ` with `θ n ≤ ℓ ≤ n`.

Here `θ < 1` is a parameter: the proof uses the two inputs only for
`ℓ ≥ ⌈α n⌉`, and it is free to take `α ≥ θ`. The core does not restrict `δ`.

`averaging_core` gives the conclusion of Theorem 4.2 with `L = 16 R̃`, which
does not depend on `M`. The inputs (RD) and (AC) are derived from the bodies
of Proposition 4.5 and Lemma 4.4 at the given `δ` in
`roughDecayAt_of_body` and `intervalBoundAt_of_body` (`θ = 3/4`,
`δ₀ = min(δ, 1/2)`, `R̃ = max(1, C/√(δ₀ p))`), and
`averaging_of_parts_of_lt_one` is Theorem 4.2 for `δ < 1` from
`Statements.auxSimpleAC`, `Statements.roughDecay` and `Statements.refinement`.
The full range `δ ≤ 1` is in `Full.lean`.
-/

namespace Tikhomirov.Theorem42

open Finset

noncomputable section

/-! ## The two inputs and the conclusion, for fixed parameters -/

/-- (RD) The conclusion of Proposition 4.5 (TeX 731-747) for fixed `δ, p, ε, K`
and for `ℓ` restricted to `θ n ≤ ℓ ≤ n`. -/
def RoughDecayAt (δ p ε K θ : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ (L : ℝ) (n₀ : ℕ),
    ∀ f : ℤ → ℝ, IsL1Density f →
    ∀ (n ℓ N : ℕ) (hℓ : ℓ ≤ n), n₀ ≤ n → θ * n ≤ ℓ → 1 ≤ N → N ≤ 2 ^ n →
    ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
      prob (unifBox A)
          (fun X => max (L / (N * Real.sqrt n)) ((1 - p + ε) ^ ℓ * linfNorm f)
            < linfNorm (fAvg p f (fun i => (X i : ℤ)) ℓ hℓ))
        ≤ Real.exp (-(M * n))

/-- (AC) The deterministic bound of Lemma 4.4 (TeX 683-693, as used in
TeX 1502-1506) for fixed `δ, p, K`: for `n ≥ n₁`, `θ n ≤ ℓ ≤ n`, every point
`x` of an `(N, n, K, δ)`-admissible set and every density `f`, the sum of
`f_{𝒜,p,ℓ}` over any `N` consecutive integers is at most `R̃/√n`. -/
def IntervalBoundAt (δ p K θ R : ℝ) (n₁ : ℕ) : Prop :=
  ∀ (n N ℓ : ℕ) (hℓ : ℓ ≤ n), n₁ ≤ n → 1 ≤ N → θ * n ≤ ℓ →
  ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
  ∀ x : Fin n → ℤ, (∀ i, x i ∈ A i) →
  ∀ f : ℤ → ℝ, IsL1Density f →
  ∀ a : ℤ, ∑ t ∈ Finset.Ico a (a + N), fAvg p f x ℓ hℓ t ≤ R / Real.sqrt n

/-- The conclusion of Theorem 4.2 for fixed `δ, p, ε, K`: the body of
`Statements.averaging`. -/
def AveragingAt (δ p ε K : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ M : ℝ, 1 ≤ M →
    ∃ n₀ : ℕ, ∃ η : ℝ, 1 ≤ n₀ ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ n N : ℕ, n₀ ≤ n → 1 ≤ N → (N : ℝ) ≤ ((1 - p + ε) ^ n)⁻¹ →
      ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
      ∀ f : ℤ → ℝ, IsL1Density f → LogLipschitz η f →
        prob (unifBox A)
            (fun X => L / (N * Real.sqrt n) < linfNorm (bernAvg p f fun i => (X i : ℤ)))
          ≤ Real.exp (-(M * n))

/-- `Statements.averaging` is `AveragingAt` for all parameters in the range of
Theorem 4.2. -/
theorem averaging_iff :
    Statements.averaging ↔
      ∀ δ p ε K : ℝ, 0 < δ → δ ≤ 1 → 0 < p → p ≤ 1 / 2 → 0 < ε → ε < p → 1 ≤ K →
        AveragingAt δ p ε K :=
  Iff.rfl

/-! ## The chain of events `ℰ_0, …, ℰ_q` -/

/-- TeX 1499-1518 for one `n`: from the bound for `ℰ_0` (`h0`) and the
conditional bound for one block (`hstep`), for `q` consecutive blocks of `r`
coordinates after the first `ℓ` coordinates,
`P{‖f_{𝒜,p,n}‖_∞ > L_q/D} ≤ (q+1) e`. Here `D` stands for `N √n`. The
coordinates after `ℓ + q r` are averaged without any gain. -/
theorem chain_bound {p R L₀ D e : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hρ0 : 0 ≤ rho p)
    (hρ1 : rho p ≤ 1) (hR : 0 ≤ R) (hL₀ : 16 * R ≤ L₀) (hD : 0 ≤ D) {n : ℕ}
    {A : Fin n → Finset ℤ} (hne : ∀ j, (A j).Nonempty) {f : ℤ → ℝ} (hf : IsL1Density f)
    {ℓ r q : ℕ} (hfit : ℓ + q * r ≤ n)
    (h0 : prob (unifBox A) (fun X => L₀ / D <
        linfNorm (fAvg p f (fun j => (X j : ℤ)) ℓ (le_trans (Nat.le_add_right _ _) hfit))) ≤ e)
    (hstep : ∀ (i : ℕ) (h : i + r ≤ n), ℓ ≤ i → ∀ L : ℝ, 16 * R ≤ L → L ≤ L₀ →
      prob (unifBox A) (fun X =>
          linfNorm (fAvg p f (fun j => (X j : ℤ)) i (le_trans (Nat.le_add_right i r) h))
            ≤ L / D ∧
          rho p * L / D < linfNorm (fAvg p f (fun j => (X j : ℤ)) (i + r) h)) ≤ e) :
    prob (unifBox A)
        (fun X => Lseq R (rho p) L₀ q / D < linfNorm (bernAvg p f fun j => (X j : ℤ)))
      ≤ ((q : ℝ) + 1) * e := by
  have hμ : ∀ X : ∀ j, ↥(A j), 0 ≤ unifBox A X :=
    (IsLaw.pi fun j => isLaw_unif_factor hne j).nonneg
  have hL₀0 : 0 ≤ L₀ := by linarith
  have hidx : ∀ j, j ≤ q → ℓ + j * r ≤ n := fun j hj =>
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right r hj) ℓ) hfit
  have h0' : prob (unifBox A) (fun X =>
      Lseq R (rho p) L₀ 0 / D < supAt p f (fun k => (X k : ℤ)) (ℓ + 0 * r)) ≤ e := by
    refine le_trans (prob_mono hμ fun X hX => ?_) h0
    rw [Lseq_zero hL₀, Nat.zero_mul, Nat.add_zero,
      supAt_of_le p f _ (le_trans (Nat.le_add_right _ _) hfit)] at hX
    exact hX
  have hstep' : ∀ j, j < q → prob (unifBox A) (fun X =>
      supAt p f (fun k => (X k : ℤ)) (ℓ + j * r) ≤ Lseq R (rho p) L₀ j / D ∧
      Lseq R (rho p) L₀ (j + 1) / D < supAt p f (fun k => (X k : ℤ)) (ℓ + (j + 1) * r)) ≤ e := by
    intro j hj
    have e1 : ℓ + (j + 1) * r = ℓ + j * r + r := by ring
    have hi : ℓ + j * r + r ≤ n := by
      have h1 := hidx (j + 1) hj
      rwa [e1] at h1
    refine le_trans (prob_mono hμ fun X hX => ?_)
      (hstep (ℓ + j * r) hi (Nat.le_add_right _ _) _ (le_Lseq R (rho p) L₀ j)
        (Lseq_le hρ0 hρ1 hL₀ hL₀0 j))
    obtain ⟨hX1, hX2⟩ := hX
    rw [supAt_of_le p f _ (le_trans (Nat.le_add_right _ _) hi)] at hX1
    rw [e1, supAt_of_le p f _ hi] at hX2
    exact ⟨hX1, lt_of_le_of_lt
      (div_le_div_of_nonneg_right (rho_mul_Lseq_le hρ1 hR j) hD) hX2⟩
  have hchain := prob_chain_le hμ (fun j X => supAt p f (fun k => (X k : ℤ)) (ℓ + j * r))
    (fun j => Lseq R (rho p) L₀ j / D) q h0' hstep' q le_rfl
  refine le_trans (prob_mono hμ fun X hX => ?_) hchain
  show Lseq R (rho p) L₀ q / D < supAt p f (fun k => (X k : ℤ)) (ℓ + q * r)
  rw [supAt_of_le p f _ (hidx q le_rfl)]
  exact lt_of_lt_of_le hX
    (linfNorm_fAvg_anti hp0 hp1 hf (fun k => (X k : ℤ)) (hidx q le_rfl) le_rfl)

/-! ## The core -/

/-- **Theorem 4.2 for fixed `δ, p, ε, K`, from (RD), (AC) and
Proposition 4.10** (TeX 1465-1522), with `L = 16 R̃`. The thresholds `n₀`, `η`
depend on `M`; the constant `16 R̃` does not. No condition on `δ` or `K` is
used: they enter only through the hypotheses (RD) and (AC). -/
theorem averaging_core {δ p ε K θ R : ℝ} {n₁ : ℕ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hε0 : 0 < ε)
    (hε : ε < p) (hθ : θ < 1) (hR : 1 ≤ R) (hRD : RoughDecayAt δ p (ε / 2) K θ)
    (hAC : IntervalBoundAt δ p K θ R n₁) (hRef : Statements.refinement) :
    ∀ M : ℝ, 1 ≤ M → ∃ n₀ : ℕ, ∃ η : ℝ, 1 ≤ n₀ ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ n N : ℕ, n₀ ≤ n → 1 ≤ N → (N : ℝ) ≤ ((1 - p + ε) ^ n)⁻¹ →
      ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
      ∀ f : ℤ → ℝ, IsL1Density f → LogLipschitz η f →
        prob (unifBox A)
            (fun X => 16 * R / (N * Real.sqrt n) < linfNorm (bernAvg p f fun i => (X i : ℤ)))
          ≤ Real.exp (-(M * n)) := by
  intro M hM
  obtain ⟨L₁, nRD, hRD'⟩ := hRD (2 * M) (by linarith)
  have hp1 : p ≤ 1 := by linarith
  have hρ0 : 0 < rho p := rho_pos hp0 hp
  have hρ1 : rho p < 1 := rho_lt_one hp0
  have hR0 : 0 ≤ R := by linarith
  have hL₀R : 16 * R ≤ max (16 * R) L₁ := le_max_left _ _
  have hL₀1 : L₁ ≤ max (16 * R) L₁ := le_max_right _ _
  generalize max (16 * R) L₁ = L₀ at hL₀R hL₀1
  have hL₀one : 1 ≤ L₀ := by linarith
  obtain ⟨q, hq1, hq⟩ := exists_pow_mul_le hρ0.le hρ1 L₀ (c := 16 * R) (by linarith)
  have ha : 0 < 1 - p + ε := by linarith
  have hb : 0 < 1 - p + ε / 2 := by linarith
  have hba : 1 - p + ε / 2 < 1 - p + ε := by linarith
  obtain ⟨m, hm2, hm1, hmθ, hmpow⟩ := exists_m ha hb hba hθ 2
  obtain ⟨nRef, η, hη0, hη1, hRef'⟩ := hRef p (1 / (2 * (m : ℝ) * q)) R L₀ (2 * M) hp0 hp
    (eps_pos hm1 hq1) (eps_lt_one hm1 hq1) hR hL₀R (by linarith)
  obtain ⟨nsq, hsq⟩ := exists_sq_le_pow (c := (1 - p + ε) / (1 - p + ε / 2))
    ((one_lt_div hb).mpr hba)
  refine ⟨max (max 1 nRD) (max (max n₁ nRef) (max nsq q)), η, by omega, hη0, hη1.le, ?_⟩
  intro n N hn hN1 hN A hA f hf hlip
  have hn1 : 1 ≤ n := by omega
  have hnRD : nRD ≤ n := by omega
  have hnAC : n₁ ≤ n := by omega
  have hnRef : nRef ≤ n := by omega
  have hnsq : nsq ≤ n := by omega
  have hqn : q ≤ n := by omega
  have hN2 : N ≤ 2 ^ n := N_le_two_pow (by linarith) hN
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hD : 0 ≤ (N : ℝ) * Real.sqrt n := (mul_pos hN0 hs).le
  have hne : ∀ j, (A j).Nonempty := fun j => nonempty_of_admissible hA hN1 j
  have hμ : ∀ X : ∀ j, ↥(A j), 0 ≤ unifBox A X :=
    (IsLaw.pi fun j => isLaw_unif_factor hne j).nonneg
  have hℓn : n - n / m ≤ n := Nat.sub_le _ _
  have hθℓ : θ * n ≤ ((n - n / m : ℕ) : ℝ) := theta_mul_le_ell hmθ n
  have hfit : n - n / m + q * ⌊1 / (2 * (m : ℝ) * q) * n⌋₊ ≤ n := by
    have h1 := block_fit hm1 hq1 n
    have h2 := Nat.div_le_self n m
    omega
  have hpow : (1 - p + ε / 2) ^ (n - n / m) ≤ (1 - p + ε) ^ n / Real.sqrt n :=
    pow_ell_le ha hb hba.le hm2 hn1 hmpow (hsq n hnsq)
  have hrough : (1 - p + ε / 2) ^ (n - n / m) * linfNorm f ≤ L₀ / (N * Real.sqrt n) :=
    rough_term_le ha hb.le hf.linfNorm_le_one hL₀one hN1 hn1 hN hpow
  have h0 : prob (unifBox A) (fun X => L₀ / (N * Real.sqrt n) <
      linfNorm (fAvg p f (fun j => (X j : ℤ)) (n - n / m)
        (le_trans (Nat.le_add_right _ _) hfit))) ≤ Real.exp (-(2 * M * n)) := by
    refine le_trans (prob_mono hμ fun X hX => ?_)
      (hRD' f hf n (n - n / m) N hℓn hnRD hθℓ hN1 hN2 A hA)
    exact lt_of_le_of_lt (max_le (div_le_div_of_nonneg_right hL₀1 hD) hrough) hX
  have hstep : ∀ (i : ℕ) (h : i + ⌊1 / (2 * (m : ℝ) * q) * n⌋₊ ≤ n), n - n / m ≤ i →
      ∀ L : ℝ, 16 * R ≤ L → L ≤ L₀ →
      prob (unifBox A) (fun X =>
          linfNorm (fAvg p f (fun j => (X j : ℤ)) i (le_trans (Nat.le_add_right _ _) h))
            ≤ L / (N * Real.sqrt n) ∧
          rho p * L / (N * Real.sqrt n) <
            linfNorm (fAvg p f (fun j => (X j : ℤ)) (i + ⌊1 / (2 * (m : ℝ) * q) * n⌋₊) h))
        ≤ Real.exp (-(2 * M * n)) := by
    intro i h hℓi L hL1 hL2
    have hθi : θ * n ≤ (i : ℝ) := hθℓ.trans (by exact_mod_cast hℓi)
    exact refine_block hp0.le hp1 (Real.exp_pos _).le
      (fun L' h1 h2 => hRef' L' h1 h2 n N hnRef hN1 hN2) hL1 hL2 hN1 hA hf hlip h
      (fun X a => hAC n N i _ hnAC hN1 hθi A hA (fun j => (X j : ℤ)) (fun j => (X j).2) f hf a)
  have hchain := chain_bound hp0.le hp1 hρ0.le hρ1.le hR0 hL₀R hD hne hf hfit h0 hstep
  rw [Lseq_eq hq] at hchain
  exact hchain.trans (succ_mul_exp_le hM hqn)

/-- The conclusion of Theorem 4.2 at `δ, p, ε, K` from (RD) at `ε/2`, (AC) and
Proposition 4.10, with `L = 16 R̃` chosen before `M`. -/
theorem averagingAt_of_inputs {δ p ε K θ R : ℝ} {n₁ : ℕ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (hε0 : 0 < ε) (hε : ε < p) (hθ : θ < 1) (hR : 1 ≤ R) (hRD : RoughDecayAt δ p (ε / 2) K θ)
    (hAC : IntervalBoundAt δ p K θ R n₁) (hRef : Statements.refinement) : AveragingAt δ p ε K :=
  ⟨16 * R, by linarith, averaging_core hp0 hp hε0 hε hθ hR hRD hAC hRef⟩

/-! ## The inputs from Proposition 4.5 and Lemma 4.4 at the given `δ` -/

/-- (RD) from the body of Proposition 4.5 at `p, δ, ε` (for `K > 0` and any
`θ ≥ 1/2`). -/
theorem roughDecayAt_of_body {δ p ε K θ : ℝ} (hK : 0 < K) (hθ : 1 / 2 ≤ θ)
    (h : ∀ M : ℝ, 0 < M → ∃ L : ℝ, ∃ n₀ : ℕ, 0 < L ∧
      ∀ f : ℤ → ℝ, IsL1Density f →
      ∀ (n ℓ N : ℕ) (hℓ : ℓ ≤ n) (K : ℝ), n₀ ≤ n → (n : ℝ) / 2 ≤ ℓ → 1 ≤ N → N ≤ 2 ^ n →
        0 < K →
      ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
        prob (unifBox A)
            (fun X => max (L / (N * Real.sqrt n)) ((1 - p + ε) ^ ℓ * linfNorm f)
              < linfNorm (fAvg p f (fun i => (X i : ℤ)) ℓ hℓ))
          ≤ Real.exp (-(M * n))) :
    RoughDecayAt δ p ε K θ := by
  intro M hM
  obtain ⟨L, n₀, _, H⟩ := h M hM
  refine ⟨L, n₀, fun f hf n ℓ N hℓ hn hθℓ hN1 hN2 A hA =>
    H f hf n ℓ N hℓ K hn ?_ hN1 hN2 hK A hA⟩
  have h1 : (1 / 2 : ℝ) * n ≤ θ * n := mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg n)
  linarith

/-- (AC) from the first conclusion of Lemma 4.4 at `p, δ, K` with
`δ₀ = min(δ, 1/2)`, as in TeX 1474 and 1502-1506, for any `θ > 1/2`:
`R̃ = max(1, C/√(δ₀ p))` and `n₁ ≥ 1/δ₀`. -/
theorem intervalBoundAt_of_body {δ p K θ C : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hδ0 : 0 < δ)
    (hθ : 1 / 2 < θ)
    (H : ∀ (N n ℓ : ℕ) (hℓ : ℓ ≤ n), 1 ≤ N → 1 / min δ (1 / 2) ≤ n → min δ (1 / 2) * n < ℓ →
      ∀ f : ℤ → ℝ, IsL1Density f →
      ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
      ∀ x : Fin n → ℤ, (∀ i, x i ∈ A i) →
      ∀ a b : ℤ, (Finset.Icc a b).card ≤ N →
        ∑ t ∈ Finset.Icc a b, fAvg p f x ℓ hℓ t
          ≤ C / Real.sqrt (min δ (1 / 2) * n * min p (1 - p))) :
    ∃ (R : ℝ) (n₁ : ℕ), 1 ≤ R ∧ IntervalBoundAt δ p K θ R n₁ := by
  have hδ₀0 : 0 < min δ (1 / 2) := lt_min hδ0 (by norm_num)
  have hδ₀2 : min δ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  generalize min δ (1 / 2) = δ₀ at H hδ₀0 hδ₀2
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (1 / δ₀)
  refine ⟨max 1 (C / Real.sqrt (δ₀ * p)), max n₁ 1, le_max_left _ _, ?_⟩
  intro n N ℓ hℓ hn hN1 hθℓ A hA x hx f hf a
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 : 1 / δ₀ ≤ n := hn₁.trans (by exact_mod_cast le_trans (le_max_left _ _) hn)
  have h2 : δ₀ * n < ℓ := by
    have h3 : δ₀ * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right hδ₀2 hnpos.le
    have h4 : 1 / 2 * (n : ℝ) < θ * n := mul_lt_mul_of_pos_right hθ hnpos
    linarith
  have hIco : Finset.Ico a (a + N) = Finset.Icc a (a + N - 1) := by
    ext t
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have key := H N n ℓ hℓ hN1 h1 h2 f hf A hA x hx a (a + N - 1) (by
    rw [Int.card_Icc]
    omega)
  rw [hIco]
  refine key.trans ?_
  have hmin : min p (1 - p) = p := min_eq_left (by linarith)
  have hsq : Real.sqrt (δ₀ * n * min p (1 - p)) = Real.sqrt (δ₀ * p) * Real.sqrt n := by
    rw [hmin, ← Real.sqrt_mul (mul_pos hδ₀0 hp0).le]
    congr 1
    ring
  rw [hsq, ← div_div]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

/-! ## Theorem 4.2 at `δ` from the two bodies at `δ` -/

/-- The conclusion of Theorem 4.2 at `δ, p, ε, K` from the first conclusion of
Lemma 4.4 at `p, δ, K` with `δ₀ = min(δ, 1/2)` and constant `C` (`HAC`), the
body of Proposition 4.5 at `p, δ, ε/2` (`HRD`), and Proposition 4.10. The
constant is `L = 16 max(1, C/√(min(δ, 1/2) p))` (TeX 1474, 1521). No upper
bound on `δ` is used here. -/
theorem averagingAt_of_bodies {δ p ε K C : ℝ} (hδ0 : 0 < δ) (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (hε0 : 0 < ε) (hε : ε < p) (hK : 0 < K)
    (HAC : ∀ (N n ℓ : ℕ) (hℓ : ℓ ≤ n), 1 ≤ N → 1 / min δ (1 / 2) ≤ n →
      min δ (1 / 2) * n < ℓ →
      ∀ f : ℤ → ℝ, IsL1Density f →
      ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
      ∀ x : Fin n → ℤ, (∀ i, x i ∈ A i) →
      ∀ a b : ℤ, (Finset.Icc a b).card ≤ N →
        ∑ t ∈ Finset.Icc a b, fAvg p f x ℓ hℓ t
          ≤ C / Real.sqrt (min δ (1 / 2) * n * min p (1 - p)))
    (HRD : ∀ M : ℝ, 0 < M → ∃ L : ℝ, ∃ n₀ : ℕ, 0 < L ∧
      ∀ f : ℤ → ℝ, IsL1Density f →
      ∀ (n ℓ N : ℕ) (hℓ : ℓ ≤ n) (K : ℝ), n₀ ≤ n → (n : ℝ) / 2 ≤ ℓ → 1 ≤ N → N ≤ 2 ^ n →
        0 < K →
      ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
        prob (unifBox A)
            (fun X => max (L / (N * Real.sqrt n)) ((1 - p + ε / 2) ^ ℓ * linfNorm f)
              < linfNorm (fAvg p f (fun i => (X i : ℤ)) ℓ hℓ))
          ≤ Real.exp (-(M * n)))
    (hRef : Statements.refinement) : AveragingAt δ p ε K := by
  obtain ⟨R, n₁, hR, hACat⟩ :=
    intervalBoundAt_of_body (K := K) (θ := 3 / 4) (C := C) hp0 hp hδ0 (by norm_num) HAC
  have hRDat : RoughDecayAt δ p (ε / 2) K (3 / 4) :=
    roughDecayAt_of_body hK (by norm_num) HRD
  exact averagingAt_of_inputs hp0 hp hε0 hε (by norm_num) hR hRDat hACat hRef

/-! ## Theorem 4.2 for `δ < 1` from the three statements -/

/-- **Theorem 4.2 for `δ ∈ (0, 1)`** from Lemma 4.4, Proposition 4.5 and
Proposition 4.10 as stated (`Statements.auxSimpleAC`, `Statements.roughDecay`,
`Statements.refinement`): the restriction of `Statements.averaging` to `δ < 1`.
The two cited statements require `δ < 1` (register item G14). -/
theorem averaging_of_parts_of_lt_one (hAC : Statements.auxSimpleAC)
    (hRD : Statements.roughDecay) (hRef : Statements.refinement) :
    ∀ δ p ε K : ℝ, 0 < δ → δ < 1 → 0 < p → p ≤ 1 / 2 → 0 < ε → ε < p → 1 ≤ K →
      AveragingAt δ p ε K := by
  intro δ p ε K hδ0 hδ1 hp0 hp hε0 hε hK
  obtain ⟨C, _, HC⟩ := hAC
  have hδ₀0 : 0 < min δ (1 / 2) := lt_min hδ0 (by norm_num)
  have hδ₀1 : min δ (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  exact averagingAt_of_bodies (C := C) hδ0 hp0 hp hε0 hε (by linarith)
    (fun N n ℓ hℓ hN1 h1 h2 f hf A hA x hx =>
      (HC p (min δ (1 / 2)) δ K N n ℓ hℓ hp0 (by linarith) hδ₀0 hδ₀1 (min_le_left _ _) hδ1 hN1
        hK h1 h2 f hf A hA x hx).1)
    (fun M hM => hRD M p δ (ε / 2) hM hp0 hp hδ0 hδ1 (by linarith) (by linarith)) hRef

end

end Tikhomirov.Theorem42
