module

public import Review.Tikhomirov.Rogozin.Lazy

@[expose] public section

/-!
# Anticoncentration of weighted sums of Bernoulli(`p`) variables

The Lévy–Kolmogorov–Rogozin inequality in the form in which Tikhomirov's
"Singularity of random Bernoulli matrices" uses it: if `b_i` are independent
Bernoulli(`p`) variables, `0 < p < 1`, and `|a i| ≥ r > 0` for the `m ≥ 1`
indices `i` of a set `I` (the other coefficients are arbitrary), then for
`t ≥ r` and every real `λ`

`P(|∑ a_i b_i - λ| ≤ t) ≤ 3 (t / r) / √(m · min(p, 1 - p))`

(`bernoulli_rogozin`). The proof is elementary. A Bernoulli(`p`) variable is
lazy with parameter `q = 2 min(p, 1 - p)`: with probability `q` it is a fair
bit, otherwise it is the constant `0` (if `p ≤ 1/2`) or `1` (if `p ≥ 1/2`).
`lazy_abs_le` then gives the sharper `bernoulli_abs_le_floor`:

`P(|∑ a_i b_i - λ| ≤ t) ≤ (⌊2t/r⌋ + 1) / √(2 (m + 1) min(p, 1 - p))`,

valid for all real `t` and also for `m = 0`.

## The model

An outcome is `v : ι → Bool`; its weight is `wt p v = ∏ i, if v i then p else
1 - p`; the probability of an event `E` is `bprob p E = ∑ v, wt p v * 1_E(v)`;
the sum is `bsum a v = ∑ i, if v i then a i else 0`. No measure theory is used.
-/

namespace Tikhomirov.Rogozin

open Finset

variable {ι : Type*} [Fintype ι]

/-! ## Weights -/

/-- Weight of one Bernoulli(`p`) variable. -/
def bw (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Weight of the outcome `v` of independent Bernoulli(`p`) variables. -/
def wt (p : ℝ) (v : ι → Bool) : ℝ := ∏ i, (if v i then p else 1 - p)

theorem wt_eq_pmass (p : ℝ) (v : ι → Bool) : wt p v = pmass (fun _ => bw p) v := rfl

theorem bw_true (p : ℝ) : bw p true = p := by simp [bw]

theorem bw_false (p : ℝ) : bw p false = 1 - p := by simp [bw]

theorem bw_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : 0 ≤ bw p b := by
  cases b
  · rw [bw_false]; linarith
  · rw [bw_true]; exact hp0

theorem wt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : ι → Bool) : 0 ≤ wt p v :=
  Finset.prod_nonneg fun i _ => bw_nonneg hp0 hp1 (v i)

/-- The weight of the constant `b₀`. -/
def pointMass (b₀ b : Bool) : ℝ := if b = b₀ then 1 else 0

theorem pointMass_self (b : Bool) : pointMass b b = 1 := by simp [pointMass]

theorem pointMass_false_true : pointMass false true = 0 := by simp [pointMass]

theorem pointMass_true_false : pointMass true false = 0 := by simp [pointMass]

theorem pointMass_nonneg (b₀ b : Bool) : 0 ≤ pointMass b₀ b := by
  unfold pointMass
  split_ifs
  · exact zero_le_one
  · exact le_refl _

theorem pointMass_sum (b₀ : Bool) : pointMass b₀ true + pointMass b₀ false = 1 := by
  cases b₀
  · rw [pointMass_false_true, pointMass_self, zero_add]
  · rw [pointMass_true_false, pointMass_self, add_zero]

/-- Bernoulli(`p`) is the fair bit with probability `2p` and `0` otherwise. -/
theorem bw_lazy_left (p : ℝ) (b : Bool) :
    bw p b = 2 * p * (1 / 2) + (1 - 2 * p) * pointMass false b := by
  cases b
  · rw [bw_false, pointMass_self]; ring
  · rw [bw_true, pointMass_false_true]; ring

/-- Bernoulli(`p`) is the fair bit with probability `2(1 - p)` and `1` otherwise. -/
theorem bw_lazy_right (p : ℝ) (b : Bool) :
    bw p b = 2 * (1 - p) * (1 / 2) + (1 - 2 * (1 - p)) * pointMass true b := by
  cases b
  · rw [bw_false, pointMass_true_false]; ring
  · rw [bw_true, pointMass_self]; ring

/-! ## The inequality for explicit sums -/

/-- The lazy decomposition of the Bernoulli(`p`) weights on `I`, with idle
value `b₀`. -/
private theorem bernoulli_lazy_aux [DecidableEq ι] {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (b₀ : Bool)
    (hmix : ∀ b, bw p b = q * (1 / 2) + (1 - q) * pointMass b₀ b)
    (a : ι → ℝ) {r : ℝ} (hr : 0 < r) (I : Finset ι) (ha : ∀ i ∈ I, r ≤ |a i|) (t lam : ℝ) :
    ∑ v, wt p v * (if |bsum a v - lam| ≤ t then 1 else 0)
      ≤ ((⌊2 * t / r⌋₊ + 1 : ℕ) : ℝ) / Real.sqrt (((#I : ℝ) + 1) * q) := by
  have hν0 : ∀ (i : ι) (b : Bool), 0 ≤ (if i ∈ I then pointMass b₀ else bw p) b := by
    intro i b
    split_ifs
    · exact pointMass_nonneg b₀ b
    · exact bw_nonneg hp0.le hp1.le b
  have hν1 : ∀ i : ι, (if i ∈ I then pointMass b₀ else bw p) true
      + (if i ∈ I then pointMass b₀ else bw p) false = 1 := by
    intro i
    split_ifs
    · exact pointMass_sum b₀
    · rw [bw_true, bw_false]; ring
  have hI : ∀ i ∈ I, ∀ b, bw p b
      = q * (1 / 2) + (1 - q) * (if i ∈ I then pointMass b₀ else bw p) b := by
    intro i hi b
    rw [ite_eq_left hi]
    exact hmix b
  have hIc : ∀ i, i ∉ I → ∀ b, bw p b = (if i ∈ I then pointMass b₀ else bw p) b := by
    intro i hi b
    rw [ite_eq_right hi]
  exact lazy_abs_le (μ := fun _ => bw p) (ν := fun i => if i ∈ I then pointMass b₀ else bw p)
    hq0 hq1 I hν0 hν1 hI hIc hr ha t lam

/-- **Anticoncentration of Bernoulli sums, floor form.** For `0 < p < 1`,
`|a i| ≥ r > 0` on `I`, and all real `t`, `λ`:
`P(|∑ a_i b_i - λ| ≤ t) ≤ (⌊2t/r⌋ + 1) / √(2 (#I + 1) min(p, 1 - p))`. -/
theorem bernoulli_abs_le_floor [DecidableEq ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (a : ι → ℝ) {r : ℝ} (hr : 0 < r) (I : Finset ι) (ha : ∀ i ∈ I, r ≤ |a i|) (t lam : ℝ) :
    ∑ v, wt p v * (if |bsum a v - lam| ≤ t then 1 else 0)
      ≤ ((⌊2 * t / r⌋₊ + 1 : ℕ) : ℝ)
        / Real.sqrt (((#I : ℝ) + 1) * (2 * min p (1 - p))) := by
  rcases le_total p (1 / 2) with hp | hp
  · rw [min_eq_left (by linarith : p ≤ 1 - p)]
    exact bernoulli_lazy_aux hp0 hp1 (by linarith) (by linarith) false (bw_lazy_left p)
      a hr I ha t lam
  · rw [min_eq_right (by linarith : 1 - p ≤ p)]
    exact bernoulli_lazy_aux hp0 hp1 (by linarith) (by linarith) true (bw_lazy_right p)
      a hr I ha t lam

/-- Passing from `√(2 (m + 1) μ)` to `√(m μ)` in the denominator. -/
theorem div_sqrt_le {x c μ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hμ : 0 < μ) (hc : 0 ≤ c) (hx : x ≤ c) :
    x / Real.sqrt (((m : ℝ) + 1) * (2 * μ)) ≤ c / Real.sqrt ((m : ℝ) * μ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : 0 < Real.sqrt ((m : ℝ) * μ) := Real.sqrt_pos.mpr (mul_pos hm' hμ)
  have h2 : Real.sqrt ((m : ℝ) * μ) ≤ Real.sqrt (((m : ℝ) + 1) * (2 * μ)) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_pos hm' hμ])
  calc x / Real.sqrt (((m : ℝ) + 1) * (2 * μ))
      ≤ c / Real.sqrt (((m : ℝ) + 1) * (2 * μ)) :=
        div_le_div_of_nonneg_right hx (Real.sqrt_nonneg _)
    _ ≤ c / Real.sqrt ((m : ℝ) * μ) := div_le_div_of_nonneg_left hc h1 h2

/-- **Anticoncentration of Bernoulli sums, explicit sum.** The statement of
`bernoulli_rogozin` with the probability written as a sum. -/
theorem bernoulli_abs_le [DecidableEq ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (a : ι → ℝ) {r : ℝ} (hr : 0 < r) (I : Finset ι) (hI : I.Nonempty)
    (ha : ∀ i ∈ I, r ≤ |a i|) {t : ℝ} (ht : r ≤ t) (lam : ℝ) :
    ∑ v, wt p v * (if |bsum a v - lam| ≤ t then 1 else 0)
      ≤ 3 * (t / r) / Real.sqrt ((#I : ℝ) * min p (1 - p)) := by
  have ht0 : 0 < t := lt_of_lt_of_le hr ht
  have h1 : 1 ≤ t / r := (one_le_div hr).mpr ht
  have h2 : ((⌊2 * t / r⌋₊ : ℕ) : ℝ) ≤ 2 * t / r :=
    Nat.floor_le (div_nonneg (by linarith) hr.le)
  have h3 : 2 * t / r = 2 * (t / r) := by ring
  have h4 : ((⌊2 * t / r⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * (t / r) := by
    push_cast
    linarith
  exact (bernoulli_abs_le_floor hp0 hp1 a hr I ha t lam).trans
    (div_sqrt_le (Finset.card_pos.mpr hI) (lt_min hp0 (by linarith))
      (mul_nonneg (by norm_num) (div_nonneg ht0.le hr.le)) h4)

/-! ## Probabilities of events -/

open Classical in
/-- Probability of the event `E` for a vector of independent Bernoulli(`p`)
variables indexed by `ι`: `∑ v, wt p v * 1_E(v)`. -/
noncomputable def bprob [DecidableEq ι] (p : ℝ) (E : (ι → Bool) → Prop) : ℝ :=
  ∑ v, wt p v * (if E v then 1 else 0)

/-- `bprob` with any decidability instance for the event. -/
theorem bprob_eq [DecidableEq ι] (p : ℝ) (E : (ι → Bool) → Prop) [DecidablePred E] :
    bprob p E = ∑ v, wt p v * (if E v then 1 else 0) := by
  unfold bprob
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : E v
  · exact congrArg _ ((ite_eq_left h).trans (ite_eq_left h).symm)
  · exact congrArg _ ((ite_eq_right h).trans (ite_eq_right h).symm)

theorem bprob_eq_zero [DecidableEq ι] (p : ℝ) {E : (ι → Bool) → Prop} (h : ∀ v, ¬ E v) :
    bprob p E = 0 := by
  unfold bprob
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [ite_eq_right (h v), mul_zero]

/-- Monotonicity of `bprob` in the event. -/
theorem bprob_le_sum_of_imp [DecidableEq ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E F : (ι → Bool) → Prop} [DecidablePred F] (h : ∀ v, E v → F v) :
    bprob p E ≤ ∑ v, wt p v * (if F v then 1 else 0) := by
  unfold bprob
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg hp0 hp1 v)
  by_cases hE : E v
  · exact le_of_eq ((ite_eq_left hE).trans (ite_eq_left (h v hE)).symm)
  · rw [ite_eq_right hE]
    split_ifs
    · exact zero_le_one
    · exact le_refl _

/-! ## The three statements used in the paper -/

/-- **Lévy–Kolmogorov–Rogozin for Bernoulli sums** (constant `3`). Independent
Bernoulli(`p`) variables `b_i`, `0 < p < 1`; real coefficients `a i` with
`|a i| ≥ r > 0` for `i` in a nonempty set `I` (the others arbitrary); `t ≥ r`;
`λ` real. Then

`P(|∑ a_i b_i - λ| ≤ t) ≤ 3 (t / r) / √(#I · min(p, 1 - p))`. -/
theorem bernoulli_rogozin [DecidableEq ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (a : ι → ℝ) {r : ℝ} (hr : 0 < r) (I : Finset ι) (hI : I.Nonempty)
    (ha : ∀ i ∈ I, r ≤ |a i|) {t : ℝ} (ht : r ≤ t) (lam : ℝ) :
    bprob p (fun v => |bsum a v - lam| ≤ t)
      ≤ 3 * (t / r) / Real.sqrt ((#I : ℝ) * min p (1 - p)) := by
  rw [bprob_eq]
  exact bernoulli_abs_le hp0 hp1 a hr I hI ha ht lam

/-- `bernoulli_rogozin` for the Lévy concentration function
`sup_λ P(|∑ a_i b_i - λ| ≤ t)`. -/
theorem bernoulli_rogozin_iSup [DecidableEq ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (a : ι → ℝ) {r : ℝ} (hr : 0 < r) (I : Finset ι) (hI : I.Nonempty)
    (ha : ∀ i ∈ I, r ≤ |a i|) {t : ℝ} (ht : r ≤ t) :
    ⨆ lam : ℝ, bprob p (fun v => |bsum a v - lam| ≤ t)
      ≤ 3 * (t / r) / Real.sqrt ((#I : ℝ) * min p (1 - p)) :=
  ciSup_le fun lam => bernoulli_rogozin hp0 hp1 a hr I hI ha ht lam

/-- **(U2), scaled version.** If `|x i| ≥ ρ > 0` for `i` in a nonempty set `I`
and `τ ≥ 1`, then for every real `λ`

`P(|∑ b_i x_i - λ| ≤ ρ τ) ≤ 3 τ / √(#I · min(p, 1 - p))`. -/
theorem bernoulli_rogozin_scaled [DecidableEq ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (I : Finset ι) (hI : I.Nonempty)
    (hx : ∀ i ∈ I, ρ ≤ |x i|) {τ : ℝ} (hτ : 1 ≤ τ) (lam : ℝ) :
    bprob p (fun v => |bsum x v - lam| ≤ ρ * τ)
      ≤ 3 * τ / Real.sqrt ((#I : ℝ) * min p (1 - p)) := by
  have h := bernoulli_rogozin hp0 hp1 x hρ I hI hx (t := ρ * τ)
    (le_mul_of_one_le_right hρ.le hτ) lam
  rwa [mul_div_cancel_left₀ τ hρ.ne'] at h

/-- **(U2)** with the supremum over `λ`. -/
theorem bernoulli_rogozin_scaled_iSup [DecidableEq ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (I : Finset ι) (hI : I.Nonempty)
    (hx : ∀ i ∈ I, ρ ≤ |x i|) {τ : ℝ} (hτ : 1 ≤ τ) :
    ⨆ lam : ℝ, bprob p (fun v => |bsum x v - lam| ≤ ρ * τ)
      ≤ 3 * τ / Real.sqrt ((#I : ℝ) * min p (1 - p)) :=
  ciSup_le fun lam => bernoulli_rogozin_scaled hp0 hp1 x hρ I hI hx hτ lam

/-- `bsum` with the 0/1 value of the bit written as a factor. -/
theorem bsum_eq_sum_mul (a : ι → ℝ) (v : ι → Bool) :
    bsum a v = ∑ i, (if v i then (1 : ℝ) else 0) * a i := by
  unfold bsum
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [one_mul]
  · rw [zero_mul]

/-- The integer sum, cast to the reals, is `bsum` of the cast coefficients. -/
theorem cast_int_sum_eq_bsum (X : ι → ℤ) (v : ι → Bool) :
    (((∑ i, if v i then X i else 0 : ℤ)) : ℝ) = bsum (fun i => (X i : ℝ)) v := by
  unfold bsum
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · exact Int.cast_zero

/-- **(U1), integer version** (constant `2`). Integers `X i` with `|X i| > N`
for `i` in a nonempty set `I`; a set `J` of integers any two of which differ by
less than `N` (for instance at most `N` consecutive integers); an integer `t₀`.
Then

`P(∑ b_i X_i ∈ t₀ - J) ≤ 2 / √(#I · min(p, 1 - p))`. -/
theorem bernoulli_integer_window [DecidableEq ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (X : ι → ℤ) {N : ℕ} (I : Finset ι) (hI : I.Nonempty) (hX : ∀ i ∈ I, (N : ℤ) < |X i|)
    (J : Set ℤ) (hJ : ∀ y ∈ J, ∀ z ∈ J, |y - z| < (N : ℤ)) (t0 : ℤ) :
    bprob p (fun v => t0 - (∑ i, if v i then X i else 0) ∈ J)
      ≤ 2 / Real.sqrt ((#I : ℝ) * min p (1 - p)) := by
  by_cases hex : ∃ v₀ : ι → Bool, t0 - (∑ i, if v₀ i then X i else 0) ∈ J
  · obtain ⟨v₀, hv₀⟩ := hex
    have himp : ∀ v : ι → Bool, t0 - (∑ i, if v i then X i else 0) ∈ J →
        |bsum (fun i => (X i : ℝ)) v - bsum (fun i => (X i : ℝ)) v₀| ≤ (N : ℝ) := by
      intro v hv
      have h := hJ _ hv₀ _ hv
      have e : (t0 - ∑ i, if v₀ i then X i else 0) - (t0 - ∑ i, if v i then X i else 0)
          = (∑ i, if v i then X i else 0) - (∑ i, if v₀ i then X i else 0) := by ring
      rw [e] at h
      have h'' : ((|(∑ i, if v i then X i else 0) - (∑ i, if v₀ i then X i else 0)| : ℤ) : ℝ)
          ≤ (N : ℝ) := by exact_mod_cast h.le
      rw [Int.cast_abs, Int.cast_sub, cast_int_sum_eq_bsum, cast_int_sum_eq_bsum] at h''
      exact h''
    have hXr : ∀ i ∈ I, (N : ℝ) + 1 ≤ |((X i : ℤ) : ℝ)| := by
      intro i hi
      have h' : (N : ℤ) + 1 ≤ |X i| := Int.add_one_le_of_lt (hX i hi)
      rw [← Int.cast_abs]
      exact_mod_cast h'
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hfl := bernoulli_abs_le_floor hp0 hp1 (fun i => (X i : ℝ)) hN1 I hXr (N : ℝ)
      (bsum (fun i => (X i : ℝ)) v₀)
    have hfloor : ((⌊2 * (N : ℝ) / ((N : ℝ) + 1)⌋₊ + 1 : ℕ) : ℝ) ≤ 2 := by
      have hlt : ⌊2 * (N : ℝ) / ((N : ℝ) + 1)⌋₊ < 2 := by
        rw [Nat.floor_lt (by positivity), div_lt_iff₀ hN1]
        push_cast
        linarith
      have hle : ⌊2 * (N : ℝ) / ((N : ℝ) + 1)⌋₊ + 1 ≤ 2 := by omega
      exact_mod_cast hle
    exact ((bprob_le_sum_of_imp hp0.le hp1.le himp).trans hfl).trans
      (div_sqrt_le (Finset.card_pos.mpr hI) (lt_min hp0 (by linarith)) (by norm_num) hfloor)
  · rw [bprob_eq_zero p (fun v hv => hex ⟨v, hv⟩)]
    positivity

/-- **(U1)** for a window of `N` consecutive integers `c, …, c + N - 1`. -/
theorem bernoulli_integer_Ico [DecidableEq ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (X : ι → ℤ) {N : ℕ} (I : Finset ι) (hI : I.Nonempty) (hX : ∀ i ∈ I, (N : ℤ) < |X i|)
    (c t0 : ℤ) :
    bprob p (fun v => t0 - (∑ i, if v i then X i else 0) ∈ Set.Ico c (c + N))
      ≤ 2 / Real.sqrt ((#I : ℝ) * min p (1 - p)) := by
  refine bernoulli_integer_window hp0 hp1 X I hI hX (Set.Ico c (c + N)) ?_ t0
  intro y hy z hz
  rw [Set.mem_Ico] at hy hz
  rw [abs_lt]
  constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]

end Tikhomirov.Rogozin
