module

public import Review.Tikhomirov.Levy

@[expose] public section

/-!
# Second moments, Markov and Chebyshev for finite laws

Tools for the proof of Lemma 5.3 of the paper (TeX 1632-1781), in the finite
model of `Defs.lean`:

* `sum_piW_coord`, `sum_piW_two`: the expectation of a function of one
  coordinate, and of a product of functions of two distinct coordinates, under
  a product weight;
* `sum_piW_sq_sum`: the second moment of a sum of independent centred
  variables is the sum of the second moments (TeX 1644-1645);
* `prob_ge_le_expect_div` (Markov), `prob_sq_ge_le` (Chebyshev);
* `expect_prob_comm`: exchange of the two integrations (TeX 1654-1661);
* `exists_not_of_prob_lt_one`: an event of probability less than one has a
  point outside it (TeX 1778-1779);
* `sum_range_quarter_pow_le`: `∑_{k<K} 4^{-k} ≤ 4/3`.
-/

namespace Tikhomirov.Rounding

open Finset

noncomputable section

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- The expectation of a function of one coordinate under a product weight
whose factors have total mass one. -/
theorem sum_piW_coord {μ : ∀ i, α i → ℝ} (h : ∀ i, ∑ a, μ i a = 1) (k : ι) (F : α k → ℝ) :
    ∑ ω : ∀ i, α i, piW μ ω * F (ω k) = ∑ a, μ k a * F a :=
  calc ∑ ω : ∀ i, α i, piW μ ω * F (ω k)
      = ∑ ω : ∀ i, α i, piW μ ω * ∑ a, μ k a * F (Function.update ω k a k) :=
        sum_piW_update k (h k) fun ω => F (ω k)
    _ = ∑ ω : ∀ i, α i, piW μ ω * ∑ a, μ k a * F a :=
        sum_congr rfl fun ω _ => by simp only [Function.update_self]
    _ = ∑ a, μ k a * F a := by
        rw [← sum_mul, sum_piW, prod_eq_one fun i _ => h i, one_mul]

/-- Independence of two distinct coordinates: `E f(ω_i) g(ω_j) = E f · E g`. -/
theorem sum_piW_two {μ : ∀ i, α i → ℝ} (h : ∀ i, ∑ a, μ i a = 1) {i j : ι} (hij : i ≠ j)
    (f : α i → ℝ) (g : α j → ℝ) :
    ∑ ω : ∀ i, α i, piW μ ω * (f (ω i) * g (ω j))
      = (∑ a, μ i a * f a) * ∑ a, μ j a * g a :=
  calc ∑ ω : ∀ i, α i, piW μ ω * (f (ω i) * g (ω j))
      = ∑ ω : ∀ i, α i, piW μ ω *
          ∑ a, μ i a * (f (Function.update ω i a i) * g (Function.update ω i a j)) :=
        sum_piW_update i (h i) fun ω => f (ω i) * g (ω j)
    _ = ∑ ω : ∀ i, α i, piW μ ω * ((∑ a, μ i a * f a) * g (ω j)) :=
        sum_congr rfl fun ω _ => by
          have e : ∑ a, μ i a * (f a * g (ω j)) = (∑ a, μ i a * f a) * g (ω j) := by
            rw [sum_mul]
            exact sum_congr rfl fun a _ => by ring
          simp only [Function.update_self, Function.update_of_ne hij.symm, e]
    _ = (∑ a, μ i a * f a) * ∑ a, μ j a * g a := by
        rw [← sum_piW_coord h j g, mul_sum]
        exact sum_congr rfl fun ω _ => by ring

/-- The second moment of a sum of independent centred variables is the sum of
their second moments. -/
theorem sum_piW_sq_sum {μ : ∀ i, α i → ℝ} (h : ∀ i, ∑ a, μ i a = 1) (g : ∀ i, α i → ℝ)
    (h0 : ∀ i, ∑ a, μ i a * g i a = 0) :
    ∑ ω : ∀ i, α i, piW μ ω * (∑ i, g i (ω i)) ^ 2 = ∑ i, ∑ a, μ i a * g i a ^ 2 := by
  have hpt : ∀ ω : ∀ i, α i, piW μ ω * (∑ i, g i (ω i)) ^ 2
      = ∑ i, ∑ j, piW μ ω * (g i (ω i) * g j (ω j)) := by
    intro ω
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => mul_sum _ _ _
  rw [sum_congr rfl fun ω _ => hpt ω, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_eq_single i]
  · rw [← sum_piW_coord h i fun a => g i a ^ 2]
    exact sum_congr rfl fun ω _ => by ring
  · intro j _ hji
    rw [sum_piW_two h (Ne.symm hji) (g i) (g j), h0 i, zero_mul]
  · intro hi
    exact absurd (mem_univ i) hi

end Pi

section Prob

variable {Ω : Type*} [Fintype Ω]

/-- An event that never occurs has probability zero, for any weight. -/
theorem prob_eq_zero (μ : Ω → ℝ) {E : Ω → Prop} (h : ∀ ω, ¬E ω) : prob μ E = 0 :=
  sum_eq_zero fun ω _ => by rw [ind_of_not (h ω), mul_zero]

/-- Markov's inequality: `P{f ≥ a} ≤ E f / a` for `f ≥ 0`, `a > 0`. -/
theorem prob_ge_le_expect_div {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) {a : ℝ} (ha : 0 < a) :
    prob μ (fun ω => a ≤ f ω) ≤ expect μ f / a := by
  have h := prob_le_expect hμ (E := fun ω => a ≤ f ω) (f := fun ω => f ω / a) fun ω =>
    ind_le_of_imp (div_nonneg (hf ω) ha.le) fun hω => (one_le_div ha).mpr hω
  refine h.trans (le_of_eq ?_)
  show ∑ ω, μ ω * (f ω / a) = (∑ ω, μ ω * f ω) / a
  rw [div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun ω _ => by ring

/-- Chebyshev's inequality: `P{Z² ≥ a} ≤ E Z² / a` for `a > 0`. -/
theorem prob_sq_ge_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (Z : Ω → ℝ) {a : ℝ} (ha : 0 < a) :
    prob μ (fun ω => a ≤ Z ω ^ 2) ≤ (∑ ω, μ ω * Z ω ^ 2) / a :=
  prob_ge_le_expect_div hμ (f := fun ω => Z ω ^ 2) (fun ω => sq_nonneg (Z ω)) ha

/-- Chebyshev's inequality for the absolute value: `P{|Z| ≥ w} ≤ E Z² / w²`. -/
theorem prob_abs_ge_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (Z : Ω → ℝ) {w : ℝ} (hw : 0 < w) :
    prob μ (fun ω => w ≤ |Z ω|) ≤ (∑ ω, μ ω * Z ω ^ 2) / w ^ 2 :=
  (prob_mono hμ fun ω hω => by
    have h := pow_le_pow_left₀ hw.le hω 2
    rwa [sq_abs] at h).trans (prob_sq_ge_le hμ Z (pow_pos hw 2))

/-- An event of probability less than one has a point outside it. -/
theorem exists_not_of_prob_lt_one {μ : Ω → ℝ} (hμ : IsLaw μ) {E : Ω → Prop}
    (h : prob μ E < 1) : ∃ ω, ¬E ω := by
  by_contra hc
  have h1 : prob μ (fun _ => True) ≤ prob μ E :=
    prob_mono hμ.nonneg fun ω _ => Classical.byContradiction fun hω => hc ⟨ω, hω⟩
  rw [prob_true, hμ.sum_one] at h1
  linarith

/-- Exchange of two finite integrations: the expectation over `ω` of the
probability over `v` of `E ω v` is the average over `v` of the probability
over `ω`. -/
theorem expect_prob_comm {Ω' : Type*} [Fintype Ω'] (μ : Ω → ℝ) (μ' : Ω' → ℝ)
    (E : Ω → Ω' → Prop) :
    expect μ (fun ω => prob μ' fun v => E ω v) = ∑ v, μ' v * prob μ fun ω => E ω v := by
  unfold expect prob
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun ω _ => by ring

end Prob

/-- `∑_{k<K} 4^{-k} = 4/3 - (4/3) 4^{-K}`. -/
theorem sum_range_quarter_pow (K : ℕ) :
    ∑ k ∈ range K, (1 / 4 : ℝ) ^ k = 4 / 3 - 4 / 3 * (1 / 4 : ℝ) ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

theorem sum_range_quarter_pow_le (K : ℕ) : ∑ k ∈ range K, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
  rw [sum_range_quarter_pow]
  have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ K := pow_nonneg (by norm_num) K
  linarith

end

end Tikhomirov.Rounding
