module

public import Review.Tikhomirov.Rogozin.Product
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Lazy coordinates

A coordinate is *lazy with parameter `q`* if its weight is the mixture
`q · (fair) + (1 - q) · ν`. A product of such weights over a set `I` of
coordinates is the mixture, over the random set `A ⊆ I` of coordinates that
take the fair branch (each one independently with probability `q`), of the
product weights in which the coordinates of `A` are fair (`pmass_lazy_decomp`).
Averaging the bound of `pmass_abs_le` over `A`, with
`E[1 / (#A + 1)] ≤ 1 / ((#I + 1) q)` (`sum_lazyW_inv_succ_le`), gives
`lazy_abs_le`:

`P(|∑ a_i b_i - λ| ≤ t) ≤ (⌊2t/r⌋ + 1) / √((#I + 1) q)`

whenever `|a i| ≥ r > 0` on `I`.
-/

namespace Tikhomirov.Rogozin

open Finset

variable {ι : Type*}

/-! ## The binomial average of `1 / (j + 1)` -/

/-- `∑_j C(m, j) q^j (1 - q)^(m - j) / (j + 1) ≤ 1 / ((m + 1) q)`. The left side
equals `(1 - (1 - q)^(m + 1)) / ((m + 1) q)`. -/
theorem sum_choose_mul_inv_succ_le (m : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (q ^ j * (1 - q) ^ (m - j) * (1 / ((j : ℝ) + 1)))
      ≤ 1 / (((m : ℝ) + 1) * q) := by
  have hpos : (0 : ℝ) < ((m : ℝ) + 1) * q := by positivity
  rw [le_div_iff₀ hpos]
  have hbin : ∑ i ∈ range (m + 1 + 1),
      q ^ i * (1 - q) ^ (m + 1 - i) * ((m + 1).choose i : ℝ) = 1 := by
    rw [← add_pow, add_sub_cancel, one_pow]
  rw [Finset.sum_range_succ'] at hbin
  have h1q : 0 ≤ 1 - q := by linarith
  have h0 : 0 ≤ q ^ 0 * (1 - q) ^ (m + 1 - 0) * ((m + 1).choose 0 : ℝ) := by positivity
  have hterm : ∀ j ∈ range (m + 1),
      (m.choose j : ℝ) * (q ^ j * (1 - q) ^ (m - j) * (1 / ((j : ℝ) + 1))) * (((m : ℝ) + 1) * q)
        = q ^ (j + 1) * (1 - q) ^ (m + 1 - (j + 1)) * ((m + 1).choose (j + 1) : ℝ) := by
    intro j _
    have hc : ((m : ℝ) + 1) * (m.choose j : ℝ)
        = ((m + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m j
    have hsub : m + 1 - (j + 1) = m - j := by omega
    have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
    rw [hsub]
    have hinv : (1 / ((j : ℝ) + 1)) * ((j : ℝ) + 1) = 1 := by
      rw [one_div, inv_mul_cancel₀ hj]
    calc (m.choose j : ℝ) * (q ^ j * (1 - q) ^ (m - j) * (1 / ((j : ℝ) + 1))) * (((m : ℝ) + 1) * q)
        = q ^ (j + 1) * (1 - q) ^ (m - j) * (1 / ((j : ℝ) + 1))
            * (((m : ℝ) + 1) * (m.choose j : ℝ)) := by ring
      _ = q ^ (j + 1) * (1 - q) ^ (m - j) * (1 / ((j : ℝ) + 1))
            * (((m + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1)) := by rw [hc]
      _ = q ^ (j + 1) * (1 - q) ^ (m - j) * ((m + 1).choose (j + 1) : ℝ)
            * ((1 / ((j : ℝ) + 1)) * ((j : ℝ) + 1)) := by ring
      _ = q ^ (j + 1) * (1 - q) ^ (m - j) * ((m + 1).choose (j + 1) : ℝ) := by
          rw [hinv, mul_one]
  rw [Finset.sum_mul, Finset.sum_congr rfl hterm]
  linarith

/-! ## The weights of the active set -/

/-- Probability that exactly the coordinates in `A ⊆ I` are active, when each
coordinate of `I` is active independently with probability `q`. -/
def lazyW (q : ℝ) (I A : Finset ι) : ℝ := q ^ #A * (1 - q) ^ (#I - #A)

theorem lazyW_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (I A : Finset ι) :
    0 ≤ lazyW q I A := by
  have h1q : 0 ≤ 1 - q := by linarith
  unfold lazyW
  positivity

theorem sum_lazyW (q : ℝ) (I : Finset ι) : ∑ A ∈ I.powerset, lazyW q I A = 1 := by
  unfold lazyW
  rw [Finset.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

/-- `E[1 / (#A + 1)] ≤ 1 / ((#I + 1) q)` for the random active set `A`. -/
theorem sum_lazyW_inv_succ_le (I : Finset ι) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑ A ∈ I.powerset, lazyW q I A * (1 / ((#A : ℝ) + 1)) ≤ 1 / (((#I : ℝ) + 1) * q) := by
  have h := Finset.sum_powerset_apply_card (α := ℝ)
    (fun j => q ^ j * (1 - q) ^ (#I - j) * (1 / ((j : ℝ) + 1))) (x := I)
  have h' : ∑ A ∈ I.powerset, lazyW q I A * (1 / ((#A : ℝ) + 1))
      = ∑ j ∈ range (#I + 1),
          ((#I).choose j : ℝ) * (q ^ j * (1 - q) ^ (#I - j) * (1 / ((j : ℝ) + 1))) := by
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    simp only [nsmul_eq_mul]
  rw [h']
  exact sum_choose_mul_inv_succ_le #I hq0 hq1

/-! ## Averaging over the active set -/

/-- Averaging a bound `N · halfChoose #A` over the active set `A`. -/
theorem sum_lazyW_mul_le (I : Finset ι) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {N : ℝ}
    (hN : 0 ≤ N) (F : Finset ι → ℝ) (hF : ∀ A ∈ I.powerset, F A ≤ N * halfChoose #A) :
    ∑ A ∈ I.powerset, lazyW q I A * F A ≤ N / Real.sqrt (((#I : ℝ) + 1) * q) := by
  have hDpos : (0 : ℝ) < ((#I : ℝ) + 1) * q := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (((#I : ℝ) + 1) * q) := ⟨_, rfl⟩
  rw [← hs]
  have hspos : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hDpos
  have hss : s * s = ((#I : ℝ) + 1) * q := by rw [hs]; exact Real.mul_self_sqrt hDpos.le
  have hinv := sum_lazyW_inv_succ_le I hq0 hq1
  rw [← hss] at hinv
  have hN2 : 0 ≤ N / 2 := div_nonneg hN (by norm_num)
  have hlast : s * (1 / (s * s)) = 1 / s := by
    rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul]
  calc ∑ A ∈ I.powerset, lazyW q I A * F A
      ≤ ∑ A ∈ I.powerset, lazyW q I A * (N * ((1 / s + s * (1 / ((#A : ℝ) + 1))) / 2)) :=
        Finset.sum_le_sum fun A hA =>
          mul_le_mul_of_nonneg_left
            ((hF A hA).trans (mul_le_mul_of_nonneg_left (halfChoose_le #A hspos) hN))
            (lazyW_nonneg hq0.le hq1 I A)
    _ = N / 2 * ((1 / s) * ∑ A ∈ I.powerset, lazyW q I A
          + s * ∑ A ∈ I.powerset, lazyW q I A * (1 / ((#A : ℝ) + 1))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        ring
    _ ≤ N / 2 * ((1 / s) * 1 + s * (1 / (s * s))) := by
        rw [sum_lazyW]
        have h5 := mul_le_mul_of_nonneg_left hinv hspos.le
        exact mul_le_mul_of_nonneg_left (by linarith) hN2
    _ = N / s := by
        rw [hlast]
        ring

variable [Fintype ι]

/-! ## The mixture decomposition -/

/-- The coordinate weights when the set of active coordinates is `A`: fair on
`A`, `ν i` elsewhere. -/
noncomputable def lazyK [DecidableEq ι] (ν : ι → Bool → ℝ) (A : Finset ι) (i : ι) (b : Bool) : ℝ :=
  if i ∈ A then 1 / 2 else ν i b

/-- **Lazy decomposition.** If `μ i = q · (fair) + (1 - q) · ν i` for `i ∈ I`
and `μ i = ν i` for `i ∉ I`, then the product weight `pmass μ` is the mixture
over `A ⊆ I` of the product weights `pmass (lazyK ν A)`. -/
theorem pmass_lazy_decomp [DecidableEq ι] {μ ν : ι → Bool → ℝ} {q : ℝ} (I : Finset ι)
    (hI : ∀ i ∈ I, ∀ b, μ i b = q * (1 / 2) + (1 - q) * ν i b)
    (hIc : ∀ i, i ∉ I → ∀ b, μ i b = ν i b) (v : ι → Bool) :
    pmass μ v = ∑ A ∈ I.powerset, lazyW q I A * pmass (lazyK ν A) v := by
  unfold pmass lazyW
  rw [← Finset.prod_mul_prod_compl I (fun i => μ i (v i))]
  have h1 : ∏ i ∈ I, μ i (v i)
      = ∑ A ∈ I.powerset, (∏ _i ∈ A, q * (1 / 2)) * ∏ i ∈ I \ A, (1 - q) * ν i (v i) :=
    (Finset.prod_congr rfl fun i hi => hI i hi (v i)).trans
      (Finset.prod_add (fun _ => q * (1 / 2)) (fun i => (1 - q) * ν i (v i)) I)
  have h2 : ∏ i ∈ Iᶜ, μ i (v i) = ∏ i ∈ Iᶜ, ν i (v i) :=
    Finset.prod_congr rfl fun i hi => hIc i (Finset.mem_compl.mp hi) (v i)
  rw [h1, h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAI : A ⊆ I := Finset.mem_powerset.mp hA
  have e1 : ∏ i ∈ I \ A, lazyK ν A i (v i) = ∏ i ∈ I \ A, ν i (v i) :=
    Finset.prod_congr rfl fun i hi => by
      rw [lazyK, ite_eq_right (Finset.mem_sdiff.mp hi).2]
  have e2 : ∏ i ∈ A, lazyK ν A i (v i) = ∏ _i ∈ A, (1 / 2 : ℝ) :=
    Finset.prod_congr rfl fun i hi => by rw [lazyK, ite_eq_left hi]
  have e3 : ∏ i ∈ Iᶜ, lazyK ν A i (v i) = ∏ i ∈ Iᶜ, ν i (v i) :=
    Finset.prod_congr rfl fun i hi => by
      have hiA : i ∉ A := fun h => (Finset.mem_compl.mp hi) (hAI h)
      rw [lazyK, ite_eq_right hiA]
  have h3 : ∏ i, lazyK ν A i (v i)
      = ((∏ i ∈ I \ A, ν i (v i)) * ∏ _i ∈ A, (1 / 2 : ℝ)) * ∏ i ∈ Iᶜ, ν i (v i) := by
    rw [← Finset.prod_mul_prod_compl I (fun i => lazyK ν A i (v i)),
      ← Finset.prod_sdiff hAI, e1, e2, e3]
  have e4 : ∏ _i ∈ A, q * (1 / 2 : ℝ) = q ^ #A * (1 / 2) ^ #A := by
    rw [Finset.prod_const, mul_pow]
  have e5 : ∏ i ∈ I \ A, (1 - q) * ν i (v i)
      = (1 - q) ^ (#I - #A) * ∏ i ∈ I \ A, ν i (v i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_sdiff_of_subset hAI]
  rw [h3, e4, e5, Finset.prod_const]
  ring

/-! ## The bound -/

/-- **Anticoncentration for lazy coordinates.** Independent 0/1 coordinates
with weights `μ i`; for `i ∈ I` the weight is `q · (fair) + (1 - q) · ν i` with
`ν i` a probability weight and `0 < q ≤ 1`, for `i ∉ I` it is the probability
weight `ν i`. If `|a i| ≥ r > 0` for `i ∈ I`, then for all real `t`, `λ`

`P(|∑ a_i b_i - λ| ≤ t) ≤ (⌊2t/r⌋ + 1) / √((#I + 1) q)`. -/
theorem lazy_abs_le [DecidableEq ι] {μ ν : ι → Bool → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (I : Finset ι) (hν0 : ∀ i b, 0 ≤ ν i b) (hν1 : ∀ i, ν i true + ν i false = 1)
    (hI : ∀ i ∈ I, ∀ b, μ i b = q * (1 / 2) + (1 - q) * ν i b)
    (hIc : ∀ i, i ∉ I → ∀ b, μ i b = ν i b)
    {a : ι → ℝ} {r : ℝ} (hr : 0 < r) (ha : ∀ i ∈ I, r ≤ |a i|) (t lam : ℝ) :
    ∑ v, pmass μ v * (if |bsum a v - lam| ≤ t then 1 else 0)
      ≤ ((⌊2 * t / r⌋₊ + 1 : ℕ) : ℝ) / Real.sqrt (((#I : ℝ) + 1) * q) := by
  have hA : ∀ A ∈ I.powerset,
      ∑ v, pmass (lazyK ν A) v * (if |bsum a v - lam| ≤ t then 1 else 0)
        ≤ ((⌊2 * t / r⌋₊ + 1 : ℕ) : ℝ) * halfChoose #A := by
    intro A hA
    have hAI : A ⊆ I := Finset.mem_powerset.mp hA
    have hK0 : ∀ i b, 0 ≤ lazyK ν A i b := by
      intro i b
      unfold lazyK
      split_ifs
      · norm_num
      · exact hν0 i b
    have hK1 : ∀ i, lazyK ν A i true + lazyK ν A i false = 1 := by
      intro i
      unfold lazyK
      split_ifs
      · norm_num
      · exact hν1 i
    have hKA : ∀ i ∈ A, ∀ b, lazyK ν A i b = 1 / 2 := fun i hi b => by
      rw [lazyK, ite_eq_left hi]
    exact pmass_abs_le hK0 hK1 A hKA (fun i hi => ha i (hAI hi)) hr t lam
  calc ∑ v, pmass μ v * (if |bsum a v - lam| ≤ t then 1 else 0)
      = ∑ v, ∑ A ∈ I.powerset, lazyW q I A
          * (pmass (lazyK ν A) v * (if |bsum a v - lam| ≤ t then 1 else 0)) :=
        Finset.sum_congr rfl fun v _ => by
          rw [pmass_lazy_decomp I hI hIc v, Finset.sum_mul]
          exact Finset.sum_congr rfl fun A _ => mul_assoc _ _ _
    _ = ∑ A ∈ I.powerset, ∑ v, lazyW q I A
          * (pmass (lazyK ν A) v * (if |bsum a v - lam| ≤ t then 1 else 0)) :=
        Finset.sum_comm
    _ = ∑ A ∈ I.powerset, lazyW q I A
          * ∑ v, pmass (lazyK ν A) v * (if |bsum a v - lam| ≤ t then 1 else 0) :=
        Finset.sum_congr rfl fun A _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ((⌊2 * t / r⌋₊ + 1 : ℕ) : ℝ) / Real.sqrt (((#I : ℝ) + 1) * q) :=
        sum_lazyW_mul_le I hq0 hq1 (Nat.cast_nonneg _) _ hA

end Tikhomirov.Rogozin
