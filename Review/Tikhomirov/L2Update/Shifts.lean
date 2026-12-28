module

public import Review.Tikhomirov.L2Update.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Spikes of an average of shifts (TeX 1257)

Lemma `l: aux 07395875092835` of Tikhomirov, "Singularity of random Bernoulli
matrices", for arbitrary convex combinations of integer shifts.

Let `f : ℤ → ℝ` be bounded by `2 H`, and assume that every integer interval of
cardinality `N` contains at most `μ N` points `t` with `f t ≥ H`. Let
`f̃ t = ∑ v ∈ W, w v * f (t + s v)` with weights `w ≥ 0` summing to one. Then every
interval of cardinality `N` contains at most `μ N / (√2 - 1)` points with
`f̃ t ≥ √2 H`.

* `Tikhomirov.L2Update.card_avg_shift_ge_le`: the general statement.
* `Tikhomirov.L2Update.card_bernoulli_avg_ge_le`: the paper's special case, the
  index set `Fin m → Bool`, product Bernoulli(`p`) weights, and the shifts
  `∑ i, if v i then x i else 0`.

The paper also assumes `f ≥ 0`, `f ∈ ℓ₁(ℤ)`, `μ > 0` and `p ∈ (0, 1)`; none of this
is needed (`p ∈ [0, 1]` suffices in the special case).
-/

namespace Tikhomirov.L2Update

/-- **TeX 1257, for convex combinations of shifts.** -/
theorem card_avg_shift_ge_le {f : ℤ → ℝ} {N : ℕ} {H μ : ℝ} (hH : 0 < H)
    (hf : ∀ t, f t ≤ 2 * H)
    (hsp : ∀ a : ℤ,
      ((Finset.filter (fun t => H ≤ f t) (Finset.Ico a (a + N))).card : ℝ) ≤ μ * N)
    {V : Type*} (W : Finset V) (w : V → ℝ) (hw : ∀ v ∈ W, 0 ≤ w v)
    (hw1 : ∑ v ∈ W, w v = 1) (s : V → ℤ) (b : ℤ) :
    (Real.sqrt 2 - 1) *
      ((Finset.filter (fun t => Real.sqrt 2 * H ≤ ∑ v ∈ W, w v * f (t + s v))
        (Finset.Ico b (b + N))).card : ℝ) ≤ μ * N := by
  have hind0 : ∀ (v : V) (t : ℤ), (0 : ℝ) ≤ if H ≤ f (t + s v) then 1 else 0 := by
    intro v t
    split_ifs <;> norm_num
  have hpt : ∀ (v : V) (t : ℤ),
      f (t + s v) ≤ H + H * (if H ≤ f (t + s v) then 1 else 0) := by
    intro v t
    split_ifs with h
    · linarith [hf (t + s v)]
    · linarith [not_le.mp h]
  have h1 : ∀ t ∈ Finset.filter (fun t => Real.sqrt 2 * H ≤ ∑ v ∈ W, w v * f (t + s v))
      (Finset.Ico b (b + N)),
      Real.sqrt 2 - 1 ≤ ∑ v ∈ W, w v * (if H ≤ f (t + s v) then 1 else 0) := by
    intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    have hle : ∑ v ∈ W, w v * f (t + s v) ≤
        ∑ v ∈ W, (H * w v + H * (w v * (if H ≤ f (t + s v) then 1 else 0))) := by
      refine Finset.sum_le_sum (fun v hv => ?_)
      have := mul_le_mul_of_nonneg_left (hpt v t) (hw v hv)
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1] at hle
    have h2 : H * (Real.sqrt 2 - 1) ≤
        H * ∑ v ∈ W, w v * (if H ≤ f (t + s v) then 1 else 0) := by linarith
    exact le_of_mul_le_mul_left h2 hH
  have hcount : ∀ v : V,
      ∑ t ∈ Finset.Ico b (b + N), (if H ≤ f (t + s v) then (1 : ℝ) else 0) ≤ μ * N := by
    intro v
    have h := hsp (b + s v)
    have e := card_filter_shift (fun u => H ≤ f u) b (b + N) (s v)
    have e2 : b + (N : ℤ) + s v = b + s v + (N : ℤ) := by ring
    rw [e2] at e
    rw [Finset.sum_boole, e]
    exact h
  calc (Real.sqrt 2 - 1) *
        ((Finset.filter (fun t => Real.sqrt 2 * H ≤ ∑ v ∈ W, w v * f (t + s v))
          (Finset.Ico b (b + N))).card : ℝ)
      = ∑ _t ∈ Finset.filter (fun t => Real.sqrt 2 * H ≤ ∑ v ∈ W, w v * f (t + s v))
          (Finset.Ico b (b + N)), (Real.sqrt 2 - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ t ∈ Finset.filter (fun t => Real.sqrt 2 * H ≤ ∑ v ∈ W, w v * f (t + s v))
          (Finset.Ico b (b + N)),
          ∑ v ∈ W, w v * (if H ≤ f (t + s v) then 1 else 0) := Finset.sum_le_sum h1
    _ ≤ ∑ t ∈ Finset.Ico b (b + N),
          ∑ v ∈ W, w v * (if H ≤ f (t + s v) then 1 else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun t _ _ => Finset.sum_nonneg (fun v hv => mul_nonneg (hw v hv) (hind0 v t)))
    _ = ∑ v ∈ W, w v * ∑ t ∈ Finset.Ico b (b + N),
          (if H ≤ f (t + s v) then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun v _ => (Finset.mul_sum _ _ _).symm)
    _ ≤ ∑ v ∈ W, w v * (μ * N) :=
        Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (hcount v) (hw v hv))
    _ = μ * N := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Product Bernoulli(`p`) weights on `Fin m → Bool` sum to one. -/
theorem sum_bernoulli_weights (m : ℕ) (p : ℝ) :
    ∑ v : Fin m → Bool, ∏ i, (if v i then p else 1 - p) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1 - p)]
  simp

/-- **TeX 1257**, as printed: `f̃ t` is the expectation of
`f (t + b₁ x₁ + ⋯ + b_m x_m)` over independent Bernoulli(`p`) variables `b_i`. -/
theorem card_bernoulli_avg_ge_le {f : ℤ → ℝ} {N : ℕ} {H μ p : ℝ} (hH : 0 < H)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hf : ∀ t, f t ≤ 2 * H)
    (hsp : ∀ a : ℤ,
      ((Finset.filter (fun t => H ≤ f t) (Finset.Ico a (a + N))).card : ℝ) ≤ μ * N)
    {m : ℕ} (x : Fin m → ℤ) (b : ℤ) :
    (Real.sqrt 2 - 1) *
      ((Finset.filter (fun t => Real.sqrt 2 * H ≤
          ∑ v : Fin m → Bool, (∏ i, (if v i then p else 1 - p)) *
            f (t + ∑ i, (if v i then x i else 0)))
        (Finset.Ico b (b + N))).card : ℝ) ≤ μ * N :=
  card_avg_shift_ge_le hH hf hsp Finset.univ
    (fun v : Fin m → Bool => ∏ i, (if v i then p else 1 - p))
    (fun v _ => Finset.prod_nonneg (fun i _ => by split_ifs <;> linarith))
    (sum_bernoulli_weights m p) (fun v => ∑ i, (if v i then x i else 0)) b

end Tikhomirov.L2Update
