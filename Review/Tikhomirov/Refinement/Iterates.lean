module

public import Review.Tikhomirov.Averaging.Basic
public import Review.Tikhomirov.L2Update.Basic
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Proposition 4.10: the iterated averages `g_k`

TeX 1332-1336 of Tikhomirov, "Singularity of random Bernoulli matrices":
`g_0 = g`, `g_k(t) = p g_{k-1}(t + X_k) + (1 - p) g_{k-1}(t)`.

Here the realization of `(X_1, X_2, …)` is a sequence `x : ℕ → ℤ` (the paper's
`X_k` is `x (k - 1)`), `step p f y` is one averaging step along the shift `y`
and `iter p g x k` is `g_k`.

* `bernAvg_eq_iter`: `g_k` is the Bernoulli average of `Defs.lean` along the
  first `k` shifts.
* `iter_congr`, `iter_update_of_le`, `iter_update_succ`: `g_k` depends only on
  `x 0, …, x (k - 1)`.
* `iter_add`: `g_{j+k}` is the `k`-th iterate of `g_j` along the shifted
  sequence.
* `Hyp p μ H ρ N f` collects the properties of `g` used in the proof
  (`‖f‖₁ = 1`, `f ≥ 0`, `log₂ f` is `μ⁴`-Lipschitz, `∑_{t ∈ I} f(t) ≤ ρ N` on
  intervals of cardinality `N`, `f ≤ 2H`) with the standing assumptions on the
  parameters; `Hyp.iter` says that every `g_k` has them (TeX 1335-1336; the
  interval-sum bound and the bound `2H` are not mentioned there).
* `tsum_sq_step_le`: `‖g_k‖₂` is non-increasing (TeX 1368-1369).
-/

namespace Tikhomirov.Refinement

open Finset

noncomputable section

/-- One averaging step: `t ↦ (1 - p) f(t) + p f(t + y)`. -/
def step (p : ℝ) (f : ℤ → ℝ) (y : ℤ) (t : ℤ) : ℝ := (1 - p) * f t + p * f (t + y)

/-- The iterated averages `g_k` of TeX 1332-1333 along the sequence of shifts
`x`: `g_0 = g`, `g_{k+1} = step p g_k (x k)`. -/
def iter (p : ℝ) (g : ℤ → ℝ) (x : ℕ → ℤ) : ℕ → ℤ → ℝ
  | 0 => g
  | k + 1 => step p (iter p g x k) (x k)

theorem iter_zero (p : ℝ) (g : ℤ → ℝ) (x : ℕ → ℤ) : iter p g x 0 = g := rfl

theorem iter_succ (p : ℝ) (g : ℤ → ℝ) (x : ℕ → ℤ) (k : ℕ) :
    iter p g x (k + 1) = step p (iter p g x k) (x k) := rfl

/-- `g_k` depends only on the first `k` shifts. -/
theorem iter_congr (p : ℝ) (g : ℤ → ℝ) {x x' : ℕ → ℤ} :
    ∀ k : ℕ, (∀ l, l < k → x l = x' l) → iter p g x k = iter p g x' k
  | 0, _ => rfl
  | k + 1, h => by
    rw [iter_succ, iter_succ, iter_congr p g k fun l hl => h l (Nat.lt_succ_of_lt hl),
      h k (Nat.lt_succ_self k)]

theorem iter_update_of_le (p : ℝ) (g : ℤ → ℝ) (x : ℕ → ℤ) {j k : ℕ} (h : k ≤ j) (a : ℤ) :
    iter p g (Function.update x j a) k = iter p g x k :=
  iter_congr p g k fun l hl => Function.update_of_ne (by omega) a x

theorem iter_update_succ (p : ℝ) (g : ℤ → ℝ) (x : ℕ → ℤ) (j : ℕ) (a : ℤ) :
    iter p g (Function.update x j a) (j + 1) = step p (iter p g x j) a := by
  rw [iter_succ, iter_update_of_le p g x le_rfl, Function.update_self]

/-- `g_{j+k}` is the `k`-th iterate of `g_j` along the shifts `x j, x (j+1), …`. -/
theorem iter_add (p : ℝ) (g : ℤ → ℝ) (x : ℕ → ℤ) (j : ℕ) :
    ∀ k : ℕ, iter p g x (j + k) = iter p (iter p g x j) (fun i => x (j + i)) k
  | 0 => rfl
  | k + 1 => by
    have ih := iter_add p g x j k
    calc iter p g x (j + (k + 1)) = step p (iter p g x (j + k)) (x (j + k)) := rfl
      _ = step p (iter p (iter p g x j) (fun i => x (j + i)) k) (x (j + k)) := by rw [ih]
      _ = iter p (iter p g x j) (fun i => x (j + i)) (k + 1) := rfl

/-- `g_k` is the Bernoulli average `bernAvg` of `Defs.lean` along the first `k`
shifts (TeX 1239-1242 and 1332-1334). -/
theorem bernAvg_eq_iter (p : ℝ) (g : ℤ → ℝ) (x : ℕ → ℤ) :
    ∀ k : ℕ, bernAvg p g (fun j : Fin k => x j) = iter p g x k
  | 0 => by
    funext t
    simp [bernAvg, bernVec, piW, iter]
  | k + 1 => by
    funext t
    have ih := bernAvg_eq_iter p g x k
    have h := Averaging.bernAvg_succ p g (fun j : Fin (k + 1) => x j) t
    have h' : bernAvg p g (fun j : Fin (k + 1) => x j) t =
        (1 - p) * bernAvg p g (fun j : Fin k => x j) t +
          p * bernAvg p g (fun j : Fin k => x j) (t + x k) := h
    rw [h', ih]
    rfl

/-! ## One step -/

theorem step_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : ℤ → ℝ} (hf : ∀ t, 0 ≤ f t)
    (y t : ℤ) : 0 ≤ step p f y t :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (hf t)) (mul_nonneg h0 (hf (t + y)))

theorem step_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : ℤ → ℝ} {c : ℝ} (hf : ∀ t, f t ≤ c)
    (y t : ℤ) : step p f y t ≤ c := by
  have ha := mul_le_mul_of_nonneg_left (hf t) (sub_nonneg.mpr h1)
  have hb := mul_le_mul_of_nonneg_left (hf (t + y)) h0
  have e : step p f y t = (1 - p) * f t + p * f (t + y) := rfl
  rw [e]
  linarith

/-- If a step exceeds `c` at `t`, the function exceeds `c` at `t` or at `t + y`. -/
theorem lt_of_lt_step {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : ℤ → ℝ} {c : ℝ} {y t : ℤ}
    (h : c < step p f y t) : c < f t ∨ c < f (t + y) := by
  by_contra hne
  rw [not_or, not_lt, not_lt] at hne
  have ha := mul_le_mul_of_nonneg_left hne.1 (sub_nonneg.mpr h1)
  have hb := mul_le_mul_of_nonneg_left hne.2 h0
  have e : step p f y t = (1 - p) * f t + p * f (t + y) := rfl
  rw [e] at h
  linarith

theorem sum_step (p : ℝ) (f : ℤ → ℝ) (y a b : ℤ) :
    ∑ t ∈ Finset.Ico a b, step p f y t =
      (1 - p) * ∑ t ∈ Finset.Ico a b, f t + p * ∑ t ∈ Finset.Ico (a + y) (b + y), f t := by
  have e : ∑ t ∈ Finset.Ico a b, step p f y t =
      ∑ t ∈ Finset.Ico a b, ((1 - p) * f t + p * f (t + y)) := rfl
  rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_Ico_add' f a b y]

/-- A convex combination of two shifts of a function whose sums over the
intervals of cardinality `N` are at most `c` has the same property. -/
theorem sum_step_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : ℤ → ℝ} {c : ℝ} {N : ℕ}
    (hf : ∀ a : ℤ, ∑ t ∈ Finset.Ico a (a + N), f t ≤ c) (y a : ℤ) :
    ∑ t ∈ Finset.Ico a (a + N), step p f y t ≤ c := by
  rw [sum_step]
  have e : a + (N : ℤ) + y = a + y + N := by ring
  rw [e]
  have ha := mul_le_mul_of_nonneg_left (hf a) (sub_nonneg.mpr h1)
  have hb := mul_le_mul_of_nonneg_left (hf (a + y)) h0
  linarith

/-- One step is the Bernoulli average along one shift. -/
theorem step_eq_bernAvg (p : ℝ) (f : ℤ → ℝ) (y : ℤ) :
    step p f y = bernAvg p f (fun _ : Fin 1 => y) :=
  (bernAvg_eq_iter p f (fun _ => y) 1).symm

/-- `‖·‖₂` does not increase in one step (TeX 1368-1369). -/
theorem tsum_sq_step_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : ℤ → ℝ}
    (hf : Summable fun t => f t ^ 2) (y : ℤ) :
    ∑' t, step p f y t ^ 2 ≤ ∑' t, f t ^ 2 := by
  rw [step_eq_bernAvg]
  exact Averaging.tsum_sq_bernAvg_le h0 h1 hf _

/-! ## Densities -/

theorem sq_summable {f : ℤ → ℝ} (hf : IsL1Density f) : Summable fun t => f t ^ 2 :=
  L2Update.summable_sq_of_nonneg hf.2.1 hf.1

/-- `‖f‖₂² ≤ ‖f‖₁ ‖f‖_∞` for a density (TeX 1382-1386). -/
theorem tsum_sq_le {f : ℤ → ℝ} (hf : IsL1Density f) {c : ℝ} (hc : ∀ t, f t ≤ c) :
    ∑' t, f t ^ 2 ≤ c := by
  have hle : ∀ t, f t ^ 2 ≤ c * f t := fun t => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hc t) (hf.1 t)
  calc ∑' t, f t ^ 2 ≤ ∑' t, c * f t :=
        Summable.tsum_le_tsum hle (sq_summable hf) (hf.2.1.mul_left c)
    _ = c := by rw [tsum_mul_left, hf.2.2, mul_one]

/-- The number of points where a density is at least `θ` is at most `1 / θ`,
counted in any finite set (TeX 1455). -/
theorem sum_ind_ge_le {f : ℤ → ℝ} (hf : IsL1Density f) {θ : ℝ} (hθ : 0 < θ) (A : Finset ℤ) :
    ∑ s ∈ A, ind (θ ≤ f s) ≤ 1 / θ := by
  rw [le_div_iff₀ hθ, Finset.sum_mul]
  have h1 : ∑ s ∈ A, ind (θ ≤ f s) * θ ≤ ∑ s ∈ A, f s := by
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases h : θ ≤ f s
    · rw [ind_of h, one_mul]
      exact h
    · rw [ind_of_not h, zero_mul]
      exact hf.1 s
  have h2 : ∑ s ∈ A, f s ≤ ∑' s, f s := hf.2.1.sum_le_tsum A fun t _ => hf.1 t
  rw [hf.2.2] at h2
  exact h1.trans h2

/-- A density is at least `θ > 0` at finitely many points only. -/
theorem exists_finset_ge {f : ℤ → ℝ} (hf : Summable f) {θ : ℝ} (hθ : 0 < θ) :
    ∃ A : Finset ℤ, ∀ s, θ ≤ f s → s ∈ A := by
  have h := hf.tendsto_cofinite_zero.eventually (gt_mem_nhds hθ)
  rw [Filter.eventually_cofinite] at h
  exact ⟨h.toFinset, fun s hs => h.mem_toFinset.mpr (not_lt.mpr hs)⟩

/-! ## The standing hypotheses -/

/-- The properties of the function `g` of Proposition 4.10 used in its proof,
with the standing assumptions on the parameters: `p ∈ (0, 1/2]`,
`μ ∈ (0, 1/64]`, `N ≥ 1`, `ρ > 0` (the paper's `R = R̃ / (N √n)`), `H ≥ 8 ρ`;
`f` is a density, `log₂ f` is `μ⁴`-Lipschitz, `∑_{t ∈ I} f(t) ≤ ρ N` on every
integer interval of cardinality `N`, and `f ≤ 2 H`. -/
structure Hyp (p μ H ρ : ℝ) (N : ℕ) (f : ℤ → ℝ) : Prop where
  p0 : 0 < p
  p1 : p ≤ 1 / 2
  μ0 : 0 < μ
  μ1 : μ ≤ 1 / 64
  N1 : 1 ≤ N
  ρ0 : 0 < ρ
  Hρ : 8 * ρ ≤ H
  dens : IsL1Density f
  lip : LogLipschitz (μ ^ 4) f
  mass : ∀ a : ℤ, ∑ t ∈ Finset.Ico a (a + N), f t ≤ ρ * N
  le : ∀ t, f t ≤ 2 * H

section Hyp

variable {p μ H ρ : ℝ} {N : ℕ} {f : ℤ → ℝ}

theorem Hyp.p_le_one (h : Hyp p μ H ρ N f) : p ≤ 1 := by
  have := h.p1
  linarith

theorem Hyp.H_pos (h : Hyp p μ H ρ N f) : 0 < H := by
  have h1 := h.Hρ
  have h2 := h.ρ0
  linarith

theorem iter_le_of_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {g : ℤ → ℝ} {c : ℝ}
    (hg : ∀ t, g t ≤ c) (x : ℕ → ℤ) : ∀ (k : ℕ) (t : ℤ), iter p g x k t ≤ c
  | 0, t => hg t
  | k + 1, t => step_le h0 h1 (iter_le_of_le h0 h1 hg x k) (x k) t

theorem sum_iter_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {g : ℤ → ℝ} {c : ℝ} {N : ℕ}
    (hg : ∀ a : ℤ, ∑ t ∈ Finset.Ico a (a + N), g t ≤ c) (x : ℕ → ℤ) :
    ∀ (k : ℕ) (a : ℤ), ∑ t ∈ Finset.Ico a (a + N), iter p g x k t ≤ c
  | 0, a => hg a
  | k + 1, a => sum_step_le h0 h1 (sum_iter_le h0 h1 hg x k) (x k) a

/-- Every iterate `g_k` has the properties of `g` (TeX 1335-1336). -/
theorem Hyp.iter (h : Hyp p μ H ρ N f) (x : ℕ → ℤ) (k : ℕ) :
    Hyp p μ H ρ N (iter p f x k) where
  p0 := h.p0
  p1 := h.p1
  μ0 := h.μ0
  μ1 := h.μ1
  N1 := h.N1
  ρ0 := h.ρ0
  Hρ := h.Hρ
  dens := by
    rw [← bernAvg_eq_iter]
    exact h.dens.bernAvg h.p0.le h.p_le_one _
  lip := by
    rw [← bernAvg_eq_iter]
    exact h.lip.bernAvg h.p0.le h.p_le_one _
  mass := sum_iter_le h.p0.le h.p_le_one h.mass x k
  le := iter_le_of_le h.p0.le h.p_le_one h.le x k

end Hyp

end

end Tikhomirov.Refinement
