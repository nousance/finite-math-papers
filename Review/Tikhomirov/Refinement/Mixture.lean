module

public import Review.Tikhomirov.L2Update.Update
public import Review.Tikhomirov.L2Update.Shifts
public import Review.Tikhomirov.Refinement.Count
public import Review.Tikhomirov.Refinement.Iterates

@[expose] public section

/-!
# Proposition 4.10: Proposition 4.7 and Lemma 4.11 for unions of intervals

The proof of Proposition 4.10 applies Proposition 4.7 (stated for a shift
uniform on one integer interval of cardinality at least `N`) and the spike
count (TeX 1402) to a shift `X_i` uniform on a disjoint union of such intervals
(TeX 1235-1236, 1351-1358, 1447-1449). This file carries out both steps.

* `Few H μ N f`: the event `ℰ` of TeX 1339-1341 for the function `f`: every
  integer interval of cardinality `N` contains at most `μ N` points `t` with
  `f t ≥ H`.
* `dec p μ ρ N = (1/2) p (1-p) μ⁶ ρ² N`: the decrement of Proposition 4.7 with
  `c_{4.7} = 1/2` (`L2Update.l2_update`); `Drop p μ ρ N f y`: the squared
  `ℓ₂` norm drops by `dec` in the step along `y` (the event `ℰ̃` of
  TeX 1343-1346).
* `cnt_not_drop_le`: if `f` is not `Few`, then at most `1024 μ |S|` shifts `y`
  of a union `S` of intervals fail `Drop` (Proposition 4.7 with
  `g₁ = g₂ = f`, mixed over the intervals of `S`).
* `cnt_bad_le`: hence at most `1024 μ |S|` shifts are bad, a shift being bad
  when `f` is not `Few` and `Drop` fails (TeX 1351-1361).
* `spike_iter`: Lemma 4.11 for the iterates: if `f` is `Few` and `f ≤ 2H`,
  every iterate of `f` has at most `3 μ N` points `≥ √2 H` in every interval of
  cardinality `N` (TeX 1399-1403).
* `cnt_spike_add`, `cnt_spike_sub`: for a union `S` of intervals of
  cardinality at least `N`, at most `2 ν |S|` points `y ∈ S` have
  `h (s + y) ≥ θ` (resp. `h (s - y) ≥ θ`) when every window of length `N`
  contains at most `ν N` points where `h ≥ θ` (TeX 1447-1449).
-/

namespace Tikhomirov.Refinement

open Finset

noncomputable section

/-- The event `ℰ` of TeX 1339-1341 for the function `f`: every integer interval
of cardinality `N` contains at most `μ N` points `t` with `f t ≥ H`. -/
def Few (H μ : ℝ) (N : ℕ) (f : ℤ → ℝ) : Prop :=
  ∀ a : ℤ, cnt (Finset.Ico a (a + N)) (fun t => H ≤ f t) ≤ μ * N

/-- The decrement `c_{4.7} p (1-p) μ⁶ R² N` of Proposition 4.7, `c_{4.7} = 1/2`. -/
def dec (p μ ρ : ℝ) (N : ℕ) : ℝ := 1 / 2 * p * (1 - p) * μ ^ 6 * ρ ^ 2 * N

/-- The event `ℰ̃` of TeX 1343-1346 for one step from `f` along `y`. -/
def Drop (p μ ρ : ℝ) (N : ℕ) (f : ℤ → ℝ) (y : ℤ) : Prop :=
  ∑' t, step p f y t ^ 2 ≤ ∑' t, f t ^ 2 - dec p μ ρ N

section

variable {p μ H ρ : ℝ} {N : ℕ} {f : ℤ → ℝ}

theorem dec_pos (h : Hyp p μ H ρ N f) : 0 < dec p μ ρ N := by
  unfold dec
  have h1 : 0 < 1 - p := by
    have := h.p1
    linarith
  have hN : (0 : ℝ) < N := by exact_mod_cast h.N1
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) h.p0) h1)
    (pow_pos h.μ0 6)) (pow_pos h.ρ0 2)) hN

/-- Proposition 4.7 on one interval, with `g₁ = g₂ = f`: if `f` is not `Few`,
at most `1024 μ |I|` shifts of an interval `I` of cardinality at least `N`
fail `Drop`. -/
theorem cnt_not_drop_Icc (h : Hyp p μ H ρ N f) (hfew : ¬Few H μ N f) (a b : ℤ)
    (hab : N ≤ (Finset.Icc a b).card) :
    cnt (Finset.Icc a b) (fun y => ¬Drop p μ ρ N f y) ≤ 1024 * μ * (Finset.Icc a b).card := by
  classical
  unfold Few at hfew
  rw [not_forall] at hfew
  obtain ⟨a₀, ha₀⟩ := hfew
  rw [not_le] at ha₀
  have hspike : μ * N ≤
      ((Finset.filter (fun t => 8 * ρ ≤ f t) (Finset.Ico a₀ (a₀ + N))).card : ℝ) := by
    rw [← cnt_eq_card]
    exact ha₀.le.trans (cnt_mono fun t _ ht => h.Hρ.trans ht)
  have hIcc := Icc_eq_Ico_card a b
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = (Finset.Icc a b).card := ⟨_, rfl⟩
  rw [← hn'] at hab hIcc ⊢
  have hp1 : p < 1 := by
    have := h.p1
    linarith
  have key := L2Update.l2_update h.ρ0 h.p0 hp1 h.μ0 h.μ1 h.N1 h.dens.1 h.dens.1 h.dens.2.1
    h.dens.2.1 (L2Update.logLip_iff_logb.mpr h.lip) h.mass a₀ hspike a n' hab
  rw [← cnt_eq_card] at key
  have key2 : (1 - 1024 * μ) * n' ≤
      cnt (Finset.Ico a (a + (n' : ℤ))) (fun y => Drop p μ ρ N f y) := by
    refine key.trans (le_of_eq (cnt_congr fun y _ => ?_))
    simp only [Drop, dec, step]
    constructor <;> intro hh <;> linarith
  have hsum := cnt_add_cnt_not (Finset.Ico a (a + (n' : ℤ))) (fun y => Drop p μ ρ N f y)
  rw [card_Ico_nat] at hsum
  rw [hIcc]
  linarith

/-- **Proposition 4.7 for a union of intervals** (register item G7), with
`g₁ = g₂ = f`: if `f` is not `Few`, at most `1024 μ |S|` shifts `y ∈ S` fail
`Drop`. -/
theorem cnt_not_drop_le (h : Hyp p μ H ρ N f) (hfew : ¬Few H μ N f) {S : Finset ℤ}
    (hS : Statements.IsIntervalUnion N S) :
    cnt S (fun y => ¬Drop p μ ρ N f y) ≤ 1024 * μ * S.card :=
  cnt_intervalUnion_le hS _ fun a b hab => cnt_not_drop_Icc h hfew a b hab

/-- TeX 1351-1361 for one step: the shifts `y ∈ S` for which neither `ℰ` holds
for `f` nor the `ℓ₂` norm drops are at most `1024 μ |S|`. -/
theorem cnt_bad_le (h : Hyp p μ H ρ N f) {S : Finset ℤ}
    (hS : Statements.IsIntervalUnion N S) :
    cnt S (fun y => ¬Few H μ N f ∧ ¬Drop p μ ρ N f y) ≤ 1024 * μ * S.card := by
  by_cases hfew : Few H μ N f
  · rw [cnt_eq_zero fun y _ hh => hh.1 hfew]
    exact mul_nonneg (mul_nonneg (by norm_num) h.μ0.le) (Nat.cast_nonneg _)
  · exact (cnt_mono fun y _ hh => hh.2).trans (cnt_not_drop_le h hfew hS)

/-- **Lemma 4.11 for the iterates** (TeX 1399-1403): if `f ≤ 2H` and `f` is
`Few`, every iterate of `f` has at most `3 μ N` points `≥ √2 H` in every
integer interval of cardinality `N`. -/
theorem spike_iter (h : Hyp p μ H ρ N f) (hfew : Few H μ N f) (y : ℕ → ℤ) (k : ℕ) (b : ℤ) :
    cnt (Finset.Ico b (b + N)) (fun t => Real.sqrt 2 * H ≤ iter p f y k t) ≤ 3 * μ * N := by
  classical
  have hsp : ∀ a : ℤ,
      ((Finset.filter (fun t => H ≤ f t) (Finset.Ico a (a + N))).card : ℝ) ≤ μ * N :=
    fun a => by
      rw [← cnt_eq_card]
      exact hfew a
  have key := L2Update.card_bernoulli_avg_ge_le h.H_pos h.p0.le h.p_le_one h.le hsp
    (fun j : Fin k => y j) b
  rw [← cnt_eq_card] at key
  have hle : (Real.sqrt 2 - 1) *
      cnt (Finset.Ico b (b + N)) (fun t => Real.sqrt 2 * H ≤ iter p f y k t) ≤ μ * N := by
    refine le_trans (le_of_eq ?_) key
    congr 1
    refine cnt_congr fun t _ => ?_
    rw [← bernAvg_eq_iter]
    rfl
  have h43 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := (Real.le_sqrt' (by norm_num)).mpr (by norm_num)
  have hc := cnt_nonneg (Finset.Ico b (b + N)) (fun t => Real.sqrt 2 * H ≤ iter p f y k t)
  have h3 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 3 ≤ Real.sqrt 2 - 1 by linarith) hc
  linarith

end

/-- TeX 1447-1449: if every window of length `N` contains at most `ν N` points
where `h ≥ θ`, then at most `2 ν |S|` points `y` of a union `S` of intervals of
cardinality at least `N` satisfy `h (s + y) ≥ θ`. -/
theorem cnt_spike_add {N : ℕ} (hN : 1 ≤ N) {ν θ : ℝ} (hν : 0 ≤ ν) {h : ℤ → ℝ}
    (hB : ∀ c : ℤ, cnt (Finset.Ico c (c + N)) (fun t => θ ≤ h t) ≤ ν * N) {S : Finset ℤ}
    (hS : Statements.IsIntervalUnion N S) (s : ℤ) :
    cnt S (fun y => θ ≤ h (s + y)) ≤ 2 * ν * S.card :=
  cnt_intervalUnion_le hS _ fun a b hab =>
    cnt_Icc_le hN hν (fun c => cnt_window_add (Q := fun t => θ ≤ h t) hB s c) a b hab

/-- The same for `h (s - y) ≥ θ`. -/
theorem cnt_spike_sub {N : ℕ} (hN : 1 ≤ N) {ν θ : ℝ} (hν : 0 ≤ ν) {h : ℤ → ℝ}
    (hB : ∀ c : ℤ, cnt (Finset.Ico c (c + N)) (fun t => θ ≤ h t) ≤ ν * N) {S : Finset ℤ}
    (hS : Statements.IsIntervalUnion N S) (s : ℤ) :
    cnt S (fun y => θ ≤ h (s - y)) ≤ 2 * ν * S.card :=
  cnt_intervalUnion_le hS _ fun a b hab =>
    cnt_Icc_le hN hν (fun c => cnt_window_sub (Q := fun t => θ ≤ h t) hB s c) a b hab

end

end Tikhomirov.Refinement
