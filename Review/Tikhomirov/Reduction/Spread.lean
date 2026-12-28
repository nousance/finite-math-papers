module

public import Review.Tikhomirov.Reduction.Smin

@[expose] public section

/-!
# Incompressible vectors are spread

The part of Lemma 3.4 of Rudelson–Vershynin 2008 that formula (3.1) of
Tikhomirov's paper uses (item 2 of "What Theorem A needs from
Rudelson–Vershynin" in `README.md`): an incompressible unit vector has more
than `δ n` coordinates of absolute value at least `ν / √n`.

`spreadSet ν x` is the set of those coordinates. `card_spreadSet_gt` is the
statement, with a strict inequality: `δ n < |spreadSet ν x|` for
`x ∈ Incomp n δ ν` and `ν ≥ 0`; there is no hypothesis on `δ`.

Why the inequality is strict and the threshold non-strict. `Comp n δ ν` is
defined with the non-strict inequalities `suppCard y ≤ δ n` and
`‖x - y‖₂ ≤ ν`. If `|spreadSet ν x| ≤ δ n`, let `y` be `x` restricted to
`spreadSet ν x`. Then `suppCard y ≤ δ n`, and every coordinate `i` outside the
set has `|x i| < ν / √n`, so `‖x - y‖₂² ≤ n (ν / √n)² = ν²`; hence
`x ∈ Comp n δ ν`. (The proof only uses `x_i² ≤ ν² / n` off the set, so it does
not matter whether the complement is empty.)
-/

namespace Tikhomirov.Reduction

open Finset

noncomputable section

open Classical in
/-- The coordinates `k` of `x ∈ ℝⁿ` with `|x k| ≥ ν / √n`. -/
def spreadSet {n : ℕ} (ν : ℝ) (x : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter fun k => ν / Real.sqrt n ≤ |x k|

theorem mem_spreadSet {n : ℕ} {ν : ℝ} {x : Fin n → ℝ} {k : Fin n} :
    k ∈ spreadSet ν x ↔ ν / Real.sqrt n ≤ |x k| := by
  unfold spreadSet
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ k, h⟩⟩

/-- A unit vector whose coordinates outside a set `S` of at most `δ n` indices
are at most `ν / √n` in absolute value is compressible: its restriction to `S`
is within `ν` of it. -/
theorem mem_comp_of_small_off {n : ℕ} {δ ν : ℝ} (hν : 0 ≤ ν) {x : Fin n → ℝ}
    (hx : x ∈ sphere n) (S : Finset (Fin n)) (hcard : (S.card : ℝ) ≤ δ * n)
    (hoff : ∀ i, i ∉ S → |x i| ≤ ν / Real.sqrt n) : x ∈ Comp n δ ν := by
  have hn : 0 < n := pos_of_mem_sphere hx
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let y : Fin n → ℝ := fun k => if k ∈ S then x k else 0
  have hyS : ∀ k, k ∈ S → y k = x k := fun _ hk => ite_eq_left hk
  have hyN : ∀ k, k ∉ S → y k = 0 := fun _ hk => ite_eq_right hk
  refine ⟨hx, y, ?_, ?_⟩
  · have hle : suppCard y ≤ S.card := by
      unfold suppCard
      refine card_le_card fun k hk => ?_
      by_contra hkS
      exact (mem_filter.mp hk).2 (hyN k hkS)
    exact (Nat.cast_le.mpr hle).trans hcard
  · unfold l2norm
    refine Real.sqrt_le_iff.mpr ⟨hν, ?_⟩
    have hterm : ∀ i : Fin n, (x - y) i ^ 2 ≤ ν ^ 2 / n := by
      intro i
      rw [Pi.sub_apply]
      by_cases hi : i ∈ S
      · rw [hyS i hi, sub_self, zero_pow two_ne_zero]
        exact div_nonneg (sq_nonneg ν) hn'.le
      · rw [hyN i hi, sub_zero]
        have h1 : |x i| ^ 2 ≤ (ν / Real.sqrt n) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hoff i hi) 2
        rw [sq_abs, div_pow, Real.sq_sqrt hn'.le] at h1
        exact h1
    calc ∑ i, (x - y) i ^ 2 ≤ ∑ _i : Fin n, ν ^ 2 / n := sum_le_sum fun i _ => hterm i
      _ = ν ^ 2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
          mul_div_cancel_left₀ _ hn'.ne']

/-- If at most `δ n` coordinates of the unit vector `x` have absolute value at
least `ν / √n`, then `x` is compressible. -/
theorem mem_comp_of_card_spreadSet_le {n : ℕ} {δ ν : ℝ} (hν : 0 ≤ ν) {x : Fin n → ℝ}
    (hx : x ∈ sphere n) (hcard : ((spreadSet ν x).card : ℝ) ≤ δ * n) : x ∈ Comp n δ ν :=
  mem_comp_of_small_off hν hx (spreadSet ν x) hcard fun _ hi =>
    (not_le.mp fun h => hi (mem_spreadSet.mpr h)).le

/-- **Incompressible vectors are spread.** For `ν ≥ 0` and `x ∈ Incomp n δ ν`,
strictly more than `δ n` coordinates of `x` have absolute value at least
`ν / √n`. -/
theorem card_spreadSet_gt {n : ℕ} {δ ν : ℝ} (hν : 0 ≤ ν) {x : Fin n → ℝ}
    (hx : x ∈ Incomp n δ ν) : δ * n < ((spreadSet ν x).card : ℝ) := by
  by_contra h
  exact hx.2 (mem_comp_of_card_spreadSet_le hν hx.1 (not_lt.mp h))

/-- The same with an explicit finite set: there is a set of more than `δ n`
coordinates on which `|x k| ≥ ν / √n`. -/
theorem exists_spread {n : ℕ} {δ ν : ℝ} (hν : 0 ≤ ν) {x : Fin n → ℝ}
    (hx : x ∈ Incomp n δ ν) :
    ∃ S : Finset (Fin n), δ * n < (S.card : ℝ) ∧ ∀ k ∈ S, ν / Real.sqrt n ≤ |x k| :=
  ⟨spreadSet ν x, card_spreadSet_gt hν hx, fun _ hk => mem_spreadSet.mp hk⟩

end

end Tikhomirov.Reduction
