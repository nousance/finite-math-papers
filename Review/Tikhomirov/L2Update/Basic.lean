module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The `ℓ₂` update of Section 4: conventions and basic facts

Deterministic part of Section 4 of Tikhomirov, "Singularity of random Bernoulli
matrices" (Annals of Mathematics 191 (2020), arXiv:1812.09016v4). Nothing here
is probabilistic: a "uniformly random integer shift in an interval `J`" is
handled by counting the shifts in `J` with a given property.

Conventions of this directory.

* An integer interval with left end `a` and cardinality `m : ℕ` is
  `Finset.Ico a (a + m)`.
* `Tikhomirov.L2Update.LogLip η g` says that `log₂ g` is `η`-Lipschitz
  (TeX 1018): `g` is positive and consecutive values differ by a factor of at
  most `2 ^ η`.
* The squared `ℓ₂` norm of `g : ℤ → ℝ` is `∑' t, g t ^ 2`; "`g ∈ ℓ₁(ℤ)`,
  `g ≥ 0`" is `Summable g` together with `∀ t, 0 ≤ g t`.

Main statements of this file.

* `logLip_iff_logb`: `LogLip η g` is the statement that `g > 0` and
  `|log₂ (g t) - log₂ (g (t + 1))| ≤ η` for all `t`.
* `LogLip.le_rpow_mul_add`, `LogLip.add_le_rpow_mul`, `LogLip.rpow_neg_mul_le`:
  consequences of the Lipschitz condition at distance `j`.
* `summable_sq_of_nonneg`: a non-negative summable function on `ℤ` is square
  summable; `summable_shift`, `tsum_shift`: invariance under integer shifts.
* `card_filter_shift`: shifting an integer interval together with a predicate.
* `card_filter_Ico_mul_le`, `exists_block_count`: covering a long interval by
  consecutive blocks of a fixed length.
-/

namespace Tikhomirov.L2Update

/-- `log₂ g` is `η`-Lipschitz on `ℤ`: `g` is positive and
`2 ^ (-η) * g t ≤ g (t + 1) ≤ 2 ^ η * g t` for all `t`. -/
def LogLip (η : ℝ) (g : ℤ → ℝ) : Prop :=
  ∀ t, 0 < g t ∧ g (t + 1) ≤ (2 : ℝ) ^ η * g t ∧ g t ≤ (2 : ℝ) ^ η * g (t + 1)

theorem LogLip.pos {η : ℝ} {g : ℤ → ℝ} (h : LogLip η g) (t : ℤ) : 0 < g t := (h t).1

theorem logb_two_sub_le_iff {x y η : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.logb 2 x - Real.logb 2 y ≤ η ↔ x ≤ (2 : ℝ) ^ η * y := by
  rw [sub_le_iff_le_add, Real.logb_le_iff_le_rpow (by norm_num) hx,
    Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hy]

/-- `LogLip η g` in logarithmic form: `g` is positive and `log₂ g` changes by at most
`η` between consecutive integers. -/
theorem logLip_iff_logb {η : ℝ} {g : ℤ → ℝ} :
    LogLip η g ↔
      (∀ t, 0 < g t) ∧ ∀ t, |Real.logb 2 (g t) - Real.logb 2 (g (t + 1))| ≤ η := by
  constructor
  · intro h
    refine ⟨fun t => (h t).1, fun t => ?_⟩
    rw [abs_le]
    constructor
    · have := (logb_two_sub_le_iff (h (t + 1)).1 (h t).1).mpr (h t).2.1
      linarith
    · exact (logb_two_sub_le_iff (h t).1 (h (t + 1)).1).mpr (h t).2.2
  · rintro ⟨hpos, h⟩ t
    have h' := abs_le.mp (h t)
    exact ⟨hpos t, (logb_two_sub_le_iff (hpos (t + 1)) (hpos t)).mp (by linarith),
      (logb_two_sub_le_iff (hpos t) (hpos (t + 1))).mp h'.2⟩

/-- Moving `j` steps to the right loses at most the factor `2 ^ (η * j)`. -/
theorem LogLip.le_rpow_mul_add {η : ℝ} {g : ℤ → ℝ} (h : LogLip η g) (t : ℤ) (j : ℕ) :
    g t ≤ (2 : ℝ) ^ (η * j) * g (t + j) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    have e : (2 : ℝ) ^ (η * ((j : ℝ) + 1)) = (2 : ℝ) ^ (η * j) * (2 : ℝ) ^ η := by
      rw [← Real.rpow_add h2]
      congr 1
      ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (η * j) := Real.rpow_pos_of_pos h2 _
    rw [e, ← add_assoc, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (h (t + j)).2.2 hpos.le)

/-- Moving `j` steps to the right gains at most the factor `2 ^ (η * j)`. -/
theorem LogLip.add_le_rpow_mul {η : ℝ} {g : ℤ → ℝ} (h : LogLip η g) (t : ℤ) (j : ℕ) :
    g (t + j) ≤ (2 : ℝ) ^ (η * j) * g t := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    have e : (2 : ℝ) ^ (η * ((j : ℝ) + 1)) = (2 : ℝ) ^ η * (2 : ℝ) ^ (η * j) := by
      rw [← Real.rpow_add h2]
      congr 1
      ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ η := Real.rpow_pos_of_pos h2 _
    rw [e, ← add_assoc, mul_assoc]
    exact (h (t + j)).2.1.trans (mul_le_mul_of_nonneg_left ih hpos.le)

/-- `log₂ g` is `η`-Lipschitz, in the two-point form: `g s ≥ 2 ^ (-η |t - s|) * g t`. -/
theorem LogLip.rpow_neg_mul_le {η : ℝ} {g : ℤ → ℝ} (h : LogLip η g) (s t : ℤ) :
    (2 : ℝ) ^ (-(η * |(t : ℝ) - (s : ℝ)|)) * g t ≤ g s := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have key : ∀ (j : ℕ) (u v : ℝ), u ≤ (2 : ℝ) ^ (η * j) * v →
      (2 : ℝ) ^ (-(η * (j : ℝ))) * u ≤ v := by
    intro j u v huv
    rw [Real.rpow_neg h2.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos h2 _)]
    exact huv
  rcases le_total t s with hts | hst
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, s = t + j := ⟨(s - t).toNat, by omega⟩
    have habs : |(t : ℝ) - ((t + (j : ℤ) : ℤ) : ℝ)| = (j : ℝ) := by
      push_cast
      rw [show (t : ℝ) - ((t : ℝ) + (j : ℝ)) = -(j : ℝ) by ring, abs_neg, Nat.abs_cast]
    rw [habs]
    exact key j _ _ (h.le_rpow_mul_add t j)
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, t = s + j := ⟨(t - s).toNat, by omega⟩
    have habs : |((s + (j : ℤ) : ℤ) : ℝ) - (s : ℝ)| = (j : ℝ) := by
      push_cast
      rw [show (s : ℝ) + (j : ℝ) - (s : ℝ) = (j : ℝ) by ring, Nat.abs_cast]
    rw [habs]
    exact key j _ _ (h.add_le_rpow_mul s j)

/-! ### Summability -/

theorem le_tsum_of_nonneg {g : ℤ → ℝ} (hg : Summable g) (h0 : ∀ t, 0 ≤ g t) (t : ℤ) :
    g t ≤ ∑' s, g s :=
  hg.le_tsum t (fun j _ => h0 j)

/-- A non-negative summable function on `ℤ` is square summable. -/
theorem summable_sq_of_nonneg {g : ℤ → ℝ} (hg : Summable g) (h0 : ∀ t, 0 ≤ g t) :
    Summable (fun t => g t ^ 2) := by
  refine Summable.of_nonneg_of_le (fun t => sq_nonneg _) (fun t => ?_)
    (hg.mul_left (∑' s, g s))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (le_tsum_of_nonneg hg h0 t) (h0 t)

theorem summable_shift {g : ℤ → ℝ} (hg : Summable g) (y : ℤ) :
    Summable (fun t => g (t + y)) :=
  (Equiv.addRight y).summable_iff.mpr hg

theorem tsum_shift (g : ℤ → ℝ) (y : ℤ) : ∑' t, g (t + y) = ∑' t, g t :=
  (Equiv.addRight y).tsum_eq g

/-! ### Counting in integer intervals -/

/-- Shifting an interval and a predicate together does not change the count. -/
theorem card_filter_shift (P : ℤ → Prop) [DecidablePred P] (a b s : ℤ) :
    (Finset.filter (fun t => P (t + s)) (Finset.Ico a b)).card =
      (Finset.filter P (Finset.Ico (a + s) (b + s))).card := by
  apply Finset.card_bij (fun t _ => t + s)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
    exact ⟨⟨by omega, by omega⟩, ht.2⟩
  · intro t₁ _ t₂ _ h
    exact add_right_cancel h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_Ico] at hu
    refine ⟨u - s, ?_, by ring⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [sub_add_cancel]
    exact hu.2

/-- If every interval of cardinality `m` contains at most `B` points with property
`P`, then an interval of cardinality `k * m` contains at most `k * B` of them. -/
theorem card_filter_Ico_mul_le {P : ℤ → Prop} [DecidablePred P] {m : ℕ} {B : ℝ}
    (hB : ∀ c : ℤ, ((Finset.filter P (Finset.Ico c (c + m))).card : ℝ) ≤ B) (b : ℤ) (k : ℕ) :
    ((Finset.filter P (Finset.Ico b (b + ((k * m : ℕ) : ℤ)))).card : ℝ) ≤ k * B := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : b + (((k + 1) * m : ℕ) : ℤ) = b + ((k * m : ℕ) : ℤ) + (m : ℤ) := by
      push_cast
      ring
    have hle : b ≤ b + ((k * m : ℕ) : ℤ) := by omega
    have hle' : b + ((k * m : ℕ) : ℤ) ≤ b + ((k * m : ℕ) : ℤ) + (m : ℤ) := by omega
    have hcard : (Finset.filter P (Finset.Ico b (b + (((k + 1) * m : ℕ) : ℤ)))).card ≤
        (Finset.filter P (Finset.Ico b (b + ((k * m : ℕ) : ℤ)))).card +
          (Finset.filter P (Finset.Ico (b + ((k * m : ℕ) : ℤ))
            (b + ((k * m : ℕ) : ℤ) + (m : ℤ)))).card := by
      rw [e, ← Finset.Ico_union_Ico_eq_Ico hle hle', Finset.filter_union]
      exact Finset.card_union_le _ _
    have hcardR : ((Finset.filter P (Finset.Ico b (b + (((k + 1) * m : ℕ) : ℤ)))).card : ℝ) ≤
        ((Finset.filter P (Finset.Ico b (b + ((k * m : ℕ) : ℤ)))).card : ℝ) +
          ((Finset.filter P (Finset.Ico (b + ((k * m : ℕ) : ℤ))
            (b + ((k * m : ℕ) : ℤ) + (m : ℤ)))).card : ℝ) := by
      exact_mod_cast hcard
    have h1 := hB (b + ((k * m : ℕ) : ℤ))
    push_cast at ih hcardR h1 ⊢
    linarith

/-- For `1 ≤ m ≤ n`, an interval of cardinality `n` is covered by `k` consecutive
blocks of cardinality `m` with `k * m ≤ 2 * n`. -/
theorem exists_block_count {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∃ k : ℕ, n ≤ k * m ∧ k * m ≤ 2 * n := by
  refine ⟨n / m + 1, ?_, ?_⟩
  · have h1 := Nat.div_add_mod n m
    have h2 := Nat.mod_lt n hm
    have h3 : (n / m + 1) * m = m * (n / m) + m := by ring
    omega
  · have h1 := Nat.div_mul_le_self n m
    have h3 : (n / m + 1) * m = n / m * m + m := by ring
    omega

end Tikhomirov.L2Update
