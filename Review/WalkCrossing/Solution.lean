module

public import Review.WalkExtraProof.Copies
public import Review.WalkExtraProof.CrossingRoot
public import Review.WalkExtraProof.Numbers
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

/-!
# Where long lists of equal steps beat pairs

A single row has nonzero entries of one common size, with any signs and any extra
zeros. Compare the probability M that fair signs hit a target with the probability Z
that lazy steps return to zero. A pair of equal steps gives M/Z = 1/(2α), where
α = 1 − 4p + 6p². Long lists of even length approach √(8p). For step probabilities
up to 1/4 no such row does better than the larger of the two values. The second one
overtakes the first at the only root in (0, 1/4] of 32p(1 − 4p + 6p²)² = 1.
-/

noncomputable section
namespace FiniteMath.Verification.WalkCrossing

open Filter Finset
open scoped Classical Topology

/-- A fair bit takes the two residues modulo two with equal probability. -/
abbrev Bit := ZMod 2

/-- A lazy step either stays put or carries one of the two bits. -/
abbrev Step := Option Bit

/-- The two bit values encode the signs −1 and +1. -/
def sign (x : Bit) : ℤ := 2 * (x.val : ℤ) - 1

/-- The displacement is zero for a stay and the encoded sign otherwise. -/
def jump : Step → ℤ
  | none => 0
  | some x => sign x

/-- Each of the two nonzero displacements has probability p. -/
def weight (p : ℝ) : Step → ℝ
  | none => 1 - 2 * p
  | some _ => p

variable {I N : Type} [Fintype I]

/-- M: probability that A applied to independent fair signs equals b. -/
def signMass (A : Matrix N I ℚ) (b : N → ℚ) : ℝ :=
  (∑ x : I → Bit, if A.mulVec (fun i => (sign (x i) : ℚ)) = b then (1 : ℝ) else 0) /
    2 ^ Fintype.card I

/-- Z: probability that A applied to independent lazy steps equals zero. -/
def lazyMass (p : ℝ) (A : Matrix N I ℚ) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) *
    (if A.mulVec (fun i => (jump (y i) : ℚ)) = 0 then 1 else 0)

/-- α, the probability that two equal lazy steps cancel. -/
def pairMass (p : ℝ) : ℝ := 1 - 4*p + 6*p^2

/-- All nonzero entries of the row have the same absolute value. -/
def EqualSteps (A : Matrix Unit I ℚ) : Prop :=
  ∀ i j, A () i ≠ 0 → A () j ≠ 0 → |A () i| = |A () j|

/-- The number of nonzero steps in a row. -/
def length (A : Matrix Unit I ℚ) : ℕ := (univ.filter fun i => A () i ≠ 0).card

/-- One row of n ones. -/
def ones (n : ℕ) : Matrix Unit (Fin n) ℚ := Matrix.of fun _ _ => 1

/-- k independent copies of a row of n ones. -/
def copies (k n : ℕ) : Matrix (Fin k) (Fin k × Fin n) ℚ :=
  Matrix.of fun i j => if i = j.1 then 1 else 0

/-- The left side of the equation 32p(1 − 4p + 6p²)² = 1. -/
def balance (p : ℝ) : ℝ := 32 * p * (1 - 4*p + 6*p^2)^2

variable {p : ℝ}

private theorem lazy_pos (hp : 0 < p) (hle : p ≤ 1/4) {A : Matrix Unit I ℚ}
    (h : EqualSteps A) : 0 < lazyMass p A := WalkExtra.lazyMass_pos hp hle h

private theorem ratio_le (hp : 0 < p) (hle : p ≤ 1/4) {A : Matrix Unit I ℚ} (h : EqualSteps A)
    (hn : 0 < length A) (b : Unit → ℚ) :
    signMass A b / lazyMass p A ≤ max (1 / (2 * pairMass p)) (√(8*p)) :=
  (div_le_iff₀ (lazy_pos hp hle h)).mpr (WalkExtra.equal_bound hp hle h hn b).1

private theorem pair_pos (p : ℝ) : 0 < pairMass p := WalkExtra.pairMass_pos p

private theorem larger {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/4) (root : balance c = 1)
    (hp : 0 < p) (hle : p ≤ 1/4) : 1 / (2 * pairMass p) < √(8*p) ↔ c < p :=
  (WalkExtra.overtakes p).trans (WalkExtra.balance_sign hc hc' root hp hle)

/-- The least upper bound of M/Z over all lengths n ≥ 1, signs, zeros and targets. -/
theorem supremum (hp : 0 < p) (hle : p ≤ 1/4) :
    IsLUB {r : ℝ | ∃ (m : ℕ) (A : Matrix Unit (Fin m) ℚ) (b : Unit → ℚ),
        EqualSteps A ∧ 1 ≤ length A ∧ r = signMass A b / lazyMass p A}
      (max (1 / (2 * pairMass p)) (√(8*p))) := by
  constructor
  · rintro r ⟨m, A, b, h, hn, rfl⟩
    exact ratio_le hp hle h hn b
  · intro r hr
    refine max_le ?_ ?_
    · have h1 : signMass (ones 2) 0 = 1/2 := (WalkExtra.ones_two p).1
      have h2 : lazyMass p (ones 2) = pairMass p := (WalkExtra.ones_two p).2
      rw [show 1 / (2 * pairMass p) = signMass (ones 2) 0 / lazyMass p (ones 2) by
        rw [h1, h2, div_div]]
      exact hr ⟨2, ones 2, 0, WalkExtra.ones_equal 2,
        (by decide : 1 ≤ 2).trans_eq (WalkExtra.ones_length 2).symm, rfl⟩
    · refine le_of_tendsto (WalkExtra.ones_limit hp hle) ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact hr ⟨2*m, ones (2*m), 0, WalkExtra.ones_equal _,
        (by omega : 1 ≤ 2*m).trans_eq (WalkExtra.ones_length _).symm, rfl⟩

/-- A pair attains the first value. -/
theorem pair_value (p : ℝ) :
    signMass (ones 2) 0 / lazyMass p (ones 2) = 1 / (2 * pairMass p) := by
  have h1 : signMass (ones 2) 0 = 1/2 := (WalkExtra.ones_two p).1
  have h2 : lazyMass p (ones 2) = pairMass p := (WalkExtra.ones_two p).2
  rw [h1, h2, div_div]

/-- The second value is the limit for even lengths at target zero. -/
theorem even_limit (hp : 0 < p) (hle : p ≤ 1/4) :
    Tendsto (fun m : ℕ => signMass (ones (2*m)) 0 / lazyMass p (ones (2*m))) atTop
      (𝓝 √(8*p)) := by
  exact WalkExtra.ones_limit hp hle

/-- More than two nonzero steps never attain the least upper bound. -/
theorem strict_beyond_two (hp : 0 < p) (hle : p ≤ 1/4) (A : Matrix Unit I ℚ) (b : Unit → ℚ)
    (equal : EqualSteps A) (long : 2 < length A) :
    signMass A b / lazyMass p A < max (1 / (2 * pairMass p)) (√(8*p)) := by
  have h : 0 < length A := by omega
  exact (div_lt_iff₀ (lazy_pos hp hle equal)).mpr
    ((WalkExtra.equal_bound hp hle equal h b).2 (ne_of_gt long))

/-- The equation has exactly one solution in (0, 1/4], with the stated enclosure. -/
theorem crossing :
    ∃ c : ℝ, (0 < c ∧ c ≤ 1/4 ∧ balance c = 1) ∧
      (∀ x : ℝ, 0 < x → x ≤ 1/4 → balance x = 1 → x = c) ∧
      0.0452051209056 < c ∧ c < 0.0452051209057 := by
  obtain ⟨c, h1, h2, h3⟩ := WalkExtra.root_exists
  have hc : 0 < c := lt_trans (by norm_num) h1
  have hc' : c ≤ 1/4 := h2.le.trans (by norm_num)
  exact ⟨c, ⟨hc, hc', h3⟩, fun x hx hx' rx => WalkExtra.root_unique hc hc' h3 hx hx' rx, h1, h2⟩

/-- The left side first increases and then decreases, according to the sign of
1 − 12p + 30p², and ends at 9/8. -/
theorem shape :
    (∀ x : ℝ, HasDerivAt balance (32 * pairMass x * (1 - 12*x + 30*x^2)) x ∧ 0 < pairMass x) ∧
    ∃ r : ℝ, 0 < r ∧ r < 1/4 ∧
      (∀ x : ℝ, 0 ≤ x → x < r → 0 < 1 - 12*x + 30*x^2) ∧
      (∀ x : ℝ, r < x → x ≤ 1/4 → 1 - 12*x + 30*x^2 < 0) ∧
      StrictMonoOn balance (Set.Icc 0 r) ∧ StrictAntiOn balance (Set.Icc r (1/4)) ∧
      balance (1/4) = 9/8 := by
  refine ⟨fun x => ⟨WalkExtra.balance_deriv x, pair_pos x⟩, WalkExtra.turn, ?_, ?_,
    fun x _ h => WalkExtra.quad_pos h, fun x h h' => WalkExtra.quad_neg h h',
    WalkExtra.balance_mono, WalkExtra.balance_anti, WalkExtra.balance_end⟩
  · linarith [WalkExtra.turn_bounds.1]
  · linarith [WalkExtra.turn_bounds.2]

/-- Past the crossing every sufficiently long even list of equal steps violates the
bound 2αM ≤ Z at target zero. -/
theorem failure {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/4) (root : balance c = 1)
    (above : c < p) (hle : p ≤ 1/4) :
    ∀ᶠ m : ℕ in atTop,
      lazyMass p (ones (2*m)) < 2 * pairMass p * signMass (ones (2*m)) 0 := by
  have hp := hc.trans above
  have h := (even_limit hp hle).eventually_const_lt ((larger hc hc' root hp hle).mpr above)
  filter_upwards [h] with m hm
  have hz : 0 < lazyMass p (ones (2*m)) := lazy_pos hp hle (WalkExtra.ones_equal _)
  rw [div_lt_div_iff₀ (mul_pos two_pos (pair_pos p)) hz] at hm
  linarith

/-- Independent copies violate the bound in every positive rank. -/
theorem failure_in_rank {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/4) (root : balance c = 1)
    (above : c < p) (hle : p ≤ 1/4) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 0 < k → (copies k (2*m)).rank = k ∧
      lazyMass p (copies k (2*m)) < (2 * pairMass p)^k * signMass (copies k (2*m)) 0 := by
  filter_upwards [failure hc hc' root above hle, eventually_ge_atTop 1] with m hm hm1 k hk
  refine ⟨WalkExtra.copies_rank k (by omega), ?_⟩
  have h1 : lazyMass p (copies k (2*m)) = lazyMass p (ones (2*m))^k :=
    WalkExtra.copies_lazy p k (2*m)
  have h2 : signMass (copies k (2*m)) 0 = signMass (ones (2*m)) 0^k :=
    WalkExtra.copies_sign k (2*m)
  rw [h1, h2, ← mul_pow]
  exact pow_lt_pow_left₀ hm
    (lazy_pos (hc.trans above) hle (WalkExtra.ones_equal _)).le hk.ne'

/-- For rows of equal steps the bound of the main theorem holds exactly up to the crossing. -/
theorem exact_range {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/4) (root : balance c = 1)
    (hp : 0 < p) (hle : p ≤ 1/4) :
    (∀ (m : ℕ) (A : Matrix Unit (Fin m) ℚ) (b : Unit → ℚ), EqualSteps A →
      (2 * pairMass p)^A.rank * signMass A b ≤ lazyMass p A) ↔ p ≤ c := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨m, hm, hm1⟩ := ((failure hc hc' root (not_le.mp hlt) hle).and
      (eventually_ge_atTop 1)).exists
    have h1 := h (2*m) (ones (2*m)) 0 (WalkExtra.ones_equal _)
    have hr : (ones (2*m)).rank = 1 := WalkExtra.rank_row (by
      rw [show WalkExtra.length (ones (2*m)) = 2*m from WalkExtra.ones_length _]; omega)
    rw [hr, pow_one] at h1
    exact h1.not_gt hm
  · intro hpc m A b h
    rcases Nat.eq_zero_or_pos (length A) with h0 | hn
    · have hA : A = 0 := WalkExtra.rank_zero_row h0
      have hz : lazyMass p A = 1 := by
        have h1 := WalkExtra.lazyMass_eq p h
        rw [show WalkExtra.length A = 0 from h0, (WalkExtra.lazyInt_start p).1] at h1
        have : Real.pi/2 ≠ 0 := by positivity
        exact mul_left_cancel₀ this (h1.trans (mul_one _).symm)
      rw [hz, hA, Matrix.rank_zero, pow_zero, one_mul]
      have h1 := WalkExtra.signMass_le h b
      rw [show WalkExtra.length A = 0 from h0, WalkExtra.fairInt] at h1
      simp only [pow_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
      rw [← hA]
      have : 0 < Real.pi/2 := by positivity
      exact le_of_mul_le_mul_left (h1.trans_eq (mul_one _).symm) this
    · have hr : A.rank = 1 := WalkExtra.rank_row hn
      have h1 := ratio_le hp hle h hn b
      rw [max_eq_left (not_lt.mp fun hlt => ((larger hc hc' root hp hle).mp hlt).not_ge hpc),
        div_le_div_iff₀ (lazy_pos hp hle h) (mul_pos two_pos (pair_pos p))] at h1
      rw [hr, pow_one]
      linarith

/-- The size of the violation for 1024 steps at p = 1/22. -/
theorem long_example :
    1.00048 < 2 * pairMass (1/22) * signMass (ones 1024) 0 / lazyMass (1/22) (ones 1024) ∧
    2 * pairMass (1/22) * signMass (ones 1024) 0 / lazyMass (1/22) (ones 1024) < 1.00049 := by
  exact WalkExtra.long_value

/-- At p = 1/22 the first positive even length violating the bound at zero is 734. -/
theorem first_even :
    IsLeast {n : ℕ | 0 < n ∧ Even n ∧
      lazyMass (1/22) (ones n) < 2 * pairMass (1/22) * signMass (ones n) 0} 734 := by
  have key (m : ℕ) (hm : 0 < m) (hm' : m ≤ 367) :
      lazyMass (1/22) (ones (2*m)) < 2 * pairMass (1/22) * signMass (ones (2*m)) 0 ↔ m = 367 :=
    WalkExtra.first_violation hm hm'
  refine ⟨⟨by norm_num, by decide, (key 367 (by norm_num) le_rfl).mpr rfl⟩, ?_⟩
  rintro n ⟨hn, heven, h⟩
  obtain ⟨m, rfl⟩ := heven.exists_two_nsmul
  rw [smul_eq_mul] at *
  by_contra hlt
  have := (key m (by omega) (by omega)).mp h
  omega

end FiniteMath.Verification.WalkCrossing
