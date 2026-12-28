module

public import Review.ExpansionProof.MarkedAssignments

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Marked

open Finset Function Core Partition Sixth.Triples
open scoped Classical

/-! # Normalized sums of block statistics

Use named blocks for the counting argument. The normalization includes
one factor of two for each copy, divides by the ways to name the blocks,
and divides by the factorial of the support size. Distinguishing a single
block cancels one factor from the block factorial.
-/

abbrev Statistic := (k : ℕ) → (Fin k → ℕ) → ℕ

def unitWeight : Statistic := fun _ _ => 1

def mark (g : ℕ → ℕ) (F : Statistic) : Statistic
  | 0, _ => 0
  | k+1, l => ∑ j, g (l j) * F k (l ∘ j.succAbove)

def raw (s k : ℕ) (F : Statistic) : ℕ := ∑ u ∈ assignments s k, F k (sizes u)

def stat (t s : ℕ) (F : Statistic) : ℝ :=
  if t ≤ s then
    (2 : ℝ)^t * raw s (s-t) F / (((s-t).factorial : ℝ) * s.factorial)
  else 0

def ordinary (a : ℕ) : ℝ := (2 : ℝ)^a / (a+1).factorial

variable {s t k : ℕ}

theorem stat_eq (hs : t + k = s) (F : Statistic) :
    stat t s F = (2 : ℝ)^t * raw s k F / ((k.factorial : ℝ) * s.factorial) := by
  rw [stat, ite_eq_left (by omega), show s-t = k by omega]

theorem stat_eq_zero (hs : s < t) (F : Statistic) : stat t s F = 0 := by
  rw [stat, ite_eq_right (by omega)]

theorem raw_mark (hs : t + k + 1 = s) (g : ℕ → ℕ) (F : Statistic) :
    raw s (k+1) (mark g F) = (k+1) * ∑ a ∈ Icc 1 t,
      s.choose (a+1) * (g (a+1) * raw (s-(a+1)) k F) := by
  unfold raw
  simp only [mark]
  rw [sum_comm]
  simp only [sum_fixed_name _ g (F k) t hs, sum_const, card_fin, smul_eq_mul]

theorem normalization {a : ℕ} (k : ℕ) (ha : a ≤ t) (hs : a+1 ≤ s) (x y : ℝ) :
    (2 : ℝ)^t * ((↑(k+1 : ℕ) : ℝ) * ((s.choose (a+1) : ℝ) * (x * y))) /
        (((k+1).factorial : ℝ) * s.factorial) =
      ordinary a * x *
        ((2 : ℝ)^(t-a) * y / ((k.factorial : ℝ) * (s-(a+1)).factorial)) := by
  have hc : (s.choose (a+1) : ℝ) * (a+1).factorial * (s-(a+1)).factorial = s.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hs
  have hp : (0 : ℝ) < s.choose (a+1) := by exact_mod_cast Nat.choose_pos hs
  rw [ordinary, ← hc, Nat.factorial_succ k, Nat.cast_mul, ← pow_sub_mul_pow (2 : ℝ) ha]
  field_simp

theorem stat_mark_pos (hs : t + k + 1 = s) (g : ℕ → ℕ) (F : Statistic) :
    stat t s (mark g F) = ∑ a ∈ Icc 1 t,
      ordinary a * g (a+1) * stat (t-a) (s-(a+1)) F := by
  rw [stat_eq (k := k+1) (by omega), raw_mark hs]
  simp only [Nat.cast_mul, Nat.cast_sum, mul_sum, sum_div]
  refine sum_congr rfl fun a ha => ?_
  have hu := (mem_Icc.mp ha).2
  rw [stat_eq (k := k) (by omega)]
  exact normalization k hu (by omega) _ _

theorem stat_mark (t s : ℕ) (g : ℕ → ℕ) (F : Statistic) :
    stat t s (mark g F) = ∑ a ∈ Icc 1 t, if a+1 ≤ s then
      ordinary a * g (a+1) * stat (t-a) (s-a-1) F else 0 := by
  by_cases hs : s ≤ t
  · have he : stat t s (mark g F) = 0 := by
      rcases hs.eq_or_lt with rfl|hlt
      · rw [stat_eq (k := 0) (Nat.add_zero s)]
        simp [raw, mark]
      · exact stat_eq_zero hlt _
    rw [he]
    symm
    refine sum_eq_zero fun a ha => ?_
    split
    · rw [stat_eq_zero (by omega : s-a-1 < t-a), mul_zero]
    · rfl
  · rw [stat_mark_pos (k := s-t-1) (by omega : t + (s-t-1) + 1 = s)]
    refine sum_congr rfl fun a ha => ?_
    have := (mem_Icc.mp ha).2
    rw [ite_eq_left (by omega), Nat.sub_sub]

theorem stat_add (t s : ℕ) (F G : Statistic) :
    stat t s (fun k l => F k l + G k l) = stat t s F + stat t s G := by
  unfold stat raw
  split <;> simp [sum_add_distrib, mul_add, add_div]

end FiniteMath.Boundary.Expansion.Marked
end
