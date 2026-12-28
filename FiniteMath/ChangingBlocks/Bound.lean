module

public import FiniteMath.ChangingBlocks.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The bound F(m, b)

From m to m+1 slots one smallest part grows by one. So F(m+1, b) is F(m, b) times the new
size m/(b-1)+1 of that part. The other facts about the bound follow by induction on m.
-/

open Finset
namespace ChangingBlocks

/-- The parts of m+1 are those of m with one part m/c replaced by m/c+1: products. -/
theorem prod_parts_succ (g : ℕ → ℕ) (m : ℕ) {c : ℕ} (hc : 0 < c) :
    (∏ j ∈ range c, g ((m+1+j)/c)) * g (m/c) = (∏ j ∈ range c, g ((m+j)/c)) * g (m/c+1) := by
  have h := Finset.prod_range_succ (fun j => g ((m+j)/c)) c
  rw [Finset.prod_range_succ', Nat.add_zero, Nat.add_div_right m hc] at h
  rw [← Nat.succ_eq_add_one (m/c), ← h]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [Nat.add_right_comm, Nat.add_assoc]

/-- The same for sums. -/
theorem sum_parts_succ (m : ℕ) {c : ℕ} (hc : 0 < c) :
    ∑ j ∈ range c, (m+1+j)/c = ∑ j ∈ range c, (m+j)/c + 1 := by
  have h := Finset.sum_range_succ (fun j => (m+j)/c) c
  rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_div_right m hc] at h
  have e : ∑ j ∈ range c, (m+1+j)/c = ∑ j ∈ range c, (m+(j+1))/c :=
    Finset.sum_congr rfl fun j _ => by rw [Nat.add_right_comm, Nat.add_assoc]
  omega

/-- The parts of m add up to m. -/
theorem sum_parts (m : ℕ) {c : ℕ} (hc : 0 < c) : ∑ j ∈ range c, (m+j)/c = m := by
  induction m with
  | zero =>
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Nat.zero_add]
    exact Nat.div_eq_of_lt (Finset.mem_range.mp hj)
  | succ m ih => rw [sum_parts_succ m hc, ih]

/-- One more slot multiplies the bound by the size of the part that grows. -/
theorem bound_succ (m : ℕ) {b : ℕ} (hb : 2 ≤ b) :
    bound (m+1) b = bound m b * (m/(b-1)+1) := by
  have h := prod_parts_succ Nat.factorial m (show 0 < b-1 by omega)
  rw [Nat.factorial_succ, ← Nat.mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h

/-- With fewer than b slots all parts are at most one. -/
theorem bound_small {m b : ℕ} (hb : 2 ≤ b) (hm : m ≤ b-1) : bound m b = 1 := by
  induction m with
  | zero =>
    refine Finset.prod_eq_one fun j hj => ?_
    rw [Nat.zero_add, Nat.div_eq_of_lt (Finset.mem_range.mp hj), Nat.factorial_zero]
  | succ m ih => rw [bound_succ m hb, ih (by omega), Nat.div_eq_of_lt (by omega)]

/-- With b slots there is one part of size two. -/
theorem bound_self {b : ℕ} (hb : 2 ≤ b) : bound b b = 2 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c+1 := ⟨b-1, by omega⟩
  rw [bound_succ c hb, bound_small hb (by omega), Nat.add_sub_cancel, Nat.div_self (by omega)]

/-- The numbers in the definition of the bound add up to m and differ by at most one,
and the bound is even. -/
theorem bound_parts (m b : ℕ) (hb : 2 ≤ b) (hm : b ≤ m) :
    ∑ j ∈ Finset.range (b-1), (m+j)/(b-1) = m ∧
    (∀ i < b-1, ∀ j < b-1, (m+i)/(b-1) ≤ (m+j)/(b-1) + 1) ∧
    2 ∣ bound m b := by
  have hc : 0 < b-1 := by omega
  refine ⟨sum_parts m hc, fun i hi j _ => ?_, ?_⟩
  · rw [← Nat.add_div_right _ hc]
    exact Nat.div_le_div_right (by omega)
  · induction m, hm using Nat.le_induction with
    | base => rw [bound_self hb]
    | succ m _ ih => exact bound_succ m hb ▸ ih.mul_right _

/-- The bound for pooled blocks through one slot is smaller exactly for 2b < m+2. -/
theorem bound_compare (m b : ℕ) (hb : 2 ≤ b) (hm : b ≤ m) :
    2^(m-b+1) ≤ bound m b ∧ (2^(m-b+1) < bound m b ↔ 2*b < m+2) := by
  have hc : 0 < b-1 := by omega
  induction m, hm using Nat.le_induction with
  | base => rw [bound_self hb]; simp; omega
  | succ m hm ih =>
    obtain ⟨le, lt⟩ := ih
    have two : 1 ≤ m/(b-1) := (Nat.one_le_div_iff hc).mpr (by omega)
    have three : 2 ≤ m/(b-1) ↔ 2*(b-1) ≤ m := Nat.le_div_iff_mul_le hc
    rw [bound_succ m hb, show m+1-b+1 = (m-b+1)+1 by omega, pow_succ]
    have pos : 0 < 2^(m-b+1) := by positivity
    refine ⟨Nat.mul_le_mul le (by omega), fun h => ?_, fun h => ?_⟩
    · by_contra no
      have e : m/(b-1) = 1 := by omega
      rw [e] at h
      have := lt.mp (by omega)
      omega
    · have : 2 ≤ m/(b-1) := three.mpr (by omega)
      calc 2^(m-b+1) * 2 < 2^(m-b+1) * (m/(b-1)+1) := Nat.mul_lt_mul_of_pos_left (by omega) pos
        _ ≤ _ := Nat.mul_le_mul_right _ le

end ChangingBlocks
