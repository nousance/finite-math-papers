module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! The explicit sum over the numbers of blocks of each size satisfies the
recurrence that removes the least index. -/

@[expose] public section
noncomputable section
namespace JSS.Proper.Count

open Finset
open scoped Classical

variable {U : Type} [Fintype U]

/-- One term of the sum. The block type `u` has `s u` indices and weight `x u`. -/
def term (s : U → ℕ) (x : U → ℝ) (m : ℕ) (c : U → ℕ) : ℝ :=
  (m.descFactorial (∑ u, s u * c u) : ℝ) * ∏ u, (x u / (s u).factorial) ^ c u / (c u).factorial

def coeffs (d : U → ℕ) (k : ℕ) : Finset (U → ℕ) :=
  (Fintype.piFinset fun _ => range (k+1)).filter (fun c => ∑ u, d u * c u = k)

def total (s d : U → ℕ) (x : U → ℝ) (m k : ℕ) : ℝ := ∑ c ∈ coeffs d k, term s x m c

variable {s d : U → ℕ} {x : U → ℝ} {m k : ℕ}

theorem mem_coeffs (hd : ∀ u, 1 ≤ d u) {c : U → ℕ} : c ∈ coeffs d k ↔ ∑ u, d u * c u = k := by
  unfold coeffs
  rw [mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun h => ⟨fun u => mem_range.mpr (Nat.lt_succ_of_le ?_), h⟩⟩
  calc
    c u ≤ d u * c u := Nat.le_mul_of_pos_left _ (hd u)
    _ ≤ ∑ v, d v * c v := single_le_sum (f := fun v => d v * c v) (fun _ _ => Nat.zero_le _) (mem_univ u)
    _ = k := h

theorem descFactorial_step (m v : ℕ) :
    ((m+1).descFactorial v : ℝ) = m.descFactorial v + v * m.descFactorial (v-1) := by
  have h : (m+1).descFactorial v = m.descFactorial v + v * m.descFactorial (v-1) := by
    cases v with
    | zero => simp
    | succ v =>
      rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Nat.add_sub_cancel]
      rcases le_or_gt v m with h | h
      · rw [← add_mul]
        congr 1
        omega
      · simp [Nat.descFactorial_of_lt h]
  exact_mod_cast h

private theorem sum_single (f : U → ℕ) (c : U → ℕ) (u : U) :
    ∑ v, f v * (c + Pi.single u 1 : U → ℕ) v = (∑ v, f v * c v) + f u := by
  simp [mul_add, sum_add_distrib, Pi.single_apply]

private theorem prod_single (y : U → ℝ) (c : U → ℕ) (u : U) :
    ∏ v, y v ^ ((c + Pi.single u 1 : U → ℕ) v) / (((c + Pi.single u 1 : U → ℕ) v).factorial : ℝ) =
      (∏ v, y v ^ c v / ((c v).factorial : ℝ)) * (y u / (c u + 1)) := by
  rw [← mul_prod_erase univ _ (mem_univ u), ← mul_prod_erase univ (fun v => y v ^ c v / ((c v).factorial : ℝ)) (mem_univ u)]
  have h : ∏ v ∈ univ.erase u, y v ^ ((c + Pi.single u 1 : U → ℕ) v) / (((c + Pi.single u 1 : U → ℕ) v).factorial : ℝ) =
      ∏ v ∈ univ.erase u, y v ^ c v / ((c v).factorial : ℝ) := by
    apply prod_congr rfl
    intro v hv
    simp [Pi.single_eq_of_ne (ne_of_mem_erase hv)]
  rw [h]
  have hc : (c + Pi.single u 1 : U → ℕ) u = c u + 1 := by simp
  rw [hc, Nat.factorial_succ, pow_succ]
  have : ((c u).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The terms with a marked index in a block of type `u`. -/
theorem marked (hs : ∀ u, 1 ≤ s u) (hd : ∀ u, 1 ≤ d u) (u : U) :
    ∑ c ∈ coeffs d k, ((s u * c u : ℕ) : ℝ) * (m.descFactorial ((∑ v, s v * c v) - 1) : ℝ) *
        ∏ v, (x v / (s v).factorial) ^ c v / (c v).factorial =
      if d u ≤ k then (m.choose (s u - 1) : ℝ) * x u * total s d x (m - (s u - 1)) (k - d u) else 0 := by
  let F (c : U → ℕ) : ℝ := ((s u * c u : ℕ) : ℝ) * (m.descFactorial ((∑ v, s v * c v) - 1) : ℝ) *
        ∏ v, (x v / (s v).factorial) ^ c v / (c v).factorial
  have hdrop : ∑ c ∈ coeffs d k, F c = ∑ c ∈ (coeffs d k).filter (fun c => c u ≠ 0), F c := by
    symm
    apply sum_filter_of_ne
    intro c _ hc hz
    exact hc (by simp [F, hz])
  change ∑ c ∈ coeffs d k, F c = _
  rw [hdrop]
  split
  · rename_i hk
    unfold total
    rw [mul_sum]
    apply sum_nbij' (fun c => c - Pi.single u 1) (fun c => c + Pi.single u 1)
    · intro c hc
      obtain ⟨hc,hcu⟩ := mem_filter.mp hc
      rw [mem_coeffs hd] at hc ⊢
      have e : c = (c - Pi.single u 1) + Pi.single u 1 := by
        funext v
        by_cases h : v = u
        · subst h; simp; omega
        · simp [Pi.single_eq_of_ne h]
      rw [e, sum_single] at hc
      omega
    · intro c hc
      rw [mem_filter, mem_coeffs hd, sum_single, (mem_coeffs hd).mp hc]
      exact ⟨by omega, by simp⟩
    · intro c hc
      have hcu := (mem_filter.mp hc).2
      funext v
      by_cases h : v = u
      · subst h; simp; omega
      · simp [Pi.single_eq_of_ne h]
    · intro c _
      funext v
      simp
    · intro c hc
      obtain ⟨_,hcu⟩ := mem_filter.mp hc
      obtain ⟨b,rfl⟩ : ∃ b : U → ℕ, c = b + Pi.single u 1 := by
        refine ⟨c - Pi.single u 1, ?_⟩
        funext v
        by_cases h : v = u
        · subst h; simp; omega
        · simp [Pi.single_eq_of_ne h]
      have hb : (b + Pi.single u 1 : U → ℕ) - Pi.single u 1 = b := by funext v; simp
      rw [hb]
      simp only [F, term]
      rw [sum_single, prod_single (fun v => x v / (s v).factorial)]
      have hv : (∑ v, s v * b v) + s u - 1 = (∑ v, s v * b v) + (s u - 1) := by
        have := hs u; omega
      have hsplit : (m.descFactorial ((∑ v, s v * b v) + (s u - 1)) : ℝ) =
          (m - (s u - 1)).descFactorial (∑ v, s v * b v) * ((s u - 1).factorial * m.choose (s u - 1)) := by
        rw [← Nat.descFactorial_mul_descFactorial (Nat.le_add_left (s u - 1) (∑ v, s v * b v)),
          Nat.add_sub_cancel, Nat.descFactorial_eq_factorial_mul_choose m (s u - 1)]
        push_cast
        ring
      have hf : ((s u).factorial : ℝ) = s u * (s u - 1).factorial := by
        rw [← Nat.mul_factorial_pred (by have := hs u; omega)]
        push_cast
        ring
      have hbu : (b + Pi.single u 1 : U → ℕ) u = b u + 1 := by simp
      rw [hv, hsplit, hbu]
      have h0 : (s u : ℝ) ≠ 0 := by have := hs u; positivity
      have h1 : ((s u - 1).factorial : ℝ) ≠ 0 := by positivity
      have h2 : ((b u : ℝ) + 1) ≠ 0 := by positivity
      simp only [hf]
      push_cast
      field_simp
  · rename_i hk
    apply sum_eq_zero
    intro c hc
    obtain ⟨hc,hcu⟩ := mem_filter.mp hc
    have h1 := (mem_coeffs hd).mp hc
    have h2 := single_le_sum (f := fun v => d v * c v) (fun _ _ => Nat.zero_le _) (mem_univ u)
    have h3 : d u ≤ d u * c u := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hcu)
    exact (hk (h3.trans (h2.trans h1.le))).elim

/-- Remove one index. It lies in no block or in a block of some type `u`, whose
other `s u - 1` indices are chosen among the remaining `m`. -/
theorem total_succ (hs : ∀ u, 1 ≤ s u) (hd : ∀ u, 1 ≤ d u) (m k : ℕ) :
    total s d x (m+1) k = total s d x m k + ∑ u, if d u ≤ k then
      (m.choose (s u - 1) : ℝ) * x u * total s d x (m - (s u - 1)) (k - d u) else 0 := by
  simp_rw [← marked (x := x) (m := m) (k := k) hs hd]
  rw [sum_comm]
  unfold total
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  unfold term
  rw [descFactorial_step, ← sum_mul, ← sum_mul, ← Nat.cast_sum]
  ring

theorem total_zero (hs : ∀ u, 1 ≤ s u) (hd : ∀ u, 1 ≤ d u) (k : ℕ) :
    total s d x 0 k = if k = 0 then 1 else 0 := by
  have hz (c : U → ℕ) : term s x 0 c = if c = 0 then 1 else 0 := by
    split
    · rename_i h; subst h; simp [term]
    · rename_i h
      obtain ⟨u,hu⟩ := Function.ne_iff.mp h
      have : 0 < ∑ v, s v * c v := by
        apply sum_pos' (fun _ _ => Nat.zero_le _) ⟨u, mem_univ _, ?_⟩
        exact Nat.mul_pos (hs u) (Nat.pos_of_ne_zero hu)
      simp [term, Nat.descFactorial_of_lt this]
  unfold total
  simp_rw [hz]
  rw [sum_ite_eq' (coeffs d k) 0 (fun _ => (1:ℝ))]
  simp only [mem_coeffs hd, Pi.zero_apply, mul_zero, sum_const_zero, eq_comm]

end JSS.Proper.Count
