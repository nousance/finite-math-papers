module

public import Review.BlocksBudgetProof.Lists

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Random blocks serve every size early enough -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Budget
open Rates Fit Transfer Design

variable {ι : Type*} [Fintype ι] {b : ℕ}

/-- Exponential bound for few groups with one block. -/
theorem few_exp {w : Blk ι b → ℝ} (hw : weights w) (B : Blk ι b) {p : ℝ} (p0 : 0 < p)
    (hp : p ≤ w B) {N : ℕ} (hN : 1 ≤ N) :
    ∑ β : Fin N → Blk ι b with (times β B : ℝ) < N * (p/2), ∏ j, w (β j) ≤
      Real.exp (-(p^2 * N / 2)) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  let Z (β : Fin N → Blk ι b) : ℝ := (∑ j, -(if β j = B then (1:ℝ) else 0)) / N
  have t := LostSample.tail (fun B => (hw.1 B).le) hw.2 hN Z (fun i z x y => by
      simp only [Z]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      refine div_le_div_of_nonneg_right ?_ N0.le
      rw [Finset.sum_eq_single i]
      · simp only [Function.update_self]
        split_ifs <;> norm_num
      · intro j _ hj
        simp [Function.update_of_ne hj]
      · simp) (half_pos p0)
  have mean : ∑ β : Fin N → Blk ι b, LostSample.draws w β * Z β = -w B := by
    simp only [Z, mul_div_assoc', Finset.mul_sum]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [LostSample.draws_one hw.2 _ fun B' => -(if B' = B then (1:ℝ) else 0)]
    simp
    field_simp
  have Ze (β : Fin N → Blk ι b) : Z β = -(times β B : ℝ) / N := by
    simp only [Z, Finset.sum_neg_distrib, Finset.sum_boole, times]
  rw [mean] at t
  refine le_trans ?_ (t.trans (le_of_eq (by congr 1; ring)))
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun β hβ => ?_) fun β _ _ =>
    LostSample.draws_nonneg (fun B => (hw.1 B).le) β
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
  rw [Ze, lt_div_iff₀ N0]
  nlinarith

/-- The first K·i groups contain every block at least i times, for every i. -/
def served (K : ℕ) {k : ℕ} (β : Fin (K*k) → Blk ι b) : Prop :=
  ∀ B, ∀ i : Fin k, i.val+1 ≤ times (fun j : Fin (K*(i.val+1)) => β (Fin.castLE (Nat.mul_le_mul_left K i.2) j)) B

/-- With enough repeats K, for every length k of the list, this fails with probability at most
one quarter. -/
theorem served_likely {w : Blk ι b → ℝ} (hw : weights w) {p : ℝ} (p0 : 0 < p) (hp : ∀ B, p ≤ w B) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ,
      ∑ β : Fin (K*k) → Blk ι b with ¬ served K β, ∏ j, w (β j) ≤ 1/4 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (Fintype.card (Blk ι b) : ℝ) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := hM ▸ Nat.cast_nonneg _
  obtain ⟨K, hK⟩ := exists_nat_ge (2/p + 16*(M+1)/p^2)
  have a1 : 2/p ≤ K := le_trans (le_add_of_nonneg_right (by positivity)) hK
  have a2 : 16*(M+1)/p^2 ≤ K := le_trans (le_add_of_nonneg_left (by positivity)) hK
  have K0 : (0:ℝ) < K := lt_of_lt_of_le (by positivity) a1
  have K1 : 1 ≤ K := by exact_mod_cast K0
  rw [div_le_iff₀ p0] at a1
  rw [div_le_iff₀ (by positivity)] at a2
  have v0 {N : ℕ} (β : Fin N → Blk ι b) : 0 ≤ ∏ j, w (β j) := Finset.prod_nonneg fun j _ => (hw.1 _).le
  set x := Real.exp (-(p^2 * K / 2)) with hx
  have x0 : 0 < x := Real.exp_pos _
  have x1 : x * (8*(M+1)) ≤ 1 := by
    have e := Real.add_one_le_exp (p^2 * K / 2)
    have : x * Real.exp (p^2 * K / 2) = 1 := by rw [hx, ← Real.exp_add]; simp
    calc x * (8*(M+1)) ≤ x * Real.exp (p^2 * K / 2) := mul_le_mul_of_nonneg_left (by linarith) x0.le
      _ = 1 := this
  refine ⟨K, K1, fun k => ?_⟩
  -- one block and one length
  have single (B : Blk ι b) (i : Fin k) : ∑ β : Fin (K*k) → Blk ι b, (∏ j, w (β j)) *
      (if times (fun j : Fin (K*(i.val+1)) => β (Fin.castLE (Nat.mul_le_mul_left K i.2) j)) B < i.val+1
        then 1 else 0) ≤ x^(i.val+1) := by
    have s := sub_marginal (J := Fin (K*k)) (J' := Fin (K*(i.val+1))) hw.2
      (Fin.castLE_injective (Nat.mul_le_mul_left K i.2))
      fun z => if times z B < i.val+1 then (1:ℝ) else 0
    refine s.trans_le ?_
    have N1 : 1 ≤ K*(i.val+1) := Nat.mul_pos K1 (Nat.succ_pos _)
    have f := few_exp hw B p0 (hp B) N1
    have e : Real.exp (-(p^2 * ((K*(i.val+1) : ℕ):ℝ) / 2)) = x^(i.val+1) := by
      rw [hx, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [e] at f
    refine le_trans ?_ f
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => v0 z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have h1 : (times z B : ℝ) < (i.val+1 : ℕ) := by exact_mod_cast hz
    refine h1.trans_le ?_
    push_cast
    nlinarith [(Nat.cast_nonneg i.val : (0:ℝ) ≤ i.val)]
  have cover (β : Fin (K*k) → Blk ι b) : (if ¬ served K β then ∏ j, w (β j) else 0) ≤
      ∑ B, ∑ i : Fin k, (∏ j, w (β j)) *
        (if times (fun j : Fin (K*(i.val+1)) => β (Fin.castLE (Nat.mul_le_mul_left K i.2) j)) B < i.val+1
          then 1 else 0) := by
    have nn (B : Blk ι b) (i : Fin k) : 0 ≤ (∏ j, w (β j)) *
        (if times (fun j : Fin (K*(i.val+1)) => β (Fin.castLE (Nat.mul_le_mul_left K i.2) j)) B < i.val+1
          then (1:ℝ) else 0) := mul_nonneg (v0 β) (by split_ifs <;> norm_num)
    by_cases f : served K β
    · rw [if_neg (not_not.mpr f)]
      exact Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun i _ => nn B i
    · rw [if_pos f]
      unfold served at f
      push Not at f
      obtain ⟨B, i, hi⟩ := f
      refine le_trans ?_ (Finset.single_le_sum (fun B _ => Finset.sum_nonneg fun i _ => nn B i) (mem_univ B))
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => nn B i) (mem_univ i))
      rw [if_pos hi, mul_one]
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum fun β _ => cover β).trans ?_
  rw [Finset.sum_comm]
  have x2 : x ≤ 1/2 := by nlinarith
  have geo : ∑ i : Fin k, x^(i.val+1) ≤ 2*x := by
    rw [Fin.sum_univ_eq_sum_range (fun i => x^(i+1)) k]
    have : ∀ n, ∑ i ∈ range n, x^(i+1) ≤ 2*x - 2*(x^n*x) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have q0 : 0 ≤ x^(n+1) := by positivity
        have e1 : x^n*x = x^(n+1) := (pow_succ x n).symm
        rw [e1] at ih
        nlinarith
    have q0 : 0 ≤ x^k*x := by positivity
    linarith [this k]
  calc _ ≤ ∑ _B : Blk ι b, 2*x := by
        refine Finset.sum_le_sum fun B _ => ?_
        rw [Finset.sum_comm]
        exact (Finset.sum_le_sum fun i _ => single B i).trans geo
    _ = M * (2*x) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hM]
    _ ≤ 1/4 := by nlinarith

end Budget
end ChangingBlocks
