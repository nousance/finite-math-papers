module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The number of sparse vectors and the entropy bound for partial binomial sums. -/

@[expose] public section
noncomputable section
namespace JSS.Counts

open Finset
open scoped Classical

theorem support_count {q : ℕ} [NeZero q] {n : ℕ} (S : Finset (Fin n)) :
    #{y : Fin n → ZMod q | ({i | y i ≠ 0} : Finset (Fin n)) = S} ≤ q^#S := by
  have hsub : ({y : Fin n → ZMod q | ({i | y i ≠ 0} : Finset (Fin n)) = S} : Finset (Fin n → ZMod q)) ⊆
      Fintype.piFinset (fun i => if i ∈ S then univ else {0}) := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro i
    split
    · exact mem_univ _
    · rename_i hi
      rw [mem_singleton]
      by_contra h0
      apply hi
      rw [← (mem_filter.mp hy).2]
      exact mem_filter.mpr ⟨mem_univ _,h0⟩
  refine (card_le_card hsub).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  have : ∀ i, #(if i ∈ S then (univ : Finset (ZMod q)) else {0}) = if i ∈ S then q else 1 := by
    intro i
    split <;> simp [ZMod.card]
  simp_rw [this]
  rw [prod_ite_mem,univ_inter,prod_const]

theorem sparse_first {q : ℕ} (hq : q.Prime) {s : ℝ} (n : ℕ) :
    (Nat.card {y : Fin n → ZMod q // y ≠ 0 ∧ (#{i | y i ≠ 0} : ℝ) ≤ s} : ℝ) ≤
      (q:ℝ)^s * ∑ i ∈ (range (n+1)).filter (fun i : ℕ => (i:ℝ) ≤ s), (n.choose i : ℝ) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq.one_le
  let A : Finset (Finset (Fin n)) := {S | (#S : ℝ) ≤ s}
  have h1 : Nat.card {y : Fin n → ZMod q // y ≠ 0 ∧ (#{i | y i ≠ 0} : ℝ) ≤ s} ≤ ∑ S ∈ A, q^#S := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    calc _ ≤ #{y : Fin n → ZMod q | ({i | y i ≠ 0} : Finset (Fin n)) ∈ A} := by
          apply card_le_card
          intro y hy
          exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.2⟩⟩
      _ = ∑ S ∈ A, #{y ∈ {y : Fin n → ZMod q | ({i | y i ≠ 0} : Finset (Fin n)) ∈ A} |
          ({i | y i ≠ 0} : Finset (Fin n)) = S} :=
          card_eq_sum_card_fiberwise (f := fun y : Fin n → ZMod q => ({i | y i ≠ 0} : Finset (Fin n)))
            fun y hy => (mem_filter.mp hy).2
      _ ≤ _ := sum_le_sum fun S _ => (card_le_card (filter_subset_filter _ (subset_univ _))).trans
          (support_count S)
  have h2 : ∑ S ∈ A, (q:ℝ)^#S ≤ ∑ S ∈ A, (q:ℝ)^s := by
    apply sum_le_sum
    intro S hS
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (mem_filter.mp hS).2
  have h3 : (#A : ℝ) = ∑ i ∈ (range (n+1)).filter (fun i : ℕ => (i:ℝ) ≤ s), (n.choose i : ℝ) := by
    have hmap : ∀ S ∈ A, #S ∈ (range (n+1)).filter (fun i : ℕ => (i:ℝ) ≤ s) := by
      intro S hS
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),(mem_filter.mp hS).2⟩
      simpa using card_le_univ S
    rw [card_eq_sum_card_fiberwise hmap]
    push_cast
    apply sum_congr rfl
    intro i hi
    have : ({S ∈ A | #S = i} : Finset (Finset (Fin n))) = powersetCard i univ := by
      ext S
      rw [mem_filter,mem_powersetCard]
      constructor
      · exact fun h => ⟨subset_univ _,h.2⟩
      · rintro ⟨_,h⟩
        exact ⟨mem_filter.mpr ⟨mem_univ _,by rw [h]; exact (mem_filter.mp hi).2⟩,h⟩
    rw [this,card_powersetCard,card_univ,Fintype.card_fin]
  calc _ ≤ ((∑ S ∈ A, q^#S : ℕ) : ℝ) := Nat.cast_le.mpr h1
    _ = ∑ S ∈ A, (q:ℝ)^#S := by push_cast; rfl
    _ ≤ _ := h2
    _ = _ := by rw [sum_const,nsmul_eq_mul,h3,mul_comm]

theorem partial_binomial {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ ≤ 1/2) (n : ℕ) :
    ∑ i ∈ (range (n+1)).filter (fun i : ℕ => (i:ℝ) ≤ τ * n), (n.choose i : ℝ) ≤
      Real.exp (n * (-τ * Real.log τ - (1-τ) * Real.log (1-τ))) := by
  have h1 : 0 < 1 - τ := by linarith
  set E := Real.exp (n * (-τ * Real.log τ - (1-τ) * Real.log (1-τ)))
  have hE : 0 < E := Real.exp_pos _
  have term (i : ℕ) (hin : i ≤ n) (hi : (i:ℝ) ≤ τ * n) : E⁻¹ ≤ τ^i * (1-τ)^(n-i) := by
    have e1 : τ^i * (1-τ)^(n-i) = Real.exp (i * Real.log τ + ((n:ℝ) - i) * Real.log (1-τ)) := by
      rw [Real.exp_add,Real.exp_natCast_mul,Real.exp_log hτ,← Nat.cast_sub hin,Real.exp_natCast_mul,Real.exp_log h1]
    rw [e1]
    simp only [E]
    rw [← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hlog : Real.log τ ≤ Real.log (1-τ) := Real.log_le_log hτ (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hlog)]
  have total : ∑ i ∈ (range (n+1)).filter (fun i : ℕ => (i:ℝ) ≤ τ * n), (n.choose i : ℝ) * E⁻¹ ≤ 1 := by
    calc _ ≤ ∑ i ∈ (range (n+1)).filter (fun i : ℕ => (i:ℝ) ≤ τ * n), τ^i * (1-τ)^(n-i) * n.choose i := by
          apply sum_le_sum
          intro i hi
          obtain ⟨h2,h3⟩ := mem_filter.mp hi
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (term i (Nat.lt_succ_iff.mp (mem_range.mp h2)) h3) (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ range (n+1), τ^i * (1-τ)^(n-i) * n.choose i :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity
      _ = (τ + (1-τ))^n := (add_pow _ _ _).symm
      _ = 1 := by rw [add_sub_cancel,one_pow]
  rw [← sum_mul] at total
  rwa [← div_eq_mul_inv,div_le_one hE] at total

theorem sparse_second {q : ℕ} (hq : q.Prime) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ ≤ 1/2) (n : ℕ) :
    (q:ℝ)^(τ * n) * ∑ i ∈ (range (n+1)).filter (fun i : ℕ => (i:ℝ) ≤ τ * n), (n.choose i : ℝ) ≤
        Real.exp (n * ((-τ * Real.log τ - (1-τ) * Real.log (1-τ)) + τ * Real.log q)) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  rw [mul_add,Real.exp_add,mul_comm]
  have : (q:ℝ)^(τ * n) = Real.exp (n * (τ * Real.log q)) := by
    rw [Real.rpow_def_of_pos hq0]; congr 1; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (partial_binomial hτ hτ2 n) (Real.exp_pos _).le

end JSS.Counts
