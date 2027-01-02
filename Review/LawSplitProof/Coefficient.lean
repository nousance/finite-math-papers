module

public import Review.LawSplitProof.Growth
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! The coefficient of the exponential of a polynomial, and the limit of an
explicit sum over numbers of blocks. -/

@[expose] public section
noncomputable section
namespace JSS.Split

open Finset Filter Topology

variable {T : Type*} {l : Filter T} {k : ℕ}

/-- The sum over the numbers of blocks. -/
def blocks (k : ℕ) (c : Fin k → ℝ) : ℝ :=
  ∑ l ∈ Fintype.piFinset (fun _ : Fin k => range (k+1)),
    if ∑ j, (j.val+1) * l j = k then ∏ j, (c j)^(l j) / (l j).factorial else 0

theorem coefficient_eq (c : Fin k → ℝ) :
    ∑' i : ℕ, ((∑ j : Fin k, Polynomial.C (c j) * Polynomial.X^(j.val+1))^i).coeff k / (i.factorial : ℝ) =
      blocks k c := by
  have term (i : ℕ) : ((∑ j : Fin k, Polynomial.C (c j) * Polynomial.X^(j.val+1))^i).coeff k / (i.factorial : ℝ) =
      ∑ l ∈ Fintype.piFinset (fun _ : Fin k => range (k+1)),
        if ∑ j, l j = i then (if ∑ j, (j.val+1) * l j = k then ∏ j, (c j)^(l j) / (l j).factorial else 0) else 0 := by
    rw [sum_pow_eq_sum_piAntidiag,Polynomial.finsetSum_coeff,sum_div,← sum_filter]
    have each (l : Fin k → ℕ) (hl : ∑ j, l j = i) :
        ((Nat.multinomial univ l : Polynomial ℝ) *
          ∏ j, (Polynomial.C (c j) * Polynomial.X^(j.val+1))^(l j)).coeff k / (i.factorial : ℝ) =
        if ∑ j, (j.val+1) * l j = k then ∏ j, (c j)^(l j) / (l j).factorial else 0 := by
      have h1 : ∏ j, (Polynomial.C (c j) * Polynomial.X^(j.val+1))^(l j) =
          Polynomial.C (∏ j, (c j)^(l j)) * Polynomial.X^(∑ j, (j.val+1) * l j) := by
        simp_rw [mul_pow,prod_mul_distrib,← pow_mul,prod_pow_eq_pow_sum,← map_pow]
        rw [map_prod]
      rw [h1,← Polynomial.C_eq_natCast,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
      by_cases h : ∑ j, (j.val+1) * l j = k
      · rw [ite_eq_left h.symm,ite_eq_left h,mul_one,prod_div_distrib]
        have h2 : ((∏ j, (l j).factorial : ℕ) : ℝ) * (Nat.multinomial univ l : ℝ) = (i.factorial : ℝ) := by
          rw [← hl]
          exact_mod_cast Nat.multinomial_spec univ l
        rw [← h2]
        push_cast
        have h3 : (∏ j, ((l j).factorial : ℝ)) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => by positivity
        have h4 : (Nat.multinomial univ l : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.multinomial_pos univ l).ne'
        field_simp
      · rw [ite_eq_right (Ne.symm h),ite_eq_right h]
        simp
    symm
    apply sum_subset_zero_on_sdiff
    · intro l hl
      rw [mem_filter] at hl
      rw [mem_piAntidiag]
      exact ⟨hl.2,fun _ _ => mem_univ _⟩
    · intro l hl
      have hl := Finset.mem_sdiff.mp hl
      rw [mem_piAntidiag] at hl
      rw [each l hl.1.1]
      apply ite_eq_right
      intro h
      apply hl.2
      rw [mem_filter,Fintype.mem_piFinset]
      refine ⟨fun j => mem_range.mpr (Nat.lt_succ_of_le ?_),hl.1.1⟩
      rw [← h]
      exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
        (single_le_sum (f := fun j : Fin k => (j.val+1) * l j) (fun _ _ => Nat.zero_le _) (mem_univ j))
    · intro l hl
      rw [mem_filter] at hl
      exact (each l hl.2).symm
  simp_rw [term]
  rw [tsum_eq_sum (s := range (k+1))]
  · rw [sum_comm]
    unfold blocks
    apply sum_congr rfl
    intro l _
    rw [sum_ite_eq]
    split
    · rfl
    · rename_i h
      rw [mem_range] at h
      symm
      apply ite_eq_right
      intro hk
      apply h
      apply Nat.lt_succ_of_le
      refine le_trans ?_ hk.le
      exact sum_le_sum fun j _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · intro i hi
    apply sum_eq_zero
    intro l _
    split
    · rename_i h
      apply ite_eq_right
      intro hk
      apply hi
      rw [mem_range]
      apply Nat.lt_succ_of_le
      rw [← h]
      refine le_trans ?_ hk.le
      exact sum_le_sum fun j _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · rfl

theorem desc_ratio {m : T → ℕ} (hm : Tendsto m l atTop) (v : ℕ) :
    Tendsto (fun s => ((m s).descFactorial v : ℝ) / (m s : ℝ)^v) l (𝓝 1) := by
  induction v with
  | zero => simpa using tendsto_const_nhds
  | succ v ih =>
    have hr : Tendsto (fun s => 1 - (v:ℝ) / (m s : ℝ)) l (𝓝 1) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm
      simpa using (this.const_div_atTop (v:ℝ)).const_sub 1
    have h := hr.mul ih
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [hm.eventually_ge_atTop (v+1)] with s hs
    have h0 : (m s : ℝ) ≠ 0 := by
      have : 0 < m s := by omega
      exact_mod_cast this.ne'
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega),pow_succ]
    field_simp

/-- The sum over the numbers of blocks when all the scaled weights converge. -/
theorem blocks_tendsto {m : T → ℕ} (hm : Tendsto m l atTop) {q : T → ℝ} {W : T → ℕ → ℝ} {c : Fin k → ℝ}
    (h : ∀ j : Fin k, Tendsto (fun s => (m s : ℝ)^(j.val+2) * (q s)^(j.val+1) * W s (j.val+1)) l (𝓝 (c j))) :
    Tendsto (fun s => (q s)^k * ∑ l ∈ Fintype.piFinset (fun _ : Fin k => range (k+1)),
      if ∑ j, (j.val+1) * l j = k then
        ((m s).descFactorial (∑ j, (j.val+2) * l j) : ℝ) /
          (∏ j, (((j.val+2).factorial : ℝ) ^ l j * (l j).factorial)) * ∏ j, W s (j.val+1) ^ l j
      else 0) l (𝓝 (blocks k fun j => c j / (j.val+2).factorial)) := by
  simp_rw [mul_sum]
  apply tendsto_finsetSum
  intro l _
  split
  · rename_i hl
    have hlim := (desc_ratio hm (∑ j, (j.val+2) * l j)).mul
      (tendsto_finsetProd univ fun j _ => (((h j).div_const ((j.val+2).factorial : ℝ)).pow (l j)).div_const
        ((l j).factorial : ℝ))
    rw [one_mul] at hlim
    apply hlim.congr'
    filter_upwards [hm.eventually_ge_atTop 1] with s hs
    have h0 : (m s : ℝ) ≠ 0 := by
      have : 0 < m s := hs
      exact_mod_cast this.ne'
    have e : ∏ j : Fin k, (((m s : ℝ)^(j.val+2) * (q s)^(j.val+1) * W s (j.val+1)) / ((j.val+2).factorial : ℝ))^(l j) /
        ((l j).factorial : ℝ) = (m s : ℝ)^(∑ j, (j.val+2) * l j) * (q s)^k * (∏ j, W s (j.val+1) ^ l j) /
          (∏ j, (((j.val+2).factorial : ℝ) ^ l j * (l j).factorial)) := by
      have hq : (q s)^k = ∏ j, (q s)^((j.val+1) * l j) := by rw [prod_pow_eq_pow_sum,hl]
      rw [hq,← prod_pow_eq_pow_sum,← prod_mul_distrib,← prod_mul_distrib,← prod_div_distrib]
      apply prod_congr rfl
      intro j _
      rw [div_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,div_div]
    rw [e]
    field_simp
  · simpa using tendsto_const_nhds

end JSS.Split
