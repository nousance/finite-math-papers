module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Matching lower bound for the fixed-defect exponential base

It suffices to select one group of k zero rows or one group of k+1
identical rows. The two events need not be disjoint, so the final
bound uses their maximum. The alphabet map need not be injective.
-/

namespace JSS
open Finset Matrix
open scoped Classical
noncomputable section

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] {n k : ℕ}

/-- A prescribed set of rows can be deleted when each is zero or equal
to a surviving row. -/
theorem rank_delete_rows (M : Matrix (Fin n) (Fin n) F) (S : Finset (Fin n))
    (h : ∀ i ∈ S, M.row i = 0 ∨ ∃ j ∉ S, M.row i = M.row j) :
    M.rank + S.card ≤ n := by
  let b : {i : Fin n // i ∉ S} → Fin n → F := fun i => M.row i
  have hspan : Submodule.span F (Set.range M.row) ≤ Submodule.span F (Set.range b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ S
    · rcases h i hi with hz | ⟨j, hj, he⟩
      · rw [hz]
        exact Submodule.zero_mem _
      · rw [he]
        exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  rw [← finrank_span_range_row]
  have hc : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
    rw [Fintype.card_subtype_compl (fun i => i ∈ S), Fintype.card_fin, Fintype.card_coe]
  have hdim := (Submodule.finrank_mono hspan).trans (finrank_range_le_card b)
  have hs : S.card ≤ n := by simpa using S.card_le_univ
  omega

private theorem lower_row_sum (w : ι → ℝ) (hsum : ∑ i, w i = 1) (n : ℕ) :
    (∑ x : Fin n → ι, ∏ j, w (x j)) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => ι) (fun _ i => w i)]
  simp [hsum]

/-- Independent row tests on an arbitrary fixed subset. -/
private theorem lower_rows_mass (w : ι → ℝ) (hsum : ∑ i, w i = 1)
    (S : Finset (Fin n)) (E : (Fin n → ι) → Prop) :
    (∑ X : Matrix (Fin n) (Fin n) ι,
      if ∀ i ∈ S, E (X i) then ∏ i, ∏ j, w (X i j) else 0) =
       (∑ y : Fin n → ι, if E y then ∏ j, w (y j) else 0) ^ S.card := by
  let f : Fin n → (Fin n → ι) → ℝ :=
    fun i y => if i ∈ S → E y then ∏ j, w (y j) else 0
  let t : ℝ := ∑ y : Fin n → ι, if E y then ∏ j, w (y j) else 0
  have ht (i : Fin n) : (∑ y, f i y) = if i ∈ S then t else 1 := by
    by_cases hi : i ∈ S
    · simp [f, hi, t]
    · simp [f, hi, lower_row_sum w hsum n]
  calc
    _ = ∑ X : Fin n → Fin n → ι, ∏ i, f i (X i) := by
      refine (Fintype.sum_equiv Matrix.of _ _ ?_).symm
      intro X
      simp [f, prod_ite_zero]
      rfl
    _ = ∏ i, ∑ y, f i y := (Fintype.prod_sum (κ := fun _ : Fin n => Fin n → ι) f).symm
    _ = t ^ S.card := by
      simp_rw [ht]
      rw [Fintype.prod_ite_mem S (fun _ => t), prod_const]

/-- The probability of requiring zeros on all positions of the selected rows. -/
theorem product_zero_rows (a : ι → F) (w : ι → ℝ) (hsum : ∑ i, w i = 1)
    (S : Finset (Fin n)) :
    (∑ X : Matrix (Fin n) (Fin n) ι,
      if ∀ i ∈ S, ∀ j, a (X i j) = 0 then ∏ i, ∏ j, w (X i j) else 0) =
      ((∑ u, if a u = 0 then w u else 0)^S.card)^n := by
  refine Eq.trans ?_ ((lower_rows_mass w hsum S (fun y => ∀ j, a (y j) = 0)).trans ?_)
  · apply sum_congr rfl
    intro X _
    by_cases he : ∀ i ∈ S, ∀ j, a (X i j) = 0
    · rw [ite_eq_left he, ite_eq_left he]
    · rw [ite_eq_right he, ite_eq_right he]
  have hz : (∑ y : Fin n → ι, if ∀ j, a (y j) = 0 then ∏ j, w (y j) else 0) =
      (∑ u, if a u = 0 then w u else 0)^n := by
    have h := Fintype.prod_sum (κ := fun _ : Fin n => ι)
      (fun _ i => if a i = 0 then w i else 0)
    simpa [prod_ite_zero] using h.symm
  refine Eq.trans ?_ ((congrArg (fun z : ℝ => z ^ S.card) hz).trans ?_)
  · apply congrArg (fun z : ℝ => z ^ S.card)
    apply sum_congr rfl
    intro y _
    by_cases he : ∀ j, a (y j) = 0
    · rw [ite_eq_left he, ite_eq_left he]
    · rw [ite_eq_right he, ite_eq_right he]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n S.card]

/-- Independent identical-letter rows with their common word summed out. -/
theorem product_equal_rows (w : ι → ℝ) (hsum : ∑ i, w i = 1)
    (S : Finset (Fin n)) :
    (∑ y : Fin n → ι, ∑ X : Matrix (Fin n) (Fin n) ι,
      if ∀ i ∈ S, X i = y then ∏ i, ∏ j, w (X i j) else 0) =
      (∑ u, w u ^ S.card)^n := by
  have hrow (y : Fin n → ι) : (∑ X : Matrix (Fin n) (Fin n) ι,
      if ∀ i ∈ S, X i = y then ∏ i, ∏ j, w (X i j) else 0) =
       (∏ j, w (y j)) ^ S.card := by
    refine (lower_rows_mass w hsum S (fun x => x = y)).trans ?_
    apply congrArg (fun z : ℝ => z ^ S.card)
    rw [sum_eq_single y]
    · exact ite_eq_left rfl
    · exact fun _ _ hx => ite_eq_right hx
    · simp
  simp_rw [hrow, ← prod_pow]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => ι) (fun _ u => w u ^ S.card)]
  simp

theorem product_lower_zero (a : ι → F) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (k n : ℕ) (hkn : k ≤ n) :
    ((∑ i, if a i = 0 then w i else 0)^k)^n ≤
      ∑ X : Matrix (Fin n) (Fin n) ι,
        if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0 := by
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq
    (show k ≤ #(univ : Finset (Fin n)) by simpa using hkn)
  rw [← hs, ← product_zero_rows a w hsum S]
  apply sum_le_sum
  intro X _
  have hmass : 0 ≤ ∏ i, ∏ j, w (X i j) :=
    prod_nonneg fun _ _ => prod_nonneg fun _ _ => hw _
  split
  · rename_i hx
    have hr : (X.map a).rank + S.card ≤ n :=
      rank_delete_rows _ _ fun i hi => Or.inl (funext (hx i hi))
    rw [ite_eq_left hr]
  · split
    · exact hmass
    · exact le_rfl

theorem product_lower_collision (a : ι → F) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (k n : ℕ) (hkn : k < n) :
    (∑ i, w i^(k+1))^n ≤
      ∑ X : Matrix (Fin n) (Fin n) ι,
        if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0 := by
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq
    (show k ≤ #(univ : Finset (Fin n)) by simpa using hkn.le)
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < #(univ : Finset (Fin n)) by simpa [hs] using hkn)
  have he := product_equal_rows w hsum (insert j S)
  rw [card_insert_of_notMem hj, hs] at he
  rw [← he, sum_comm]
  apply sum_le_sum
  intro X _
  rw [sum_eq_single (X j)]
  · split
    · rename_i hx
      have hr : (X.map a).rank + k ≤ n := by
        rw [← hs]
        apply rank_delete_rows
        intro i hi
        right
        refine ⟨j, hj, ?_⟩
        have heq := hx i (mem_insert_of_mem hi)
        exact funext fun t => congrArg a (congrFun heq t)
      rw [ite_eq_left hr]
    · split
      · exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => hw _
      · exact le_rfl
  · intro y _ hy
    exact ite_eq_right fun hc => hy (hc j (mem_insert_self _ _)).symm
  · simp

/-- The lower bound uses only nonnegative normalized weights. -/
theorem product_lower_of_weights (a : ι → F) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (k n : ℕ) (hkn : k < n) :
    (max ((∑ i, if a i = 0 then w i else 0)^k) (∑ i, w i^(k+1))) ^ n ≤
      ∑ X : Matrix (Fin n) (Fin n) ι,
        if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0 := by
  rcases le_total ((∑ i, if a i = 0 then w i else 0)^k) (∑ i, w i^(k+1)) with h | h
  · rw [max_eq_right h]
    exact product_lower_collision a w hw hsum k n hkn
  · rw [max_eq_left h]
    exact product_lower_zero a w hw hsum k n hkn.le

/-- Interface for the injective, positive-weight alphabet used by the upper bound.
The preceding theorem already proves the estimate without injectivity. -/
theorem product_lower (a : ι → F) (_ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (k n : ℕ) (hkn : k < n) :
    (max ((∑ i, if a i = 0 then w i else 0)^k) (∑ i, w i^(k+1))) ^ n ≤
      ∑ X : Matrix (Fin n) (Fin n) ι,
        if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0 :=
  product_lower_of_weights a w (fun i => (hpos i).le) hsum k n hkn

end
end JSS
