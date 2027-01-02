module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Every corank at once: common definitions, and the display (40)

The definitions repeat those of the statement files `LawEveryCorank`, `LawEveryError` and `LawEverySteps`. The
matrices are `m` by `n`. The rest of the file is about one row, about independent rows, and about the largest weight.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

/-- Equivalent events have the same indicator, for any two ways to decide them. -/
theorem ite_iff {p q : Prop} {d : Decidable p} {d' : Decidable q} (h : p ↔ q) (x : ℝ) :
    @ite ℝ p d x 0 = @ite ℝ q d' x 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right fun hq => hp (h.2 hq)]

/-- The probability that an `m` by `n` matrix of independent letters has rank at most `m - k`. -/
def tail (a : ι → F) (w : ι → ℝ) (m n k : ℕ) : ℝ :=
  ∑ X : Matrix (Fin m) (Fin n) ι, if (X.map a).rank + k ≤ m then ∏ i, ∏ j, w (X i j) else 0

/-- The probability that an `m` by `n` matrix of independent letters has rank exactly `m - k`. -/
def exactMass (a : ι → F) (w : ι → ℝ) (m n k : ℕ) : ℝ :=
  ∑ X : Matrix (Fin m) (Fin n) ι, if (X.map a).rank + k = m then ∏ i, ∏ j, w (X i j) else 0

/-- The probability of the letter zero. -/
def zeroMass (a : ι → F) (w : ι → ℝ) : ℝ := ∑ s, if a s = 0 then w s else 0

/-- The largest probability `p` of a letter. -/
def largest (w : ι → ℝ) : ℝ := ⨆ s, w s

/-- The number `M_k`. -/
def base (a : ι → F) (w : ι → ℝ) (k : ℕ) : ℝ := max (zeroMass a w ^ k) (∑ s, w s ^ (k + 1))

/-! ## The largest weight and the display (40) -/

theorem le_largest (w : ι → ℝ) (s : ι) : w s ≤ largest w := le_ciSup (Set.finite_range w).bddAbove s

theorem exists_largest [Nonempty ι] (w : ι → ℝ) : ∃ s, w s = largest w := exists_eq_ciSup_of_finite

theorem weight_lt_one [Nontrivial ι] (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (s : ι) : w s < 1 := by
  obtain ⟨t, ht⟩ := exists_ne s
  have h2 : w s + w t ≤ ∑ l, w l :=
    add_le_sum (fun l _ => (hw l).le) (mem_univ s) (mem_univ t) ht.symm
  linarith [hw t]

theorem largest_pos [Nonempty ι] (w : ι → ℝ) (hw : ∀ s, 0 < w s) : 0 < largest w := by
  obtain ⟨s, h⟩ := exists_largest w
  exact h ▸ hw s

theorem largest_lt_one [Nontrivial ι] (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) : largest w < 1 := by
  obtain ⟨s, h⟩ := exists_largest w
  exact h ▸ weight_lt_one w hw hs s

theorem zeroMass_nonneg (a : ι → F) (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) : 0 ≤ zeroMass a w :=
  sum_nonneg fun s _ => by split_ifs <;> simp [hw s]

theorem zeroMass_le (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) :
    zeroMass a w ≤ largest w := by
  unfold zeroMass
  by_cases h : ∃ s, a s = 0
  · obtain ⟨s, h⟩ := h
    rw [Fintype.sum_eq_single s fun t ht => ite_eq_right fun h' => ht (ha (h'.trans h.symm)), ite_eq_left h]
    exact le_largest w s
  · rw [Fintype.sum_eq_zero _ fun s => ite_eq_right fun h' => h ⟨s, h'⟩]
    exact Real.iSup_nonneg hw

/-- The sums of powers lose a factor `p` with every step. -/
theorem collision_add_le (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) (d i : ℕ) :
    ∑ s, w s ^ (d + i) ≤ largest w ^ i * ∑ s, w s ^ d := by
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [pow_add, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw s) (le_largest w s) i) (pow_nonneg (hw s) d)

theorem collision_pos [Nonempty ι] (w : ι → ℝ) (hw : ∀ s, 0 < w s) (d : ℕ) : 0 < ∑ s, w s ^ d :=
  sum_pos (fun s _ => pow_pos (hw s) _) univ_nonempty

/-- The display (40). -/
theorem base_bounds [Nonempty ι] (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (d : ℕ) : largest w ^ (d + 1) ≤ base a w d ∧ base a w d ≤ largest w ^ d := by
  constructor
  · obtain ⟨s, hs'⟩ := exists_largest w
    rw [← hs']
    exact (single_le_sum (f := fun s => w s ^ (d + 1)) (fun s _ => pow_nonneg (hw s).le _)
      (mem_univ s)).trans (le_max_right _ _)
  · refine max_le (pow_le_pow_left₀ (zeroMass_nonneg a w fun s => (hw s).le)
      (zeroMass_le a ha w fun s => (hw s).le) d) ?_
    have h := collision_add_le w (fun s => (hw s).le) 1 d
    simpa [add_comm d 1, hs] using h

theorem base_pos [Nonempty ι] (a : ι → F) (w : ι → ℝ) (hw : ∀ s, 0 < w s) (k : ℕ) : 0 < base a w k :=
  lt_max_of_lt_right (collision_pos w hw _)

theorem base_lt_one [Nontrivial ι] (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (k : ℕ) (hk : 1 ≤ k) : base a w k < 1 :=
  (base_bounds a ha w hw hs k).2.trans_lt (pow_lt_one₀ (largest_pos w hw).le (largest_lt_one w hw hs) (by omega))

/-! ## One row -/

section Row
variable {J : Type} [Fintype J] [DecidableEq J]

/-- The probability of an event for a word of independent letters. -/
def rowMass (w : ι → ℝ) (E : (J → ι) → Prop) : ℝ := ∑ y : J → ι, if E y then ∏ j, w (y j) else 0

theorem rowMass_nonneg (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) (E : (J → ι) → Prop) : 0 ≤ rowMass w E :=
  sum_nonneg fun y _ => by split_ifs; exacts [prod_nonneg fun _ _ => hw _, le_rfl]

theorem rowMass_mono (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) {E E' : (J → ι) → Prop} (h : ∀ y, E y → E' y) :
    rowMass w E ≤ rowMass w E' := by
  refine sum_le_sum fun y _ => ?_
  by_cases h1 : E y
  · rw [ite_eq_left h1, ite_eq_left (h y h1)]
  · rw [ite_eq_right h1]
    split_ifs
    exacts [prod_nonneg fun _ _ => hw _, le_rfl]

theorem rowMass_true (w : ι → ℝ) (hs : ∑ s, w s = 1) : rowMass w (fun _ : J → ι => True) = 1 := by
  unfold rowMass
  simp only [ite_true]
  rw [← Fintype.prod_sum (κ := fun _ : J => ι) (fun _ s => w s)]
  simp [hs]

theorem rowMass_le_one (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1) (E : (J → ι) → Prop) :
    rowMass w E ≤ 1 := (rowMass_mono w hw fun _ _ => trivial).trans_eq (rowMass_true w hs)

/-- All letters of the row are zero. -/
theorem rowMass_zero (a : ι → F) (w : ι → ℝ) :
    rowMass w (fun y : J → ι => ∀ j, a (y j) = 0) = zeroMass a w ^ Fintype.card J := by
  have h := Fintype.prod_sum (κ := fun _ : J => ι) (fun _ s => if a s = 0 then w s else 0)
  simp only [prod_const, card_univ, prod_ite_zero, mem_univ, true_imp_iff] at h
  unfold rowMass zeroMass
  rw [h]
  exact Fintype.sum_congr _ _ fun y => ite_iff Iff.rfl _

/-- One prescribed row. -/
theorem rowMass_eq (w : ι → ℝ) (y : J → ι) : rowMass w (fun x => x = y) = ∏ j, w (y j) := by
  refine (Fintype.sum_eq_single y fun x hx => ite_eq_right hx).trans (ite_eq_left rfl)

end Row

/-! ## Independent rows -/

section Rows
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The probability of an event for a matrix of independent letters. -/
def mass (w : ι → ℝ) (E : Matrix I J ι → Prop) : ℝ :=
  ∑ X : Matrix I J ι, if E X then ∏ i, ∏ j, w (X i j) else 0

theorem mass_nonneg (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) (E : Matrix I J ι → Prop) : 0 ≤ mass w E :=
  sum_nonneg fun X _ => by
    split_ifs; exacts [prod_nonneg fun _ _ => prod_nonneg fun _ _ => hw _, le_rfl]

theorem mass_mono (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) {E E' : Matrix I J ι → Prop} (h : ∀ X, E X → E' X) :
    mass w E ≤ mass w E' := by
  refine sum_le_sum fun X _ => ?_
  by_cases h1 : E X
  · rw [ite_eq_left h1, ite_eq_left (h X h1)]
  · rw [ite_eq_right h1]
    split_ifs
    exacts [prod_nonneg fun _ _ => prod_nonneg fun _ _ => hw _, le_rfl]

/-- Conditions on single rows are independent. -/
theorem mass_rows (w : ι → ℝ) (E : I → (J → ι) → Prop) :
    mass w (fun X : Matrix I J ι => ∀ i, E i (X i)) = ∏ i, rowMass w (E i) := by
  unfold rowMass
  rw [Fintype.prod_sum (κ := fun _ : I => J → ι)]
  unfold mass
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun X => ?_
  rw [prod_ite_zero]
  simp only [mem_univ, true_imp_iff, Equiv.refl_apply]
  exact ite_iff Iff.rfl _

/-- The same condition on the rows of a set `S`, and none on the others. -/
theorem mass_rows_set (w : ι → ℝ) (hs : ∑ s, w s = 1) (S : Finset I) (E : (J → ι) → Prop) :
    mass w (fun X : Matrix I J ι => ∀ i ∈ S, E (X i)) = rowMass w E ^ S.card := by
  rw [mass_rows w fun i y => i ∈ S → E y, ← prod_const, ← Fintype.prod_ite_mem S fun _ => rowMass w E]
  refine Fintype.prod_congr _ _ fun i => ?_
  by_cases h : i ∈ S
  · simp only [h, true_imp_iff, ite_true]
  · simp only [h, false_imp_iff, ite_false]
    exact rowMass_true w hs

theorem mass_true (w : ι → ℝ) (hs : ∑ s, w s = 1) : mass w (fun _ : Matrix I J ι => True) = 1 := by
  have h := mass_rows (I := I) (J := J) w fun _ _ => True
  simpa only [implies_true, rowMass_true w hs, prod_const_one] using h

/-- The rows of `S` are zero. -/
theorem mass_zero_rows (a : ι → F) (w : ι → ℝ) (hs : ∑ s, w s = 1) (S : Finset I) :
    mass w (fun X : Matrix I J ι => ∀ i ∈ S, ∀ j, a (X i j) = 0) =
      (zeroMass a w ^ S.card) ^ Fintype.card J := by
  rw [mass_rows_set w hs S fun y => ∀ j, a (y j) = 0, rowMass_zero, ← pow_mul, ← pow_mul, mul_comm]

/-- The rows of a nonempty set `S` are equal words. -/
theorem mass_equal_rows (w : ι → ℝ) (hs : ∑ s, w s = 1) (S : Finset I) (i₀ : I) (hi : i₀ ∈ S) :
    mass w (fun X : Matrix I J ι => ∀ i ∈ S, X i = X i₀) = (∑ s, w s ^ S.card) ^ Fintype.card J := by
  have h1 : mass w (fun X : Matrix I J ι => ∀ i ∈ S, X i = X i₀) =
      ∑ y : J → ι, mass w (fun X : Matrix I J ι => ∀ i ∈ S, X i = y) := by
    unfold mass
    rw [sum_comm]
    refine Fintype.sum_congr _ _ fun X => ?_
    symm
    refine (Fintype.sum_eq_single (X i₀) fun y hy => ?_).trans (ite_iff Iff.rfl _)
    exact ite_eq_right fun h : ∀ i ∈ S, X i = y => hy (h i₀ hi).symm
  have h2 := Fintype.prod_sum (κ := fun _ : J => ι) (fun _ s => w s ^ S.card)
  rw [h1]
  simp only [prod_const, card_univ] at h2
  rw [h2]
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [mass_rows_set w hs S fun x => x = y, rowMass_eq, prod_pow]

end Rows

/-- A set of rows costs its size in the rank if each of its rows is zero or equal to a row outside the set. -/
theorem rank_add_card_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) F) (S : Finset (Fin m))
    (h : ∀ i ∈ S, M.row i = 0 ∨ ∃ j ∉ S, M.row i = M.row j) : M.rank + S.card ≤ m := by
  let b : {i : Fin m // i ∉ S} → Fin n → F := fun i => M.row i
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
  have hc : Fintype.card {i : Fin m // i ∉ S} = m - S.card := by
    rw [Fintype.card_subtype_compl (fun i => i ∈ S), Fintype.card_fin, Fintype.card_coe]
  have hdim := (Submodule.finrank_mono hspan).trans (finrank_range_le_card b)
  have hs : S.card ≤ m := by simpa using S.card_le_univ
  omega

omit [Fintype ι] in
/-- Rank at most `m - k` if `k` rows are zero. -/
theorem rank_of_zero_rows (a : ι → F) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ι) (S : Finset (Fin m))
    (h : ∀ i ∈ S, ∀ j, a (X i j) = 0) : (X.map a).rank + S.card ≤ m :=
  rank_add_card_le _ _ fun i hi => Or.inl (funext (h i hi))

omit [Fintype ι] in
/-- Rank at most `m - k` if `k + 1` rows are equal. -/
theorem rank_of_equal_rows (a : ι → F) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ι) (S : Finset (Fin m)) (i₀ : Fin m)
    (hi : i₀ ∈ S) (h : ∀ i ∈ S, X i = X i₀) : (X.map a).rank + S.card ≤ m + 1 := by
  have h1 := rank_add_card_le (X.map a) (S.erase i₀) fun i hi' => Or.inr ⟨i₀, notMem_erase _ _, funext fun j =>
    congrArg a (congrFun (h i (mem_of_mem_erase hi')) j)⟩
  have h2 := card_erase_add_one hi
  omega

theorem tail_eq_mass (a : ι → F) (w : ι → ℝ) (m n k : ℕ) :
    tail a w m n k = mass w fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank + k ≤ m :=
  Fintype.sum_congr _ _ fun _ => ite_iff Iff.rfl _

theorem exactMass_eq_mass (a : ι → F) (w : ι → ℝ) (m n k : ℕ) :
    exactMass a w m n k = mass w fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank + k = m :=
  Fintype.sum_congr _ _ fun _ => ite_iff Iff.rfl _

end FiniteMath.LawEvery
