module

public import FiniteMath.FiniteLaw.JSSMultiplicityLabels
public import FiniteMath.FiniteLaw.JSSMultiplicityPatterns
public import FiniteMath.FiniteLaw.JSSMassMoments
public import FiniteMath.FiniteLaw.JSSSparseRows

@[expose] public section

/-!
# Opposite-orientation intersections

A row event depends only on its bounded set of supporting rows. The
opposite column event, restricted to the other rows, is independent of it.
Keeping these exterior rows gives a product bound without making any
assumption about the common rectangle or the scalar patterns on it.
-/

namespace JSS.Multiplicity

open Finset Matrix
open scoped Classical
noncomputable section

section ProductPartition

variable {Ω I : Type} [Fintype Ω] [Fintype I]

theorem eventMass_mono_of_nonneg {v : Ω → ℝ} (hv : ∀ x, 0 ≤ v x)
    {A B : Ω → Prop} (hAB : ∀ x, A x → B x) : eventMass v A ≤ eventMass v B := by
  unfold eventMass
  apply sum_le_sum
  intro x _
  by_cases hA : A x
  · simp [hA, hAB x hA]
  · simp only [hA, ite_false]
    exact ite_nonneg (hv x) le_rfl

/-- Independence of two disjoint sets of coordinates, directly as a finite
weighted sum. No positivity or normalization is needed for this identity. -/
theorem partition_event_mass (v : Ω → ℝ) (p : I → Prop) [DecidablePred p]
    (A : ({i // p i} → Ω) → Prop) (B : ({i // ¬p i} → Ω) → Prop) :
    eventMass (JSS.maskMass v) (fun x : I → Ω =>
      A (fun i : {i // p i} => x i) ∧ B (fun i : {i // ¬p i} => x i)) =
      eventMass (JSS.maskMass v) A * eventMass (JSS.maskMass v) B := by
  let H : ({i // p i} → Ω) × ({i // ¬p i} → Ω) → ℝ := fun z =>
    if A z.1 ∧ B z.2 then JSS.maskMass v z.1 * JSS.maskMass v z.2 else 0
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => Ω)
  have hH : (∑ z, H z) =
      eventMass (JSS.maskMass v) A * eventMass (JSS.maskMass v) B := by
    rw [Fintype.sum_prod_type]
    unfold eventMass
    rw [Fintype.sum_mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    by_cases hA : A x <;> by_cases hB : B y <;> simp [H, hA, hB]
  rw [← hH, ← e.sum_comp H]
  unfold eventMass
  apply sum_congr rfl
  intro x _
  have hm : JSS.maskMass v (e x).1 * JSS.maskMass v (e x).2 = JSS.maskMass v x :=
    Fintype.prod_subtype_mul_prod_subtype p (fun i => v (x i))
  simp only [H, hm]
  simp [e, Equiv.piEquivPiSubtypeProd]

/-- Marginalizing unused coordinates preserves a normalized product law. -/
theorem restriction_event_mass (v : Ω → ℝ) (hv : ∑ x, v x = 1)
    (p : I → Prop) [DecidablePred p] (A : ({i // p i} → Ω) → Prop) :
    eventMass (JSS.maskMass v) (fun x : I → Ω => A (fun i => x i)) =
      eventMass (JSS.maskMass v) A := by
  have h := partition_event_mass v p A (fun _ => True)
  have ht : eventMass (JSS.maskMass v) (fun _ : {i // ¬p i} → Ω => True) = 1 := by
    simpa [eventMass] using (JSS.maskMass_sum (J := {i // ¬p i}) hv)
  simpa [ht] using h

/-- Retain only the tests outside the support of A. This is the exterior
strip bound used for row/column intersections. -/
theorem supported_intersection_le (v : Ω → ℝ) (hv0 : ∀ x, 0 ≤ v x)
    (hv : ∑ x, v x = 1) (p : I → Prop) [DecidablePred p]
    (A : ({i // p i} → Ω) → Prop) (B : Ω → Prop) :
    eventMass (JSS.maskMass v) (fun x : I → Ω =>
      A (fun i : {i // p i} => x i) ∧ ∀ i, B (x i)) ≤
      eventMass (JSS.maskMass v) (fun x : I → Ω => A (fun i => x i)) *
        eventMass v B ^ Fintype.card {i // ¬p i} := by
  calc
    _ ≤ eventMass (JSS.maskMass v) (fun x : I → Ω =>
        A (fun i : {i // p i} => x i) ∧ ∀ i : {i // ¬p i}, B (x i)) :=
      eventMass_mono_of_nonneg (JSS.maskMass_nonneg hv0)
        (fun _ hx => ⟨hx.1, fun i => hx.2 i⟩)
    _ = eventMass (JSS.maskMass v) A *
        eventMass (JSS.maskMass v) (fun x : {i // ¬p i} → Ω => ∀ i, B (x i)) :=
      partition_event_mass v p A (fun x => ∀ i, B (x i))
    _ = _ := by
      rw [restriction_event_mass v hv p A]
      congr 1
      convert independent_event_mass (J := {i // ¬p i}) v B using 1
      congr 1
      exact Subsingleton.elim _ _

end ProductPartition

section MatrixSupport

variable {F : Type*} [Field F] {G : Finset F} {n k : ℕ}

theorem rowSpace_congr_on_support (L : RowLabel G n k) (x y : Fin n → F)
    (h : ∀ i ∈ rowSupport L, x i = y i) :
    x ∈ rowSpace L ↔ y ∈ rowSpace L := by
  cases L with
  | inl Z =>
    change (∀ i ∈ Z.val, x i = 0) ↔ ∀ i ∈ Z.val, y i = 0
    constructor <;> intro hx i hi
    · rw [← h i hi]; exact hx i hi
    · rw [h i hi]; exact hx i hi
  | inr P =>
    change (∀ i ∈ P.1.val, x i = propMultiplier P i * x (anchor P.1)) ↔
      ∀ i ∈ P.1.val, y i = propMultiplier P i * y (anchor P.1)
    have hr := h (anchor P.1) (anchor_mem P.1)
    constructor <;> intro hx i hi
    · rw [← h i hi, ← hr]; exact hx i hi
    · rw [h i hi, hr]; exact hx i hi

theorem rowEvent_congr_on_support (L : RowLabel G n k)
    (X Y : Matrix (Fin n) (Fin n) F)
    (h : ∀ i ∈ rowSupport L, ∀ j, X i j = Y i j) :
    rowEvent L X ↔ rowEvent L Y := by
  unfold rowEvent
  exact forall_congr' fun j => rowSpace_congr_on_support L (X.col j) (Y.col j)
    (fun i hi => h i hi j)

def supportCompletion (L : RowLabel G n k) (Y : rowSupport L → Fin n → F) :
    Matrix (Fin n) (Fin n) F := fun i j =>
  if hi : i ∈ rowSupport L then Y ⟨i, hi⟩ j else 0

theorem rowEvent_supportCompletion (L : RowLabel G n k)
    (X : Matrix (Fin n) (Fin n) F) :
    rowEvent L (supportCompletion L (fun i j => X i j)) ↔ rowEvent L X := by
  apply rowEvent_congr_on_support
  intro i hi j
  simp [supportCompletion, hi]

variable {ι : Type} [Fintype ι]

def columnMass (w : ι → ℝ) (a : ι → F) (L : RowLabel G n k) : ℝ :=
  eventMass (JSS.maskMass w) (fun x : Fin n → ι => (fun i => a (x i)) ∈ rowSpace L)

theorem columnMass_nonneg (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a : ι → F) (L : RowLabel G n k) : 0 ≤ columnMass w a L :=
  eventMass_nonneg (JSS.maskMass_nonneg hw) _

theorem rowEvent_mass (w : ι → ℝ) (a : ι → F) (L : RowLabel G n k) :
    eventMass (JSS.Sparse.weight w) (fun X : Matrix (Fin n) (Fin n) ι =>
      rowEvent L (X.map a)) = columnMass w a L ^ n := by
  exact JSS.Sparse.mass_columns (w := w) (n := n)
    (fun x : Fin n → ι => (fun i => a (x i)) ∈ rowSpace L)

theorem matrix_rows_event_mass (w : ι → ℝ)
    (E : Matrix (Fin n) (Fin n) ι → Prop) :
    eventMass (JSS.Sparse.weight w) E =
      eventMass (JSS.maskMass (JSS.maskMass w))
        (fun X : Fin n → Fin n → ι => E (Matrix.of X)) := by
  exact (Matrix.of.sum_comp (fun X => if E X then JSS.Sparse.weight w X else 0)).symm

/-- Opposite orientations have at most the product of the first full event
and the second event on the exterior rows. This includes mixed mechanisms
and every pair of compatible or conflicting multiplier patterns. -/
theorem opposite_intersection_le (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (a : ι → F) (L K : RowLabel G n k) :
    eventMass (JSS.Sparse.weight w) (fun X : Matrix (Fin n) (Fin n) ι =>
      rowEvent L (X.map a) ∧ rowEvent K (X.map a)ᵀ) ≤
      columnMass w a L ^ n * columnMass w a K ^ (n - (rowSupport L).card) := by
  let A : (rowSupport L → Fin n → ι) → Prop := fun Y =>
    rowEvent L (supportCompletion L (fun i j => a (Y i j)))
  let B : (Fin n → ι) → Prop := fun z => (fun i => a (z i)) ∈ rowSpace K
  have hA (X : Fin n → Fin n → ι) :
      A (fun i => X i) ↔ rowEvent L ((Matrix.of X).map a) :=
    rowEvent_supportCompletion L ((Matrix.of X).map a)
  have hB (X : Fin n → Fin n → ι) :
      (∀ i, B (X i)) ↔ rowEvent K ((Matrix.of X).map a)ᵀ := Iff.rfl
  have h := supported_intersection_le (JSS.maskMass w) (JSS.maskMass_nonneg hw0)
    (JSS.maskMass_sum hw1) (fun i => i ∈ rowSupport L) A B
  have hc : Fintype.card {i : Fin n // i ∉ rowSupport L} = n - (rowSupport L).card := by
    rw [Fintype.card_subtype_compl]
    simp
  simp only [hA, hB, hc] at h
  rw [matrix_rows_event_mass, ← rowEvent_mass w a L, matrix_rows_event_mass]
  convert h using 1 <;> congr 2 <;> exact Subsingleton.elim _ _

/-- A common exponential base controls all opposite-orientation pairs, with
one constant depending only on k and the base. -/
theorem opposite_intersection_base_le (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (a : ι → F) (L K : RowLabel G n k)
    {M : ℝ} (hM0 : 0 < M) (hM1 : M ≤ 1) (hn : k + 1 ≤ n)
    (hL : columnMass w a L ≤ M) (hK : columnMass w a K ≤ M) :
    eventMass (JSS.Sparse.weight w) (fun X : Matrix (Fin n) (Fin n) ι =>
      rowEvent L (X.map a) ∧ rowEvent K (X.map a)ᵀ) ≤
      (M ^ (2 * (k + 1)))⁻¹ * (M ^ 2) ^ n := by
  have hmassL := columnMass_nonneg w hw0 a L
  have hmassK := columnMass_nonneg w hw0 a K
  have hsupport := rowSupport_card_le L
  have he : 2 * (n - (k + 1)) ≤ n + (n - (rowSupport L).card) := by omega
  have hproduct : M ^ (2 * (n - (k + 1))) * M ^ (2 * (k + 1)) = (M ^ 2) ^ n := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  calc
    _ ≤ columnMass w a L ^ n * columnMass w a K ^ (n - (rowSupport L).card) :=
      opposite_intersection_le w hw0 hw1 a L K
    _ ≤ M ^ n * M ^ (n - (rowSupport L).card) :=
      mul_le_mul (pow_le_pow_left₀ hmassL hL n)
        (pow_le_pow_left₀ hmassK hK _) (pow_nonneg hmassK _) (pow_nonneg hM0.le _)
    _ = M ^ (n + (n - (rowSupport L).card)) := (pow_add _ _ _).symm
    _ ≤ M ^ (2 * (n - (k + 1))) := pow_le_pow_of_le_one hM0.le hM1 he
    _ = (M ^ 2) ^ n / M ^ (2 * (k + 1)) :=
      (eq_div_iff (pow_ne_zero _ hM0.ne')).2 hproduct
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

/-- Combine the same-side next-corank bound and the independent exterior
strip bound. The statement is indexed by canonical labels, so null events
need not be removed or treated as distinct predicates. -/
theorem label_pair_mass_le (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (a : ι → F) {M θ β : ℝ}
    (hM0 : 0 < M) (hM1 : M ≤ 1) (hθ0 : 0 ≤ θ)
    (hθβ : θ ≤ β) (hMβ : M ^ 2 ≤ β) (hn : k + 1 ≤ n)
    (hcol : ∀ L : RowLabel G n k, columnMass w a L ≤ M)
    (hsame : ∀ L K : RowLabel G n k, L ≠ K →
      eventMass (JSS.Sparse.weight w) (fun X : Matrix (Fin n) (Fin n) ι =>
        rowEvent L (X.map a) ∧ rowEvent K (X.map a)) ≤ θ ^ n)
    (U V : Label G n k) (hne : U ≠ V) :
    eventMass (JSS.Sparse.weight w) (fun X : Matrix (Fin n) (Fin n) ι =>
      labelEvent U (X.map a) ∧ labelEvent V (X.map a)) ≤
      (M ^ (2 * (k + 1)))⁻¹ * β ^ n := by
  have hβ0 : 0 ≤ β := hθ0.trans hθβ
  have hc : 1 ≤ (M ^ (2 * (k + 1)))⁻¹ :=
    (one_le_inv₀ (pow_pos hM0 _)).2 (pow_le_one₀ hM0.le hM1)
  have hsame' (L K : RowLabel G n k) (hLK : L ≠ K) :
      eventMass (JSS.Sparse.weight w) (fun X : Matrix (Fin n) (Fin n) ι =>
        rowEvent L (X.map a) ∧ rowEvent K (X.map a)) ≤
      (M ^ (2 * (k + 1)))⁻¹ * β ^ n := by
    calc
      _ ≤ θ ^ n := hsame L K hLK
      _ ≤ β ^ n := pow_le_pow_left₀ hθ0 hθβ _
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (pow_nonneg hβ0 n)
  have hopposite (L K : RowLabel G n k) :
      eventMass (JSS.Sparse.weight w) (fun X : Matrix (Fin n) (Fin n) ι =>
        rowEvent L (X.map a) ∧ rowEvent K (X.map a)ᵀ) ≤
      (M ^ (2 * (k + 1)))⁻¹ * β ^ n := by
    exact (opposite_intersection_base_le w hw0 hw1 a L K hM0 hM1 hn (hcol L) (hcol K)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg M) hMβ n)
        (inv_nonneg.mpr (pow_nonneg hM0.le _)))
  rcases U with ⟨u, L⟩
  rcases V with ⟨v, K⟩
  cases u <;> cases v
  · simpa only [labelEvent, Bool.false_eq_true, ite_false] using
      hsame' L K (fun h => hne (by cases h; rfl))
  · simpa only [labelEvent, Bool.false_eq_true, ite_false, ite_true] using hopposite L K
  · simpa only [labelEvent, Bool.false_eq_true, ite_false, ite_true, and_comm] using hopposite K L
  · change eventMass (JSS.Sparse.weight w) (fun X : Matrix (Fin n) (Fin n) ι =>
      rowEvent L (X.map a)ᵀ ∧ rowEvent K (X.map a)ᵀ) ≤ _
    have ht := JSS.Sparse.mass_transpose (w := w)
      (fun X : Matrix (Fin n) (Fin n) ι => rowEvent L (X.map a) ∧ rowEvent K (X.map a))
    rw [show eventMass (JSS.Sparse.weight w)
      (fun X : Matrix (Fin n) (Fin n) ι => rowEvent L (X.map a)ᵀ ∧ rowEvent K (X.map a)ᵀ) =
      eventMass (JSS.Sparse.weight w)
      (fun X : Matrix (Fin n) (Fin n) ι => rowEvent L (X.map a) ∧ rowEvent K (X.map a)) from ht]
    exact hsame' L K (fun h => hne (by cases h; rfl))

/-- The constants and smaller base are chosen before the matrix dimension.
All the probability input is one-column control and the same-side overlap
theorem; opposite orientations are discharged by the exterior strips. -/
theorem label_pair_uniform_base (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (a : ι → F) (G : Finset F) (k : ℕ)
    {M θ : ℝ} (hM0 : 0 < M) (hM1 : M < 1) (hθ0 : 0 ≤ θ) (hθM : θ < M)
    (hcol : ∀ (n : ℕ) (L : RowLabel G n k), columnMass w a L ≤ M)
    (hsame : ∀ (n : ℕ) (L K : RowLabel G n k), L ≠ K →
      eventMass (JSS.Sparse.weight w) (fun X : Matrix (Fin n) (Fin n) ι =>
        rowEvent L (X.map a) ∧ rowEvent K (X.map a)) ≤ θ ^ n) :
    ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧ β < M ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ U V : Label G n k, U ≠ V →
        eventMass (JSS.Sparse.weight w) (fun X : Matrix (Fin n) (Fin n) ι =>
          labelEvent U (X.map a) ∧ labelEvent V (X.map a)) ≤ C * β ^ n := by
  refine ⟨(M ^ (2 * (k + 1)))⁻¹, max θ (M ^ 2),
    inv_nonneg.mpr (pow_nonneg hM0.le _), ?_, ?_, ?_⟩
  · exact (pow_pos hM0 2).trans_le (le_max_right _ _)
  · apply max_lt hθM
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    intro U V hUV
    exact label_pair_mass_le w hw0 hw1 a hM0 hM1.le hθ0 (le_max_left _ _)
      (le_max_right _ _) hn (hcol n) (hsame n) U V hUV

end MatrixSupport

end
end JSS.Multiplicity
