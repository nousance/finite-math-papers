module

public import Review.SymmCountPivotProof.Count
public import Review.SymmCountStructureProof.Structure

@[expose] public section

/-! # The pivot sum over a field

The argument of the bound (6) with ranks and compatibility over any field. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmFirst
open FiniteMath.SymmCount Finset
open scoped Classical

variable (K : Type) [Field K]

/-- The 0/1 matrix over `K` of a table. -/
def over {n : ℕ} (X : Board n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if X i j then 1 else 0

def val {s : ℕ} (x : Cube s) : Fin s → K := fun i => if x i then 1 else 0

def Compat {s : ℕ} (U : Board s) (x y : Cube s) : Prop :=
  val K x ⬝ᵥ (over K U)⁻¹.mulVec (val K y) = 0 ∨ val K x ⬝ᵥ (over K U)⁻¹.mulVec (val K y) = 1

def famK (n s : ℕ) : Finset (Board n) :=
  univ.filter fun X => (∀ i j, X i j = X j i) ∧ (over K X).rank = s

def pivK (s : ℕ) : Finset (Board s) :=
  univ.filter fun U => (∀ i j, U i j = U j i) ∧ IsUnit (over K U)

def listsK {s : ℕ} (U : Board s) (R : ℕ) : ℕ :=
  Fintype.card {z : Fin R → Cube s // ∀ i j, i < j → Compat K U (z i) (z j)}

variable {n s : ℕ} {K}

theorem mem_pivK {U : Board s} : U ∈ pivK K s ↔ (∀ i j, U i j = U j i) ∧ IsUnit (over K U) := by
  simp only [pivK, mem_filter, mem_univ, true_and]

theorem over_inj {X Y : Board n} (h : over K X = over K Y) : X = Y := by
  funext i j
  have := congrFun (congrFun h i) j
  simp only [over, Matrix.of_apply] at this
  cases hx : X i j <;> cases hy : Y i j <;> simp_all

/-- The pivot index set, listed in increasing order, and the matrix data at it. -/
theorem exists_pivot (X : Board n) (hX : ∀ i j, X i j = X j i) (hr : (over K X).rank = s) :
    ∃ I : Finset (Fin n), ∃ c : I.card = s,
      IsUnit ((over K X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c)) ∧
      over K X = (over K X).submatrix id (I.orderEmbOfFin c) *
        ((over K X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c))⁻¹ *
          (over K X).submatrix (I.orderEmbOfFin c) id := by
  have ht : (over K X).transpose = over K X := by
    ext i j; simp [over, hX i j]
  obtain ⟨I, hc, hu, hf⟩ := principal (over K X) ht
  have c : I.card = s := hc.trans hr
  refine ⟨I, c, ?_⟩
  let e : Fin s ≃ I := (I.orderIsoOfFin c).toEquiv
  have he : (I.orderEmbOfFin c : Fin s → Fin n) = (fun i : I => i.1) ∘ e := by
    funext k; simp [e]
  set A := (over K X).submatrix (fun i : I => i.1) (fun i : I => i.1) with hA
  have h1 : (over K X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c) = A.submatrix e e := by
    rw [he, hA, Matrix.submatrix_submatrix]
  rw [h1]
  refine ⟨(Matrix.isUnit_submatrix_equiv e e).2 hu, ?_⟩
  rw [Matrix.inv_submatrix_equiv, he]
  conv_lhs => rw [hf]
  have h2 : (over K X).submatrix id ((fun i : I => i.1) ∘ e) =
      ((over K X).submatrix id (fun i : I => i.1)).submatrix id e := rfl
  have h3 : (over K X).submatrix ((fun i : I => i.1) ∘ e) id =
      ((over K X).submatrix (fun i : I => i.1) id).submatrix e id := rfl
  rw [h2, h3, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- The entry fixed by two columns at the pivot indices. -/
theorem entry_eq (X : Board n) (hX : ∀ i j, X i j = X j i) (f : Fin s → Fin n)
    (h : over K X = (over K X).submatrix id f * ((over K X).submatrix f f)⁻¹ *
          (over K X).submatrix f id) (i j : Fin n) :
    over K X i j = val K (fun k => X (f k) i) ⬝ᵥ
      (over K (fun a b => X (f a) (f b)))⁻¹.mulVec (val K fun k => X (f k) j) := by
  conv_lhs => rw [h]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  have : (over K X).submatrix id f i k = val K (fun k => X (f k) i) k := by
    simp [over, val, hX i]
  rw [this]
  rfl

theorem determined (X Y : Board n) (sX : ∀ i j, X i j = X j i) (sY : ∀ i j, Y i j = Y j i)
    (I J : Finset (Fin n)) (h : I = J) (cI : I.card = s) (cJ : J.card = s)
    (dI : Iᶜ.card = n - s) (dJ : Jᶜ.card = n - s)
    (fX : over K X = (over K X).submatrix id (I.orderEmbOfFin cI) *
        ((over K X).submatrix (I.orderEmbOfFin cI) (I.orderEmbOfFin cI))⁻¹ *
          (over K X).submatrix (I.orderEmbOfFin cI) id)
    (fY : over K Y = (over K Y).submatrix id (J.orderEmbOfFin cJ) *
        ((over K Y).submatrix (J.orderEmbOfFin cJ) (J.orderEmbOfFin cJ))⁻¹ *
          (over K Y).submatrix (J.orderEmbOfFin cJ) id)
    (h2 : (fun a b => X (I.orderEmbOfFin cI a) (I.orderEmbOfFin cI b)) =
      fun a b => Y (J.orderEmbOfFin cJ a) (J.orderEmbOfFin cJ b))
    (h3 : (fun j k => X (I.orderEmbOfFin cI k) (Iᶜ.orderEmbOfFin dI j)) =
      fun j k => Y (J.orderEmbOfFin cJ k) (Jᶜ.orderEmbOfFin dJ j)) : X = Y := by
  subst h
  have col : ∀ k i, X (I.orderEmbOfFin cI k) i = Y (I.orderEmbOfFin cI k) i := by
    intro k i
    by_cases hi : i ∈ I
    · have : i ∈ Set.range (I.orderEmbOfFin cI) := by
        rw [range_orderEmbOfFin]; exact hi
      obtain ⟨l, rfl⟩ := this
      exact congrFun (congrFun h2 k) l
    · have : i ∈ Set.range (Iᶜ.orderEmbOfFin dI) := by
        rw [range_orderEmbOfFin]; simpa using hi
      obtain ⟨l, rfl⟩ := this
      exact congrFun (congrFun h3 l) k
  apply over_inj (K := K)
  ext i j
  rw [entry_eq X sX _ fX, entry_eq Y sY _ fY]
  simp only [col]

theorem pivot_sum (n s : ℕ) :
    (famK K n s).card ≤ n.choose s * ∑ U ∈ pivK K s, listsK K U (n-s) := by
  have hc : n.choose s * ∑ U ∈ pivK K s, listsK K U (n-s) =
      ((powersetCard s (univ : Finset (Fin n))) ×ˢ
        (pivK K s).sigma fun U => (univ : Finset (Fin (n-s) → Cube s)).filter fun z =>
          ∀ i j, i < j → Compat K U (z i) (z j)).card := by
    rw [card_product, card_powersetCard, card_univ, Fintype.card_fin, card_sigma]
    congr 1
    refine sum_congr rfl fun U _ => ?_
    rw [listsK, Fintype.card_subtype]
  rw [hc]
  have key : ∀ X : Board n, X ∈ famK K n s →
      ∃ I : Finset (Fin n), ∃ c : I.card = s,
      IsUnit ((over K X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c)) ∧
      over K X = (over K X).submatrix id (I.orderEmbOfFin c) *
        ((over K X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c))⁻¹ *
          (over K X).submatrix (I.orderEmbOfFin c) id := by
    intro X hX
    simp only [famK, mem_filter, mem_univ, true_and] at hX
    exact exists_pivot X hX.1 hX.2
  choose I c hu hf using key
  have cc : ∀ X hX, (I X hX)ᶜ.card = n - s := fun X hX => by
    rw [card_compl, c X hX, Fintype.card_fin]
  rw [← card_attach]
  refine card_le_card_of_injOn (fun X =>
    ((I X.1 X.2 : Finset (Fin n)),
      (⟨fun a b => X.1 ((I X.1 X.2).orderEmbOfFin (c X.1 X.2) a)
          ((I X.1 X.2).orderEmbOfFin (c X.1 X.2) b),
        fun j k => X.1 ((I X.1 X.2).orderEmbOfFin (c X.1 X.2) k)
          ((I X.1 X.2)ᶜ.orderEmbOfFin (cc X.1 X.2) j)⟩ :
        (_ : Board s) × (Fin (n-s) → Cube s)))) ?_ ?_
  · rintro ⟨X, hX⟩ -
    have hs : ∀ i j, X i j = X j i := (mem_filter.1 hX).2.1
    simp only [coe_product, coe_sigma, Set.mem_prod, mem_coe, mem_powersetCard, subset_univ,
      true_and, Set.mem_sigma_iff, mem_filter, mem_univ, pivK]
    refine ⟨c X hX, ⟨fun i j => hs _ _, hu X hX⟩, fun i j _ => ?_⟩
    have := entry_eq X hs _ (hf X hX) ((I X hX)ᶜ.orderEmbOfFin (cc X hX) i)
      ((I X hX)ᶜ.orderEmbOfFin (cc X hX) j)
    unfold Compat
    rw [← this]
    simp only [over, Matrix.of_apply]
    split <;> simp
  · rintro ⟨X, hX⟩ - ⟨Y, hY⟩ - h
    have sX : ∀ i j, X i j = X j i := (mem_filter.1 hX).2.1
    have sY : ∀ i j, Y i j = Y j i := (mem_filter.1 hY).2.1
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact Subtype.ext (determined X Y sX sY _ _ h1 (c X hX) (c Y hY) (cc X hX) (cc Y hY)
      (hf X hX) (hf Y hY) h2 h3)


end FiniteMath.SymmFirst
