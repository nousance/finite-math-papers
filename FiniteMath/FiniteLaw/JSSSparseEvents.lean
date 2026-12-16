module

public import FiniteMath.FiniteLaw.JSSSparseRows
public import FiniteMath.FiniteLaw.JSSSparseCount

@[expose] public section

/-!
# Fixed exposed sets and the retained rectangle

A label fixes a pair of exposed sets and two short pivot lists. It does
not prescribe any entries of the matrix. All tests except the dense
residual test are invariant under replacing the retained rectangle.
-/

noncomputable section
open Finset Matrix
open scoped Classical
namespace JSS.Sparse

variable {q n k W r d : ℕ} [Fact q.Prime]
variable {ι : Type} {a : ι → ℤ_[q]}

/-- A fixed enumeration determined by an exposed set alone. -/
def complementEquiv (R : Finset (Fin n)) :
    Fin (n - R.card) ≃ ↥(Rᶜ : Finset (Fin n)) :=
  Fintype.equivOfCardEq (by simp)

def keep (R : Finset (Fin n)) : Fin (n - R.card) ↪ Fin n :=
  ⟨outside (complementEquiv R), Subtype.val_injective.comp (complementEquiv R).injective⟩

lemma keep_notMem (R : Finset (Fin n)) (x : Fin (n - R.card)) : keep R x ∉ R :=
  mem_compl.mp ((complementEquiv R) x).property

abbrev Square (n : ℕ) (α : Type) := Matrix (Fin n) (Fin n) α

abbrev Remaining (R C : Finset (Fin n)) (α : Type) :=
  Matrix (Fin (n - R.card)) (Fin (n - C.card)) α

lemma exposed_unchanged (R C : Finset (Fin n)) (X : Square n ι) (Y : Remaining R C ι)
    (x y : Fin n) (h : x ∈ R ∨ y ∈ C) :
    replace (keep R) (keep C) X Y x y = X x y := by
  apply replace_out
  rintro ⟨⟨i,j⟩,hij⟩
  change (keep R i, keep C j) = (x,y) at hij
  cases hij
  exact h.elim (keep_notMem R i) (keep_notMem C j)

def eitherSide (d : ℕ) (R C : Finset (Fin n)) (X : Square n ℤ_[q]) : Prop :=
  SparseRows d X R ∨ SparseRows d Xᵀ C

lemma eitherSide_congr (d : ℕ) (R C : Finset (Fin n)) {X Y : Square n ℤ_[q]}
    (h : ∀ x y, x ∈ R ∨ y ∈ C → X x y = Y x y) :
    eitherSide d R C X ↔ eitherSide d R C Y := by
  have hR : X.submatrix (fun x : R => x.val) id = Y.submatrix (fun x : R => x.val) id :=
    Matrix.ext fun x y => h _ _ (.inl x.property)
  have hC : Xᵀ.submatrix (fun y : C => y.val) id = Yᵀ.submatrix (fun y : C => y.val) id :=
    Matrix.ext fun y x => h _ _ (.inr y.property)
  unfold eitherSide SparseRows
  rw [Matrix.submatrix_map, Matrix.submatrix_map, Matrix.submatrix_map, Matrix.submatrix_map,
    hR, hC]

/-- The extra labels with invalid pivot positions can be assigned any
fixed translation. This keeps the counting type a direct product. -/
def shift (R C : Finset (Fin n)) (i j : Fin r → Fin n) (X : Square n ℤ_[q]) :
    Remaining R C ℤ_[q] :=
  if (∀ t, i t ∈ R) ∧ (∀ t, j t ∈ C) then
    pivotShift X i j (keep R) (keep C)
  else 0

lemma shift_congr (R C : Finset (Fin n)) (i j : Fin r → Fin n) {X Y : Square n ℤ_[q]}
    (h : ∀ x y, x ∈ R ∨ y ∈ C → X x y = Y x y) :
    shift R C i j X = shift R C i j Y := by
  unfold shift
  split
  next hvalid => exact pivotShift_congr hvalid.1 hvalid.2 h _ _
  next => rfl

def event (W k d : ℕ) (R C : Finset (Fin n)) (i j : Fin r → Fin n) (X : Square n ℤ_[q]) : Prop :=
  eitherSide d R C X ∧ (d < k → DenseResidual W (k - d)
    (X.submatrix (keep R) (keep C) + shift R C i j X))

def labelled (W k : ℕ) (l : Label n (pivotBound W k) k) (X : Square n ℤ_[q]) : Prop :=
  event W k l.2.2.2.val l.1.val l.2.1.val l.2.2.1.2.1 l.2.2.1.2.2 X

lemma labelled_cover {X : Square n ℤ_[q]} (h : SparsePivotClaim W k X) :
    ∃ l, labelled W k l X := by
  obtain ⟨R,C,r,d,i,j,hRC,hd,hi,hj,hs,hdense⟩ := h
  have hr : r ≤ R.card := by
    let f : Fin r → ↥R := fun u => ⟨i u,hi u⟩
    have hf : Function.Injective f := fun _ _ h => i.injective (congrArg Subtype.val h)
    simpa using Fintype.card_le_of_injective f hf
  let l : Label n (pivotBound W k) k :=
    (⟨R,by omega⟩, ⟨C,by omega⟩, ⟨⟨r,by omega⟩, (i, j)⟩, ⟨d,by omega⟩)
  refine ⟨l,hs,?_⟩
  change d < k → DenseResidual W (k - d)
    (X.submatrix (keep R) (keep C) + shift R C i j X)
  intro hdk
  rw [shift, ite_eq_left ⟨hi,hj⟩]
  exact hdense hdk (complementEquiv R) (complementEquiv C)

end JSS.Sparse
