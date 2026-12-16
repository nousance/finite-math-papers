module

public import FiniteMath.FiniteLaw.JSSPivotDefs
public import FiniteMath.FiniteLaw.JSSResample

@[expose] public section

/-!
# Probability of sparse constraints

Once a bounded set of rows is fixed, all its residue columns lie in some
subspace of bounded dimension. We count all such subspaces, then use the
same product-mass bound independently in every column.
-/

noncomputable section
open Finset Matrix
open scoped Classical
namespace JSS.Sparse

variable {q n c k d : ℕ} [Fact q.Prime]
variable {ι : Type} [Fintype ι] {w : ι → ℝ} {a : ι → ℤ_[q]} {b : ι → ZMod q} {β : ℝ}

/-- A single column test. The field dimension is allowed to vary. -/
def SpaceBound (w : ι → ℝ) (b : ι → ZMod q) (β : ℝ) (k : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (S : Submodule (ZMod q) (I → ZMod q)) (d : ℕ),
    Module.finrank (ZMod q) S + d ≤ Fintype.card I → d ≤ k →
    (∑ x : I → ι, if (fun i => b (x i)) ∈ S then ∏ i, w (x i) else 0) ≤ β ^ d

variable {I : Type} [Fintype I] [DecidableEq I]

lemma mass_columns (E : (I → ι) → Prop) :
    mass w (fun X : Matrix I (Fin n) ι => ∀ j, E (X.col j)) =
      (∑ x : I → ι, if E x then ∏ i, w (x i) else 0) ^ n := by
  let F (x : I → ι) := if E x then ∏ i, w (x i) else 0
  let B (X : Matrix (Fin n) I ι) := ∀ j, E (X j)
  have hprod : (∑ x : Fin n → I → ι, ∏ j, F (x j)) = (∑ x, F x) ^ n := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (x : I → ι) => F x)]
    simp
  change mass w (fun X : Matrix I (Fin n) ι => B Xᵀ) = (∑ x, F x) ^ n
  rw [mass_transpose B, ← hprod, mass, ← Equiv.sum_comp Matrix.of]
  refine sum_congr rfl fun X _ => ?_
  simp [F, B, weight, prod_ite_zero]
  split <;> split <;> first | rfl | contradiction

lemma count_subspaces (I : Type) [Fintype I] [DecidableEq I] (q : ℕ) [Fact q.Prime]
    (hc : Fintype.card I ≤ c) :
    Fintype.card (Submodule (ZMod q) (I → ZMod q)) ≤ 2 ^ (q ^ c) := by
  calc
    _ ≤ Fintype.card (Set (I → ZMod q)) :=
      Fintype.card_le_of_injective SetLike.coe SetLike.coe_injective
    _ = 2 ^ (q ^ Fintype.card I) := by
      rw [Fintype.card_set, Fintype.card_fun, ZMod.card]
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (Fact.out : q.Prime).pos hc)

lemma mass_rank_le (hpos : ∀ x, 0 < w x) (hβ : 0 ≤ β)
    (hp : SpaceBound w b β k) (hd : d ≤ k) (hc : Fintype.card I ≤ c) :
    mass w (fun X : Matrix I (Fin n) ι => (X.map b).rank + d ≤ Fintype.card I) ≤
      (2 : ℝ) ^ (q ^ c) * (β ^ d) ^ n := by
  let T := Submodule (ZMod q) (I → ZMod q)
  let B (S : T) (X : Matrix I (Fin n) ι) : Prop :=
    Module.finrank (ZMod q) S + d ≤ Fintype.card I ∧ ∀ j, (X.map b).col j ∈ S
  refine le_trans (mass_union_le hpos _ B ?_ (b := (β ^ d) ^ n) ?_)
    (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (pow_nonneg hβ d) n))
  · intro X hX
    refine ⟨Submodule.span (ZMod q) (Set.range (X.map b).col), ?_, ?_⟩
    · rwa [← Matrix.finrank_span_range_col] at hX
    · exact fun j => Submodule.subset_span ⟨j,rfl⟩
  · intro S
    by_cases hs : Module.finrank (ZMod q) S + d ≤ Fintype.card I
    · let E (x : I → ι) : Prop := (fun i => b (x i)) ∈ S
      refine le_trans (mass_mono hpos (F := fun X => ∀ j, E (X.col j))
        (fun X hx => hx.2)) ?_
      rw [mass_columns]
      exact pow_le_pow_left₀ (sum_nonneg fun x _ =>
        ite_nonneg (prod_nonneg fun _ _ => (hpos _).le) le_rfl) (hp I S d hs hd) n
    · simpa [mass, B, hs] using pow_nonneg (pow_nonneg hβ d) n
  · exact_mod_cast count_subspaces I q hc

lemma mass_sparseRows (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1) (hβ : 0 ≤ β)
    (hp : SpaceBound w (fun i => PadicInt.toZMod (a i)) β k)
    (hd : d ≤ k) (R : Finset (Fin n)) (hc : R.card ≤ c) :
    mass w (fun X : Matrix (Fin n) (Fin n) ι => SparseRows d (X.map a) R) ≤
      (2 : ℝ) ^ (q ^ c) * (β ^ d) ^ n := by
  let e : ↥R ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  let f := Function.Embedding.refl (Fin n)
  let b : ι → ZMod q := fun i => PadicInt.toZMod (a i)
  let B (Z : Matrix ↥R (Fin n) ι) : Prop := (Z.map b).rank + d ≤ R.card
  change mass w (fun X : Matrix (Fin n) (Fin n) ι => B (X.submatrix e f)) ≤ _
  rw [mass_submatrix e f hpos hsum B]
  have h := mass_rank_le (I := ↥R) (n := n) (b := b) hpos hβ hp hd (by simpa using hc : Fintype.card ↥R ≤ c)
  simpa only [Fintype.card_coe] using h

lemma mass_either_side (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1) (hβ : 0 ≤ β)
    (hp : SpaceBound w (fun i => PadicInt.toZMod (a i)) β k)
    (hd : d ≤ k) (R C : Finset (Fin n)) (hR : R.card ≤ c) (hC : C.card ≤ c) :
    mass w (fun X : Matrix (Fin n) (Fin n) ι =>
      SparseRows d (X.map a) R ∨ SparseRows d (X.map a)ᵀ C) ≤
      2 * (2 : ℝ) ^ (q ^ c) * (β ^ d) ^ n := by
  refine le_trans (mass_or_le hpos _ _) ?_
  have ht := mass_transpose (w := w) (fun X : Matrix (Fin n) (Fin n) ι =>
    SparseRows d (X.map a) C)
  rw [mul_assoc, two_mul]
  exact add_le_add (mass_sparseRows (a := a) hpos hsum hβ hp hd R hR)
    (ht.le.trans (mass_sparseRows (a := a) hpos hsum hβ hp hd C hC))

end JSS.Sparse
