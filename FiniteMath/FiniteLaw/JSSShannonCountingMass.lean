module

public import FiniteMath.FiniteLaw.JSSShannonCountingCoverage
public import FiniteMath.FiniteLaw.JSSMultiplicityPatterns
public import FiniteMath.FiniteLaw.JSSSparseRows

@[expose] public section

/-!
# Exact full-matrix masses of canonical dominant labels

Unused rows are integrated out with the existing product-measure resampling
identity. The constrained columns then factor independently. Proportional
labels become weight-preserving permutation patterns of exactly k+1 letters.
-/

noncomputable section
namespace JSS.Shannon.Counting
open Finset Matrix JSS.Multiplicity
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]
    {w : ι → ℝ} {a : ι → F} {G : Finset F} {n k : ℕ}

omit [Fintype ι] in
theorem propMultiplier_law
    (hG : ∀ t ∈ G, Multipliers.IsLawMultiplier w a t)
    (P : PropLabel G n k) (i : Fin n) :
    Multipliers.IsLawMultiplier w a (propMultiplier P i) := by
  unfold propMultiplier
  split
  · exact hG _ (P.2 _).property
  · exact Multiplicity.one_isLawMultiplier w a

omit [Fintype ι] in
theorem prop_column_pattern (ha : Function.Injective a) (P : PropLabel G n k)
    (γ : P.1.val → Equiv.Perm ι)
    (hγ : ∀ (i : P.1.val) x, a (γ i x) = propMultiplier P i * a x)
    (x : Fin n → ι) :
    (fun i => a (x i)) ∈ propSpace P ↔
      permutationPattern γ (fun i : P.1.val => x i) := by
  constructor
  · intro hx
    refine ⟨x (anchor P.1), fun i => ha ?_⟩
    exact (hx i i.property).trans (hγ i _).symm
  · rintro ⟨c, hc⟩
    intro i hi
    change a (x i) = propMultiplier P i * a (x (anchor P.1))
    have hb : a (x (anchor P.1)) = a c := by
      have hbase : x (anchor P.1) = γ ⟨anchor P.1, anchor_mem P.1⟩ c :=
        hc ⟨anchor P.1, anchor_mem P.1⟩
      rw [hbase, hγ, propMultiplier_anchor, one_mul]
    have hi' : x i = γ ⟨i, hi⟩ c := hc ⟨i, hi⟩
    rw [hb, hi', hγ]

/-- A prescribed set of k zero rows has exactly the product-law mass. -/
theorem zeroLabel_mass (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (Z : ZeroLabel n k) :
    JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι => rowEvent (.inl Z : RowLabel G n k) (X.map a)) =
      (∑ i, if a i = 0 then w i else 0) ^ (k*n) := by
  classical
  let : DecidableEq Z.val := Classical.decEq _
  let e : Z.val ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  let f := Function.Embedding.refl (Fin n)
  let B (Y : Matrix Z.val (Fin n) ι) := ∀ j i, a (Y i j) = 0
  have he (X : Matrix (Fin n) (Fin n) ι) :
      rowEvent (.inl Z : RowLabel G n k) (X.map a) ↔ B (X.submatrix e f) := by
    constructor
    · intro hx j i
      exact hx j i i.property
    · intro hx j i hi
      exact hx j ⟨i, hi⟩
  calc
    _ = JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι => B (X.submatrix e f)) := by
      congr 1
      funext X
      exact propext (he X)
    _ = JSS.Sparse.mass w B := JSS.Sparse.mass_submatrix e f hpos hsum B
    _ = _ := by
      change JSS.Sparse.mass w
        (fun Y : Matrix Z.val (Fin n) ι => ∀ j, (fun x : Z.val → ι => ∀ i, a (x i) = 0) (Y.col j)) = _
      rw [JSS.Sparse.mass_columns (E := fun x : Z.val → ι => ∀ i, a (x i) = 0)]
      have hcol := independent_event_mass (J := Z.val) w (fun i => a i = 0)
      simp only [eventMass, Fintype.card_coe, Z.property] at hcol
      rw [pow_mul]
      apply congrArg (fun t : ℝ => t^n)
      convert hcol using 1
      apply sum_congr rfl
      intro x _
      by_cases hx : ∀ i : Z.val, a (x i) = 0 <;> simp [hx]

/-- A prescribed canonical proportional block has collision mass in every column. -/
theorem propLabel_mass (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective a)
    (hG : ∀ t ∈ G, Multipliers.IsLawMultiplier w a t)
    (P : PropLabel G n k) :
    JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι => rowEvent (.inr P) (X.map a)) =
      (∑ i, w i^(k+1)) ^ n := by
  classical
  let : DecidableEq P.1.val := Classical.decEq _
  have hp (i : P.1.val) : ∃ γ : Equiv.Perm ι,
      (∀ x, w (γ x) = w x) ∧ ∀ x, a (γ x) = propMultiplier P i * a x :=
    (propMultiplier_law hG P i).2
  choose γ hγw hγa using hp
  let e : P.1.val ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  let f := Function.Embedding.refl (Fin n)
  let B (Y : Matrix P.1.val (Fin n) ι) := ∀ j, permutationPattern γ (Y.col j)
  have he (X : Matrix (Fin n) (Fin n) ι) :
      rowEvent (.inr P) (X.map a) ↔ B (X.submatrix e f) := by
    change (∀ j, (fun i => a (X i j)) ∈ propSpace P) ↔
      ∀ j, permutationPattern γ (fun i : P.1.val => X i.val j)
    exact forall_congr' (fun j => prop_column_pattern ha P γ hγa (X.col j))
  calc
    _ = JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι => B (X.submatrix e f)) := by
      congr 1
      funext X
      exact propext (he X)
    _ = JSS.Sparse.mass w B := JSS.Sparse.mass_submatrix e f hpos hsum B
    _ = _ := by
      rw [JSS.Sparse.mass_columns (E := permutationPattern γ)]
      have hcol := permutationPattern_mass ⟨anchor P.1, anchor_mem P.1⟩ γ w hγw
      simpa only [eventMass, Fintype.card_coe, P.1.property] using congrArg (fun t : ℝ => t^n) hcol

/-- Transposition preserves the product law, so either label orientation has
the same mass as its row-oriented representative. -/
theorem label_mass_eq_row (L : Label G n k) :
    JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι => labelEvent L (X.map a)) =
      JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι => rowEvent L.2 (X.map a)) := by
  obtain ⟨b, L⟩ := L
  cases b
  · rfl
  · simpa only [labelEvent, Bool.true_eq, ite_true, Matrix.transpose_map] using
      JSS.Sparse.mass_transpose (w := w)
        (fun X : Matrix (Fin n) (Fin n) ι => rowEvent L (X.map a))

/-- The exact first moment of the actual canonical full-matrix event family. -/
theorem label_first_moment (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective a)
    (hG : ∀ t ∈ G, Multipliers.IsLawMultiplier w a t) :
    (∑ L : Label G n k, JSS.Sparse.mass w
      (fun X : Matrix (Fin n) (Fin n) ι => labelEvent L (X.map a))) =
      mainTerm n k G.card (∑ i, if a i = 0 then w i else 0) (∑ i, w i^(k+1)) := by
  simp_rw [label_mass_eq_row]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [Fintype.sum_sum_type]
  simp_rw [zeroLabel_mass hpos hsum, propLabel_mass hpos hsum ha hG]
  simp only [sum_const, card_univ, nsmul_eq_mul, card_zeroLabel, card_propLabel,
    Nat.cast_mul, Nat.cast_pow, mainTerm]
  ring

end JSS.Shannon.Counting
