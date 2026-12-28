module

public import FiniteMath.FiniteLaw.JSSConditionalCorank

@[expose] public section

/-!
# The product law conditioned on one canonical label

These density formulas are the sampling prescription for the label mixture.
Given `k` zero rows, the other rows keep independent entries. Given a
proportional block, each anchor letter has the tilted law
`w^(k+1) / ∑ w^(k+1)`, the block is determined by its anchor row and the
other rows keep independent entries. A column label is the row label of the
transposed matrix.
-/

noncomputable section
namespace JSS.Conditional
open Finset Matrix JSS.Multiplicity
open scoped Classical

variable {F : Type*} [Field F] {G : Finset F} {n k : ℕ}

theorem rowEvent_inl_iff (Z : ZeroLabel n k) (X : Matrix (Fin n) (Fin n) F) :
    rowEvent (.inl Z : RowLabel G n k) X ↔ ∀ i ∈ Z.val, ∀ j, X i j = 0 :=
  ⟨fun h i hi j => h j i hi, fun h j i hi => h i hi j⟩

theorem rowEvent_inr_iff (P : PropLabel G n k) (X : Matrix (Fin n) (Fin n) F) :
    rowEvent (.inr P) X ↔
      ∀ i ∈ P.1.val, ∀ j, X i j = propMultiplier P i * X (anchor P.1) j :=
  ⟨fun h i hi j => h j i hi, fun h j i hi => h i hi j⟩

variable {ι : Type} [Fintype ι]

/-- The mass of zero is the weight of the letter that maps to zero. -/
theorem zeroMass_eq {a : ι → F} (ha : Function.Injective a) (w : ι → ℝ) {i₀ : ι}
    (h₀ : a i₀ = 0) : (∑ i, if a i = 0 then w i else 0) = w i₀ := by
  rw [Finset.sum_eq_single i₀]
  · simp [h₀]
  · intro i _ hi
    have : a i ≠ 0 := fun h => hi (ha (h.trans h₀.symm))
    simp [this]
  · intro h
    exact absurd (mem_univ i₀) h

omit [Fintype ι] in
theorem weight_split (w : ι → ℝ) (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) ι) :
    JSS.Sparse.weight w X =
      (∏ i ∈ S, ∏ j, w (X i j)) * ∏ i ∈ Sᶜ, ∏ j, w (X i j) :=
  (Finset.prod_mul_prod_compl S _).symm

/-- The law conditioned on `k` specified zero rows. -/
theorem zero_label_density (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (Z : ZeroLabel n k) (X : Matrix (Fin n) (Fin n) ι) :
    cond (JSS.Sparse.weight w)
        (fun Y : Matrix (Fin n) (Fin n) ι => rowEvent (.inl Z : RowLabel G n k) (Y.map a)) X =
      if rowEvent (.inl Z : RowLabel G n k) (X.map a) then
        ∏ i ∈ Z.valᶜ, ∏ j, w (X i j)
      else 0 := by
  have hm : mass (JSS.Sparse.weight w)
      (fun Y : Matrix (Fin n) (Fin n) ι => rowEvent (.inl Z : RowLabel G n k) (Y.map a)) =
      (∑ i, if a i = 0 then w i else 0) ^ (k * n) :=
    Shannon.Counting.zeroLabel_mass hpos hsum Z
  unfold cond
  by_cases hE : rowEvent (.inl Z : RowLabel G n k) (X.map a)
  · simp only [hE, ite_true]
    have hz := (rowEvent_inl_iff Z (X.map a)).mp hE
    have hblock : (∏ i ∈ Z.val, ∏ j, w (X i j)) =
        (∑ i, if a i = 0 then w i else 0) ^ (k * n) := by
      have hrow : ∀ i ∈ Z.val, (∏ j, w (X i j)) = (∑ i, if a i = 0 then w i else 0) ^ n := by
        intro i hi
        have : ∀ j ∈ (univ : Finset (Fin n)),
            w (X i j) = ∑ i, if a i = 0 then w i else 0 := fun j _ =>
          (zeroMass_eq ha w (by simpa using hz i hi j)).symm
        rw [Finset.prod_congr rfl this]
        simp
      rw [Finset.prod_congr rfl hrow, Finset.prod_const, Z.property, ← pow_mul, Nat.mul_comm]
    have hpos' : 0 < ∏ i ∈ Z.val, ∏ j, w (X i j) :=
      Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hpos _
    rw [hm, weight_split w Z.val X, ← hblock]
    field_simp
  · simp [hE]

/-- The law conditioned on a proportional block. -/
theorem prop_label_density (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hG : ∀ t ∈ G, Multipliers.IsLawMultiplier w a t)
    (P : PropLabel G n k) (X : Matrix (Fin n) (Fin n) ι) :
    cond (JSS.Sparse.weight w)
        (fun Y : Matrix (Fin n) (Fin n) ι => rowEvent (.inr P) (Y.map a)) X =
      if rowEvent (.inr P) (X.map a) then
        (∏ j, (w (X (anchor P.1) j) ^ (k + 1) / ∑ i, w i ^ (k + 1))) *
          ∏ i ∈ P.1.valᶜ, ∏ j, w (X i j)
      else 0 := by
  have hm : mass (JSS.Sparse.weight w)
      (fun Y : Matrix (Fin n) (Fin n) ι => rowEvent (.inr P) (Y.map a)) =
      (∑ i, w i ^ (k + 1)) ^ n :=
    Shannon.Counting.propLabel_mass hpos hsum ha hG P
  have hc : 0 < ∑ i, w i ^ (k + 1) := by
    have hne : (univ : Finset ι).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hsum
    exact Finset.sum_pos (fun i _ => pow_pos (hpos i) _) hne
  unfold cond
  by_cases hE : rowEvent (.inr P) (X.map a)
  · simp only [hE, ite_true]
    have hp := (rowEvent_inr_iff P (X.map a)).mp hE
    have hcell : ∀ i ∈ P.1.val, ∀ j, w (X i j) = w (X (anchor P.1) j) := by
      intro i hi j
      obtain ⟨_, σ, hwσ, haσ⟩ := Shannon.Counting.propMultiplier_law hG P i
      have h1 : a (X i j) = propMultiplier P i * a (X (anchor P.1) j) := by
        simpa using hp i hi j
      have h2 : X i j = σ (X (anchor P.1) j) := ha (h1.trans (haσ _).symm)
      rw [h2, hwσ]
    have hblock : (∏ i ∈ P.1.val, ∏ j, w (X i j)) =
        ∏ j, w (X (anchor P.1) j) ^ (k + 1) := by
      have hrow : ∀ i ∈ P.1.val, (∏ j, w (X i j)) = ∏ j, w (X (anchor P.1) j) :=
        fun i hi => Finset.prod_congr rfl fun j _ => hcell i hi j
      rw [Finset.prod_congr rfl hrow, Finset.prod_const, P.1.property, Finset.prod_pow]
    rw [hm, weight_split w P.1.val X, hblock, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    field_simp
  · simp [hE]

/-- A column label is the row label of the transposed matrix. -/
theorem column_label_density (a : ι → F) (w : ι → ℝ)
    (L : RowLabel G n k) (X : Matrix (Fin n) (Fin n) ι) :
    cond (JSS.Sparse.weight w)
        (fun Y : Matrix (Fin n) (Fin n) ι => labelEvent (true, L) (Y.map a)) X =
      cond (JSS.Sparse.weight w)
        (fun Y : Matrix (Fin n) (Fin n) ι => labelEvent (false, L) (Y.map a)) Xᵀ := by
  have hm : mass (JSS.Sparse.weight w)
      (fun Y : Matrix (Fin n) (Fin n) ι => labelEvent (true, L) (Y.map a)) =
      mass (JSS.Sparse.weight w)
        (fun Y : Matrix (Fin n) (Fin n) ι => labelEvent (false, L) (Y.map a)) :=
    Shannon.Counting.label_mass_eq_row (w := w) (a := a) (true, L)
  have hw : JSS.Sparse.weight w Xᵀ = JSS.Sparse.weight w X := Finset.prod_comm
  have hev : labelEvent (true, L) (X.map a) ↔ labelEvent (false, L) (Xᵀ.map a) := by
    simp [labelEvent, Matrix.transpose_map]
  unfold cond
  rw [hm, hw]
  by_cases h : labelEvent (true, L) (X.map a)
  · simp [h, hev.mp h]
  · have h2 : ¬labelEvent (false, L) (Xᵀ.map a) := fun h' => h (hev.mpr h')
    simp [h, h2]

end JSS.Conditional
