module

public import Review.BinaryProductProof.SharpProduct

@[expose] public section

/-!
# Intermediate sizes on the two widest paired tables

Keep every exceptional row and any strict majority of the ordinary
rows. The two reference columns still certify the full rank. Since
the row span is unchanged, no column types can coalesce.
-/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy Witness
open scoped Classical

private lemma reduced_columns {I K J : Type} [Fintype I] [Fintype K] [Fintype J]
    {M : Matrix I J ℝ} (f : K → I) (hc : Reduced M.col)
    (rank : M.rank ≤ (M.submatrix f id).rank) : Reduced (M.submatrix f id).col := by
  let N := M.submatrix f id
  have span : Submodule.span ℝ (Set.range N.row) = Submodule.span ℝ (Set.range M.row) := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨f i,rfl⟩
    · rw [M.finrank_span_range_row,N.finrank_span_range_row]
      exact rank
  have lift (j k : J) (c : ℝ) (h : ∀ i, N i j = c * N i k) (i : I) :
      M i j = c * M i k := by
    have hi : M.row i ∈ Submodule.span ℝ (Set.range N.row) := by
      rw [span]
      exact Submodule.subset_span (Set.mem_range_self _)
    change M.row i j = c * M.row i k
    generalize M.row i = v at hi ⊢
    induction hi using Submodule.span_induction with
    | mem _ hv =>
      obtain ⟨p,rfl⟩ := hv
      exact h p
    | zero => simp
    | add _ _ _ _ hx hy => simp only [Pi.add_apply,hx,hy,mul_add]
    | smul _ _ _ hx => simp only [Pi.smul_apply,smul_eq_mul,hx,mul_left_comm]
  constructor
  · intro j k h
    have he := lift j k 1 (fun i => by rw [one_mul]; exact h i)
    exact hc.1 j k (fun i => by simpa only [Matrix.col_apply,one_mul] using he i)
  · intro j k h
    have he := lift j k (-1) (fun i => by rw [neg_one_mul]; exact h i)
    exact hc.2 j k (fun i => by simpa only [Matrix.col_apply,neg_one_mul] using he i)

/-- All the sizes between the density threshold and the envelope occur
for either of the last two column counts. -/
theorem attain_sizes {h a b : ℕ} (size : 5 ≤ h) (bt : b = 2*h-1 ∨ b = 2*h)
    (lo : H h + 4 < 2*a) (hi : a ≤ H h + 2^(2*h-b)) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (M : Matrix I J ℝ),
      (∀ i j, IsSign (M i j)) ∧ Reduced M.row ∧ Reduced M.col ∧ M.rank = h+1 ∧
        Fintype.card I = a ∧ Fintype.card J = b := by
  let t := 2*h-b
  let g := h-(t+1)
  let u := a-2^t
  have ht : t ≤ 1 := by unfold t; omega
  have hg : g+t+1 = h := by unfold g; omega
  have hb : 2*h-t = b := by unfold t; omega
  have cap : 2^t ≤ 2 := Nat.pow_le_pow_right (by decide) ht
  have pow : H h = 2^(g+t) := by rw [H,show h-1 = g+t by omega]
  change a ≤ H h + 2^t at hi
  have many : 2^(g+t) < 2*u := by unfold u; omega
  have enough : u ≤ 2^(g+t) := by unfold u; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin u) ≤ Fintype.card (Bits g t → Bool) by simpa [Bits] using enough)
  let I := Fin u ⊕ (Fin t → Bool)
  let f : I ↪ Row g t := e.sumMap (Function.Embedding.refl _)
  let N := (table g t).submatrix f id
  have sign : ∀ i j, IsSign (N i j) := fun i j => signed (f i) j
  have row : Reduced N.row :=
    ⟨fun i j h => f.injective ((row_reduced g t).1 _ _ h),
      fun i j => (row_reduced g t).2 (f i) (f j)⟩
  have count : Fintype.card I = u+2^t := by simp [I]
  let A : Finset I := univ.image Sum.inl
  have card : #A = u := by
    rw [show A = _ from rfl,card_image_of_injective _ Sum.inl_injective,card_univ,
      Fintype.card_fin]
  have rank : N.rank = g+t+1+1 := by
    refine (survival_certificate N sign row (g+t+1) 1 (by decide)
      (((table g t).rank_submatrix_le f id).trans (upper g t))
      (.inl (none,false)) (.inl (none,true)) A ?_ ?_ ?_ ?_).1
    · intro i h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      rfl
    · rintro (x|y) h
      · exact (h (mem_image_of_mem _ (mem_univ x))).elim
      · exact (show (1 : ℝ) ≠ -1 by norm_num)
    · simpa only [Nat.add_sub_cancel, Nat.sub_self, mul_zero, add_zero, card] using many
    · have : 0 < 2^t := by positivity
      omega
  exact ⟨I,Col g t,inferInstance,inferInstance,N,sign,row,
    reduced_columns f (col_reduced g t) ((upper g t).trans rank.ge),
    by rw [rank,hg],by unfold u at count; omega,by rw [col_count,hg,hb]⟩

end SignProjection.Spectrum
end
