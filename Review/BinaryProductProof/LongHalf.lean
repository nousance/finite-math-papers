module

public import Review.BinaryProductProof.LongRange

@[expose] public section

/-!
# Two signed coefficients above half the row cube

Read the columns on a basis of tests. More than half of the sign words
occur, so every coordinate has an occupied edge. Along that edge a
linear test with a nonzero coefficient must switch between the two
signs. A test outside the signed basis uses at least two coordinates.
-/

noncomputable section
namespace SignProjection.Length

open Finset Hierarchy Spectrum
open scoped Classical

variable {U : Type} [Fintype U]

/-- One occupied edge in each direction forces all nonzero coefficients
of a sign-valued test to have magnitude one. -/
private lemma edge_sign {E : Finset (U → ℝ)} (sub : E ⊆ cube U)
    (many : #(cube U) < 2 * #E) (L : (U → ℝ) →ₗ[ℝ] ℝ)
    (good : ∀ v ∈ E, IsSign (L v)) (i : U) (nz : L (Pi.single i 1) ≠ 0) :
    IsSign (L (Pi.single i 1)) := by
  have lower := twins_lower i sub
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(twins i E) by omega)
  obtain ⟨a,b⟩ := mem_twins.mp hv
  have hx := mem_cube.mp (sub a) i
  have ne : L v ≠ L (flip i v) := by
    rw [map_flip]
    intro eq
    exact mul_ne_zero (mul_ne_zero two_ne_zero (sign_ne_zero hx)) nz (by linarith only [eq])
  have opposite := sign_neg_of_ne (good v a) (good _ b) ne
  rw [map_flip] at opposite
  have eq : L v = v i * L (Pi.single i 1) := by linarith only [opposite]
  have h := good v a
  rw [eq] at h
  rcases hx with e | e
  · simpa [e] using h
  · simpa [e] using h.neg

private lemma one_coord (L : (U → ℝ) →ₗ[ℝ] ℝ) (i : U)
    (only : ∀ j, i ≠ j → L (Pi.single j 1) = 0) (v : U → ℝ) :
    L v = v i * L (Pi.single i 1) := by
  have hv : (∑ j, v j • Pi.single j (1:ℝ)) = v := by
    funext j
    simp [Pi.single_apply]
  calc
    L v = ∑ j, L (v j • Pi.single j (1:ℝ)) := by rw [← map_sum, hv]
    _ = L (v i • Pi.single i (1:ℝ)) := by
      refine sum_eq_single_of_mem i (mem_univ _) fun j _ ne => ?_
      rw [map_smul, only j ne.symm, smul_zero]
    _ = _ := by rw [map_smul, smul_eq_mul]

/-- A column outside the signed basis supplies two distinct signed
coefficients in the same linear representation. -/
theorem basis_pair (S : System) {h : ℕ} (hs : 5 ≤ h)
    (rank : S.rank ≤ h+1) (large : h+2 ≤ S.b) (many : Hierarchy.H h < S.a) :
    ∃ i j : S.basis.U, i ≠ j ∧ ∃ f ∈ S.B, ∃ L : (S.basis.U → ℝ) →ₗ[ℝ] ℝ,
      (∀ k, f k = L (rowEval S.basis.U k)) ∧
      IsSign (L (Pi.single i 1)) ∧ IsSign (L (Pi.single j 1)) := by
  have dense : #(cube S.basis.U) < 2 * #S.codes := by
    unfold System.codes
    rw [card_cube, Fintype.card_coe, S.basis_size, card_image_of_injective _ S.code_inj,
      card_univ, S.card_a]
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) rank).trans_lt ?_
    rw [pow_succ, show 2^h = Hierarchy.H h * 2 from pow_step (by omega : 1 ≤ h)]
    omega
  have room : #(S.basis.U ∪ S.basis.U.image Neg.neg) < #S.B := by
    refine (card_union_le _ _).trans_lt ?_
    rw [card_image_of_injective _ neg_injective, S.basis_size, S.card_b]
    omega
  obtain ⟨f,hf,outside⟩ := exists_mem_notMem_of_card_lt_card room
  obtain ⟨L,eval⟩ := S.basis_expansion hf
  have good : ∀ v ∈ S.codes, IsSign (L v) := by
    intro v hv
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    rw [← eval]
    exact S.signs _ hf k
  have signed := edge_sign S.code_signed dense L good
  have kernel := map_eq_zero L
  have coord := one_coord L
  -- Match the cube lemmas' equality decision with that of the basis subtype.
  rw [show (fun a b : S.basis.U => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq S.basis.U) from Subsingleton.elim _ _] at signed kernel coord
  obtain ⟨i,hi⟩ : ∃ i, L (Pi.single i 1) ≠ 0 := by
    by_contra! zero
    let k := Classical.arbitrary S.I
    exact sign_ne_zero (S.signs _ hf k) (by rw [eval, kernel zero]; rfl)
  obtain ⟨j,ne,hj⟩ : ∃ j, i ≠ j ∧ L (Pi.single j 1) ≠ 0 := by
    by_contra! only
    have single := coord i only
    apply outside
    rcases signed i hi with e | e
    · have he : f = i.val := by
        funext k
        rw [eval, single, e, mul_one]
        rfl
      exact mem_union_left _ (he.symm ▸ i.property)
    · have he : f = -i.val := by
        funext k
        rw [eval, single, e, mul_neg_one]
        rfl
      exact mem_union_right _ (mem_image.mpr ⟨_, i.property, he.symm⟩)
  exact ⟨i,j,ne,f,hf,L,eval,signed i hi,signed j hj⟩

end SignProjection.Length
end
