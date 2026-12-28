module

public import Review.BinaryProductProof.LongRange

@[expose] public section

/-! # Aligned coordinates in a sign section

Flipping one coordinate sends aligned vertices outside the aligned set.
Flipping both coordinates preserves alignment but changes the value of
the form by four in absolute value. Each flip therefore gives a factor
of two in the bound.
-/

noncomputable section
namespace SignProjection.Length

open Finset Hierarchy Spectrum
open scoped Classical

/-- Among the vertices where the form takes a sign, at most one quarter
of the cube has the same signed contribution at two given coordinates. -/
theorem quarter {U : Type} [Fintype U] {E : Finset (U → ℝ)} (he : E ⊆ cube U)
    (L : (U → ℝ) →ₗ[ℝ] ℝ) (ok : ∀ v ∈ E, IsSign (L v)) {i j : U} (ne : i ≠ j)
    (hi : IsSign (L (Pi.single i 1))) (hj : IsSign (L (Pi.single j 1))) :
    4 * (E.filter fun v => L (Pi.single i 1) * v i = L (Pi.single j 1) * v j).card ≤
      (cube U).card := by
  let P := fun v : U → ℝ => L (Pi.single i 1) * v i = L (Pi.single j 1) * v j
  let A := (cube U).filter P
  let B := E.filter P
  have empty : twins i A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨ha,hb⟩ := mem_twins.mp hv
    obtain ⟨hc,hp⟩ := mem_filter.mp ha
    have hq := (mem_filter.mp hb).2
    simp only [P,flip,ite_true,ite_eq_right ne.symm,mul_neg] at hp hq
    exact (hj.times (mem_cube.mp hc j)).ne_neg (hq.symm.trans (congrArg Neg.neg hp))
  have half := twins_lower i (show A ⊆ cube U from filter_subset _ _)
  rw [empty,card_empty,add_zero] at half
  let F := flip j ∘ flip i
  have inside : B ∪ B.image F ⊆ A := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · exact mem_filter.mpr ⟨he (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨hc,hp⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨flip_mem (flip_mem (he hc) i) j, ?_⟩
    simpa only [P,F,Function.comp_apply,flip,ite_true,ite_eq_right ne,
      ite_eq_right ne.symm,mul_neg,neg_inj] using hp
  have disj : Disjoint B (B.image F) := by
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv'
    obtain ⟨hc,hp⟩ := mem_filter.mp hw
    have step : L (F w) = L w - 4*(L (Pi.single i 1) * w i) := by
      rw [show F w = flip j (flip i w) from rfl, map_flip, map_flip,
        show flip i w j = w j by simp [flip,ne.symm]]
      unfold P at hp
      linarith only [hp]
    have ht := ok _ (mem_filter.mp hv).1
    rw [step] at ht
    rcases hi.times (mem_cube.mp (he hc) i) with h|h <;>
      rcases ok w hc with g|g <;> norm_num [IsSign,h,g] at ht
  have bound := card_le_card inside
  rw [card_union_of_disjoint disj,card_image_of_injective _
    ((flip_inj j).comp (flip_inj i))] at bound
  change 4 * #B ≤ _
  omega

/-- Specialization to a basis indexed by the subtype of chosen columns. -/
theorem quarter_basis (S : System) (L : (S.basis.U → ℝ) →ₗ[ℝ] ℝ)
    (f : S.I → ℝ) (hf : f ∈ S.B) (e : ∀ k, f k = L (rowEval S.basis.U k))
    {i j : S.basis.U} (ne : i ≠ j)
    (hi : IsSign (L (Pi.single i 1))) (hj : IsSign (L (Pi.single j 1))) :
    4 * (S.codes.filter fun v => L (Pi.single i 1) * v i = L (Pi.single j 1) * v j).card ≤
      2 ^ S.rank := by
  have ok : ∀ v ∈ S.codes, IsSign (L v) := by
    intro v hv
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    rw [← e k]
    exact S.signs f hf _
  have h := quarter S.code_signed L ok ne
  rw [show (fun a b : S.basis.U => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq S.basis.U) from Subsingleton.elim _ _] at h
  simpa only [card_cube, Fintype.card_coe, S.basis_size] using h hi hj

end SignProjection.Length
