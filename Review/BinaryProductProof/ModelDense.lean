module

public import Review.BinaryProductProof.ModelBase

@[expose] public section

/-! # The canonical table in the dense equality case

A paired restriction gains a final bit from the sign of the contrast.
The isolated points are the two signs of each remaining frame column.
Restriction distinguishes the two kinds, so the column count forces
coverage. Row separation then certifies that the resulting tests are
distinct, and equality of the row count gives every test.
-/

noncomputable section
namespace SignProjection.Model
open Finset
open scoped Classical

namespace Dense
variable {D : Cut} (F : D.Frame) (u : (Fin D.p → Bool) ≃ D.X)
    (e : Fin F.w ≃ F.E.U)

private def ordinary (x : Fin (D.p+1) → Bool) : D.S.B :=
  ⟨pad D.sᶜ (u (x ∘ Fin.castSucc)).val + bit (x (Fin.last D.p)) • F.z, by
    rcases bit_sign (x (Fin.last D.p)) with h|h
    · rw [h, one_smul]
      exact F.with_contrast (u _).property
    · rw [h, neg_one_smul]
      simpa [add_comm] using D.S.closed _
        (F.with_contrast (D.X_closed _ (u (x ∘ Fin.castSucc)).property))⟩

private def isolated (q : Fin F.w × Bool) : D.S.B :=
  ⟨bit q.2 • F.lift (e q.1), by
    rcases bit_sign q.2 with h|h
    · rw [h, one_smul]
      exact F.has _
    · rw [h, neg_one_smul]
      exact D.S.closed _ (F.has _)⟩

private lemma ordinary_off (x : Fin (D.p+1) → Bool) :
    restrict D.sᶜ (ordinary F u x).val = (u (x ∘ Fin.castSucc)).val := by
  rw [ordinary, map_add, restrict_pad, map_smul, F.zero, smul_zero, add_zero]

private lemma ordinary_on (x : Fin (D.p+1) → Bool) {i : D.S.I} (hi : i ∈ D.s) :
    (ordinary F u x).val i = bit (x (Fin.last D.p)) * F.z i := by
  simp only [ordinary, Pi.add_apply, pad_off _ (show i ∉ D.sᶜ by simpa), zero_add,
    Pi.smul_apply, smul_eq_mul]

private lemma isolated_off (q : Fin F.w × Bool) :
    restrict D.sᶜ (isolated F e q).val = bit q.2 • (e q.1).val := by
  rw [isolated, map_smul, F.section_eq]

private lemma points_inj :
    Function.Injective (Sum.elim (ordinary F u) (isolated F e)) := by
  refine Sum.elim_injective.mpr ⟨?_, ?_, ?_⟩
  · intro x y h
    have hr := congrArg (fun c : D.S.B => restrict D.sᶜ c.val) h
    change restrict D.sᶜ (ordinary F u x).val = restrict D.sᶜ (ordinary F u y).val at hr
    rw [ordinary_off, ordinary_off] at hr
    have hxy : x ∘ Fin.castSucc = y ∘ Fin.castSucc := u.injective (Subtype.ext hr)
    funext i
    refine Fin.lastCases ?_ (fun j => congrFun hxy j) i
    apply bit_inj
    apply mul_right_cancel₀ (sign_ne_zero (F.sign _ D.hi))
    rw [← ordinary_on F u x D.hi, ← ordinary_on F u y D.hi, h]
  · rintro ⟨i,b⟩ ⟨j,c⟩ h
    have hr := (isolated_off F e (i,b)).symm.trans
      ((congrArg (fun t : D.S.B => restrict D.sᶜ t.val) h).trans (isolated_off F e (j,c)))
    cases b <;> cases c <;> simp only [bit, Bool.false_eq_true, ↓reduceIte,
      one_smul, neg_one_smul] at hr
    · exact Prod.ext (e.injective (Subtype.ext hr)) rfl
    · exact (F.E.unique _ (e j).property (hr ▸ (e i).property)).elim
    · exact (F.E.unique _ (e i).property (hr.symm ▸ (e j).property)).elim
    · exact Prod.ext (e.injective (Subtype.ext (neg_injective hr))) rfl
  · intro x q h
    have hr := (ordinary_off F u x).symm.trans
      ((congrArg (fun t : D.S.B => restrict D.sᶜ t.val) h).trans (isolated_off F e q))
    have hx : bit q.2 • (e q.1).val ∈ D.X := hr ▸ (u (x ∘ Fin.castSucc)).property
    apply F.E.avoid _ (e q.1).property
    rcases bit_sign q.2 with hb|hb
    · simpa [hb] using hx
    · simpa [hb] using D.X_closed _ hx

/-- A row reads the extra letter on the cut and a letter of the paired
word off the cut. On isolated points the frame columns supply the signs. -/
private lemma row_test (v : (Fin D.p × Bool) ≃ D.pairs.B)
    (h : ∀ x j, value D.pairs (u x) (v j) = bit (x j.1) * bit j.2) (i : D.S.I) :
    ∃ t : Test (D.p+1) F.w, ∀ a : Point (D.p+1) F.w,
      value D.S i (Sum.elim (ordinary F u) (isolated F e) a) = entry a t := by
  choose b hb using fun j => bit_surj (D.S.signs _ (F.has (e j)) i)
  suffices ∃ j : Fin (D.p+1) × Bool, ∀ x : Fin (D.p+1) → Bool,
      (ordinary F u x).val i = bit (x j.1) * bit j.2 by
    obtain ⟨j, hj⟩ := this
    refine ⟨(j,b), ?_⟩
    rintro (x|q)
    · exact hj x
    · change bit q.2 * F.lift (e q.1) i = bit q.2 * bit (b q.1)
      rw [hb]
  by_cases hi : i ∈ D.s
  · obtain ⟨c, hc⟩ := bit_surj (F.sign i hi)
    exact ⟨(Fin.last D.p, c), fun x => by rw [ordinary_on F u x hi, hc]⟩
  let l : ↥(D.sᶜ : Finset D.S.I) := ⟨i, mem_compl.mpr hi⟩
  let r : D.pairs.B := ⟨rowEval D.X l, mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨j, hj⟩ := v.surjective r
  refine ⟨(j.1.castSucc, j.2), fun x => ?_⟩
  have hv := h (x ∘ Fin.castSucc) j
  rw [hj] at hv
  exact (congrFun (ordinary_off F u x) l).trans hv

end Dense

/-- At the dense equality parameters, the original columns are the
points and the original rows are the tests of the canonical table. -/
theorem reverse_dense {D : Cut} (F : D.Frame) (hs : 1 ≤ D.p) (hm : D.M = D.p)
    (hx : 2*D.x = 2^D.p) (hy : D.y = F.w) (ha : D.S.a = (D.p+1)*2^F.w) :
    Reverse D.S (D.p+1) F.w := by
  have hp : D.pairs.a = Hierarchy.H D.p := by
    rw [Hierarchy.pow_step hs] at hx
    change D.x = 2^(D.p-1)
    omega
  obtain ⟨u,v,h⟩ := oriented_rows D.pairs hs hp hm
  let e : Fin F.w ≃ F.E.U := (Finset.equivFinOfCardEq (show #F.E.U = F.w from rfl)).symm
  let f : Point (D.p+1) F.w → D.S.B := Sum.elim (Dense.ordinary F u) (Dense.isolated F e)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨Dense.points_inj F u e, ?_⟩
    rw [card_points, Fintype.card_coe, D.S.card_b, D.b_eq, hx, hy, pow_succ]
    ring
  choose t ht using Dense.row_test F u e v h
  have hinj : Function.Injective t := by
    intro i j hij
    apply D.S.sep
    intro g hg
    obtain ⟨a, hga⟩ := hf.2 ⟨g,hg⟩
    change value D.S i ⟨g,hg⟩ = value D.S j ⟨g,hg⟩
    rw [← hga]
    exact (ht i a).trans (by rw [hij]; exact (ht j a).symm)
  have ht' : Function.Bijective t := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [D.S.card_a, ha, card_tests]⟩
  let tests := Equiv.ofBijective t ht'
  refine ⟨Equiv.ofBijective f hf, tests.symm, fun a b => ?_⟩
  exact (ht (tests.symm b) a).trans (congrArg (entry a) (tests.apply_symm_apply b))

end SignProjection.Model
