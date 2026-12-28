module

public import Review.BinaryProductProof.LongRange

@[expose] public section

/-!
# Closest-pair estimates without saturation

Each doubled restriction already has a lift taking value one at the
distinguished changed row. The one-dimensional kernel makes the
difference between that lift and the padded restriction independent
of the choice of restriction. Thus distances in the doubled family
are distances in the original column set.
-/

noncomputable section
namespace SignProjection.Length

open Finset Hierarchy Spectrum Module
open scoped Classical

variable {D : Cut} {h : ℕ}

/-- Normalize the lift using the positive half of the defining intersection. -/
private lemma normalized_lift {v : ↥(D.sᶜ : Finset D.S.I) → ℝ} (hv : v ∈ D.X) :
    ∃ z : LinearMap.ker (projection D.sᶜ D.S.B),
      z.val.val D.i = 1 ∧ pad D.sᶜ v + z.val.val ∈ D.S.B := by
  obtain ⟨f,hf,he⟩ := mem_image.mp (mem_inter.mp hv).1
  obtain ⟨hf,one⟩ := mem_filter.mp hf
  have mem := (space D.S.B).sub_mem (Submodule.subset_span hf) (D.paired_pad hv)
  have zero : restrict D.sᶜ (f - pad D.sᶜ v) = 0 := by
    rw [map_sub,he,restrict_pad,sub_self]
  refine ⟨⟨⟨_,mem⟩,LinearMap.mem_ker.mpr zero⟩,?_,?_⟩
  · change (f - pad D.sᶜ v) D.i = 1
    rw [Pi.sub_apply,one,pad_off _ (by simp [D.hi]),sub_zero]
  · change pad D.sᶜ v + (f - pad D.sᶜ v) ∈ D.S.B
    rwa [add_comm,sub_add_cancel]

private lemma common_contrast (rank : D.S.rank ≤ h+1) (proj : D.agree.rank = h) :
    ∃ z : D.S.I → ℝ, ∀ v ∈ D.X, pad D.sᶜ v + z ∈ D.S.B := by
  let K := LinearMap.ker (projection D.sᶜ D.S.B)
  have dimK : finrank ℝ K = 1 := by
    have null : D.agree.rank + finrank ℝ K = D.S.rank := rank_nullity _ _
    have drop : D.agree.rank < D.S.rank := D.minimal.drop
    omega
  obtain ⟨v,hv⟩ := D.X_ne
  obtain ⟨z,hz,_⟩ := normalized_lift hv
  have nz : z ≠ 0 := fun eq => one_ne_zero (hz.symm.trans
    (congrArg (fun u : K => u.val.val D.i) eq))
  have span := (finrank_eq_one_iff_of_ne_zero z nz).mp dimK
  refine ⟨z.val.val,fun w hw => ?_⟩
  obtain ⟨u,hu,mem⟩ := normalized_lift hw
  have in_span : u ∈ Submodule.span ℝ {z} := by rw [span]; exact Submodule.mem_top
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp in_span
  have e : c * z.val.val D.i = u.val.val D.i :=
    congrArg (fun t : K => t.val.val D.i) hc
  rw [hz,hu,mul_one] at e
  rw [e,one_smul] at hc
  rwa [hc]

/-- A closest pair of oriented doubled restrictions disagrees on at
most half the agreement rows. Its normalized lifts have that distance. -/
private lemma double_ratio (rank : D.S.rank ≤ h+1) (proj : D.agree.rank = h)
    (many : 2 ≤ D.x) : 2*D.a₁ ≤ D.a₀ := by
  have size : 2 < #D.X := by rw [D.x_count]; omega
  obtain ⟨t,ht⟩ := exists_closest size
  have small := ht.small D.X_signs D.X_closed size
  simp only [card_compl,Fintype.card_coe,D.a₀_count] at small
  obtain ⟨v,hv,w,hw,ne,eq⟩ := ht.attained
  obtain ⟨z,lift⟩ := common_contrast rank proj
  have diff : pad D.sᶜ v + z ≠ pad D.sᶜ w + z := by
    intro e
    have he := congrArg (restrict D.sᶜ) (add_right_cancel e)
    rw [restrict_pad,restrict_pad] at he
    exact ne he
  have sub : disagreements (pad D.sᶜ v + z) (pad D.sᶜ w + z) ⊆ t.image Subtype.val := by
    intro i hi
    have e := (mem_disagreements _ _ _).mp hi
    by_cases kept : i ∈ D.sᶜ
    · rw [eq]
      refine mem_image.mpr ⟨⟨i,kept⟩,(mem_disagreements _ _ _).mpr ?_,rfl⟩
      exact fun he => e (by simp [pad_at _ kept,he])
    · exact (e (by simp [pad_off _ kept])).elim
  have le := (D.minimal.least _ (lift v hv) _ (lift w hw) diff).trans
    ((card_le_card sub).trans card_image_le)
  rw [D.a₁_count] at le
  omega

/-- On the agreement rows, the evaluations on the paired family and
on a complement in the projection determine the entire original row. -/
private lemma record_bound (E : Complement D.X (project D.sᶜ D.S.B)) :
    D.a₀ ≤ D.M * 2^(#E.U) := by
  let record (i : ↥(D.sᶜ : Finset D.S.I)) := (rowEval D.X i,rowEval E.U i)
  have inj : Function.Injective record := by
    intro i j eq
    have hx : rowEval D.X i = rowEval D.X j := congrArg Prod.fst eq
    have hu : rowEval E.U i = rowEval E.U j := congrArg Prod.snd eq
    apply D.agree.sep
    intro f hf
    obtain ⟨L,g,hg,he⟩ := E.represent hf
    rw [he i,he j,hu,Cut.Frame.same_in_span hx hg]
  have bound := card_le_card_of_injOn record (s := univ) (t := rows D.X ×ˢ cube E.U)
    (fun i _ => mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),
      mem_cube.mpr fun j => D.agree.signs _ (E.sub j.property) i⟩) inj.injOn
  rw [card_univ,Fintype.card_coe,D.a₀_count,card_product,D.M_count,card_cube,
    Fintype.card_coe,mul_assoc] at bound
  omega

/-- Both projection size bounds and both product comparisons hold
before any addition of columns to the system. -/
theorem geometry (hs : 5 ≤ h) (rank : D.S.rank ≤ h+1) (proj : D.agree.rank = h) :
    Geometry D h := by
  obtain ⟨E⟩ := complete D.X_subset
  have size : #E.U + D.p = D.agree.rank := E.size
  rw [proj] at size
  refine ⟨?_,?_,double_ratio rank proj,?_⟩
  · have le := card_le_card (E.within D.X_subset (closed_project D.sᶜ D.S.closed))
    rw [E.many D.X_closed,D.x_count,D.c_count,D.c_eq] at le
    omega
  · have le : D.p + D.change.rank ≤ D.S.rank := D.minimal.both_rank D.S.signs D.i
    have cap := D.change.a_bound.trans (Nat.pow_le_pow_right (by decide)
      (show D.change.rank ≤ h-D.p+1 by omega))
    rw [pow_succ] at cap
    change D.change.a ≤ _
    omega
  · have cap : 2*(D.x*D.M) ≤ D.p*2^D.p := D.pairs.zero_bound D.p_eq.le
    have exp : 2^D.p * 2^(#E.U) = 2*H h := by
      rw [← pow_add,add_comm,size,pow_step (by omega : 1 ≤ h)]
      exact Nat.mul_comm _ _
    nlinarith only [Nat.mul_le_mul_left D.x (record_bound E),
      Nat.mul_le_mul_right (2^(#E.U)) cap,congrArg (D.p * ·) exp]

end SignProjection.Length
end
