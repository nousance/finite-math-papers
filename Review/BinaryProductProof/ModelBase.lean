module

public import Review.BinaryProductProof.Model
public import Review.BinaryProductProof.GramBound

@[expose] public section

/-!
# The cube with no isolated points

Choose one orientation of each test and evaluate the points on these
representatives. Separation embeds the points in the Boolean cube.
At equality their number forces every word of the cube to occur.
-/

noncomputable section
namespace SignProjection.Model

open Finset
open scoped Classical

private lemma oriented_tests (S : System) {s : ℕ} (hb : S.b = s) :
    ∃ v : (Fin s × Bool) ≃ S.B, ∀ i j,
      value S i (v j) = value S i (v (j.1,false)) * bit j.2 := by
  obtain ⟨C,sub,len,opp⟩ := S.orient
  let e : Fin s ≃ C := (Finset.equivFinOfCardEq (len.trans hb)).symm
  let f : Fin s × Bool → S.B := fun p =>
    if p.2 then ⟨-(e p.1).val,S.closed _ (sub (e p.1).property)⟩
    else ⟨(e p.1).val,sub (e p.1).property⟩
  have inj : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    have eq := congrArg (fun z : S.B => z.val) h
    cases b <;> cases c <;> simp [f] at eq
    · exact Prod.ext eq rfl
    · exact (opp _ (e j).property (eq ▸ (e i).property)).elim
    · exact (opp _ (e i).property (eq.symm ▸ (e j).property)).elim
    · exact Prod.ext eq rfl
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨inj,by simp [S.card_b,hb,Nat.mul_comm]⟩
  refine ⟨Equiv.ofBijective f bij,?_⟩
  rintro i ⟨j,b⟩
  change value S i (f (j,b)) = value S i (f (j,false)) * bit b
  cases b <;> simp [value,f,bit]

/-- The signed incidence table at the cube endpoint, with neither side
quotiented by antipodes. -/
theorem oriented_rows (S : System) {s : ℕ} (hs : 1 ≤ s)
    (ha : S.a = Hierarchy.H s) (hb : S.b = s) :
    ∃ (u : (Fin s → Bool) ≃ S.I) (v : (Fin s × Bool) ≃ S.B),
      ∀ x i, value S (u x) (v i) = bit (x i.1) * bit i.2 := by
  obtain ⟨v,hv⟩ := oriented_tests S hb
  choose w hw using fun (i : S.I) (j : Fin s) =>
    bit_surj (S.signs _ (v (j,false)).property i)
  have read (i : S.I) (j : Fin s × Bool) :
      value S i (v j) = bit (w i j.1) * bit j.2 := by
    rw [hv,hw]
    rfl
  have inj : Function.Injective w := by
    intro i i' eq
    apply S.sep
    intro f hf
    obtain ⟨j,hj⟩ := v.surjective ⟨f,hf⟩
    change value S i ⟨f,hf⟩ = value S i' ⟨f,hf⟩
    rw [← hj,read,read,eq]
  have bij : Function.Bijective w := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨inj,?_⟩
    rw [S.card_a,ha,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      Hierarchy.pow_step hs,Nat.mul_comm]
    rfl
  let u := Equiv.ofBijective w bij
  refine ⟨u.symm,v,fun x i => ?_⟩
  rw [read,show w (u.symm x) = x from u.apply_symm_apply x]

/-- With no isolated points the two sizes force the direct model. -/
theorem direct_zero (S : System) {s : ℕ} (hs : 1 ≤ s)
    (ha : S.a = Hierarchy.H s) (hb : S.b = s) : Direct S s 0 := by
  obtain ⟨u,v,h⟩ := oriented_rows S hs ha hb
  refine ⟨(Equiv.sumEmpty _ _).trans u,(Equiv.prodUnique _ _).trans v,?_⟩
  rintro (x | ⟨i,b⟩) j
  · exact h x j.1
  · exact Fin.elim0 i

end SignProjection.Model
