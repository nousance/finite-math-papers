module

public import Review.BinaryProductProof.LongSharp
public import Review.BinaryProductProof.LongHalf
public import Review.BinaryProductProof.LongQuarter

@[expose] public section

/-!
# The largest feasible separation

Two basis coefficients of absolute value one give two oriented columns
whose disagreement requires equality of the corresponding signed terms.
The quarter bound controls these rows in the full sign cube. Each matrix
row where the closest pair disagrees contributes both orientations to
the signed deletion.
-/

noncomputable section
namespace SignProjection.Length

open Finset Hierarchy Spectrum
open scoped Classical

private lemma basis_mask (D : Cut) {i j : D.S.basis.U} (ne : i ≠ j)
    {α β : ℝ} (si : IsSign α) (sj : IsSign β) :
    #D.s ≤ #(D.S.codes.filter fun v => α * v i = β * v j) := by
  have test (k : D.S.basis.U) {c : ℝ} (sc : IsSign c) : c • k.val ∈ D.S.B := by
    have mem := D.S.basis.sub k.property
    rcases sc with rfl|rfl
    · simpa using mem
    · simpa using D.S.closed _ mem
  let f := α • i.val
  let g := -(β • j.val)
  have hf : f ∈ D.S.B := test i si
  have hg : g ∈ D.S.B := D.S.closed _ (test j sj)
  have diff : f ≠ g := by
    have dist : i.val ≠ j.val := fun e => ne (Subtype.ext e)
    have opp : i.val ≠ -j.val := fun e => D.S.basis.unique _ j.property (e ▸ i.property)
    rcases si with rfl|rfl <;> rcases sj with rfl|rfl <;>
      simp [f,g,dist,opp,neg_eq_iff_eq_neg]
  apply (D.minimal.least f hf g hg diff).trans
  refine card_le_card_of_injOn (rowEval D.S.basis.U) ?_ D.S.code_inj.injOn
  intro x hx
  refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x), ?_⟩
  change α * i.val x = β * j.val x
  have e := sign_neg_of_ne (D.S.signs f hf x) (D.S.signs g hg x)
    ((mem_disagreements x f g).mp hx)
  simpa only [f,g,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,neg_neg] using e

/-- A closest pair disagrees on at most this many projective rows. -/
theorem first_distance {D : Cut} {h : ℕ} (hs : 5 ≤ h) (rank : D.S.rank ≤ h+1)
    (large : h+2 ≤ D.S.b) : D.a₁ ≤ 2^(h-2) := by
  have scale : H h = 2^(h-2) * 2 := pow_step (by omega : 1 ≤ h-1)
  by_cases small : D.S.a ≤ H h
  · have := D.a_eq
    have := D.a_le
    omega
  obtain ⟨i,j,ne,f,hf,L,eval,si,sj⟩ := basis_pair D.S hs rank large (lt_of_not_ge small)
  have cap := quarter_basis D.S L f hf eval ne si sj
  have mask := basis_mask D ne si sj
  rw [D.a₁_count] at mask
  have top := Nat.pow_le_pow_right (by decide : 0 < 2) rank
  rw [pow_succ, show 2^h = H h * 2 from pow_step (by omega), scale] at top
  omega

private lemma unturn {b c : Bool} {x y : ℝ} (e : Model.bit b * x = Model.bit c * y) :
    x = turn (b ^^ c) y := by
  have mul (s : Bool) (t : ℝ) : Model.bit s * t = turn s t := by
    cases s <;> simp [Model.bit, turn]
  rw [mul,mul] at e
  rw [← Labels.turn_product, ← e, Labels.turn_twice]

private lemma separation_le {I J : Type} [Fintype I] {A : Matrix I J ℝ} {l : ℕ}
    (D : Cut) (sgn : ∀ i j, IsSign (A i j)) (safe : Separated A l)
    (u : D.S.I ≃ (Bool × I)) (v : D.S.B ≃ (Bool × J))
    (table : ∀ i j, Model.signedTable A (u i) (v j) = Model.value D.S i j) :
    l ≤ D.a₁ := by
  obtain ⟨f,hf,g,hg,diff,att⟩ := D.minimal.attained
  let p := v ⟨f,hf⟩
  let q := v ⟨g,hg⟩
  have agree (x : D.S.I) (hx : x ∉ D.s) :
      Model.bit p.1 * A (u x).2 p.2 = Model.bit q.1 * A (u x).2 q.2 := by
    apply mul_left_cancel₀ (sign_ne_zero (Model.bit_sign (u x).1))
    change Model.signedTable A (u x) (v ⟨f,hf⟩) = Model.signedTable A (u x) (v ⟨g,hg⟩)
    rw [table,table]
    change f x = g x
    exact of_not_not (fun ne => hx (att.symm ▸ (mem_disagreements x f g).mpr ne))
  have distinct : q.2 ≠ p.2 := by
    intro same
    obtain ⟨x,hx⟩ := D.comp_ne
    have e := agree x (mem_compl.mp hx)
    rw [same] at e
    have side := Model.bit_inj (mul_right_cancel₀ (sign_ne_zero (sgn _ _)) e)
    have eq : p = q := Prod.ext side same.symm
    exact diff (congrArg Subtype.val (v.injective eq))
  let E := univ.filter fun i : I => Model.bit p.1 * A i p.2 ≠ Model.bit q.1 * A i q.2
  have size : 2 * #E ≤ #D.s := by
    rw [← Fintype.card_bool, ← card_univ, ← card_product]
    refine card_le_card_of_injOn u.symm ?_ u.symm.injective.injOn
    intro x hx
    by_contra hn
    have e := agree (u.symm x) hn
    rw [u.apply_symm_apply] at e
    exact (mem_filter.mp (mem_product.mp hx).2).2 e
  have same : Labels.Same (remaining A E).transpose p.2 q.2 := by
    refine ⟨p.1 ^^ q.1, fun i => ?_⟩
    apply unturn
    by_contra hn
    exact mem_compl.mp i.property (mem_filter.mpr ⟨mem_univ _,hn⟩)
  have low : l ≤ #E := le_of_not_gt fun lt => safe E lt p.2 q.2 distinct same
  rw [D.a₁_count] at size
  omega

/-- The pair condition alone limits the protected length. -/
theorem feasible {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℝ} {h l : ℕ}
    (hs : 5 ≤ h) (sgn : ∀ i j, IsSign (A i j)) (hr : Reduced A.row) (hc : Reduced A.col)
    (rank : A.rank ≤ h+1) (large : h+2 ≤ Fintype.card J)
    (order : Fintype.card J ≤ Fintype.card I) (safe : Separated A l) :
    l ≤ 2^(h-2) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S,ha,hb,bound,u,v,table⟩ := Model.realize_table A sgn hr hc
  obtain ⟨D,rfl⟩ := S.has_cut (by omega)
  exact (separation_le D sgn safe u v table).trans
    (first_distance hs (bound.trans rank) (by omega))

end SignProjection.Length
end
