module

public import Review.BinaryProductProof.LongRange
public import Review.BinaryProductProof.ModelTransport

@[expose] public section

/-!
# Returning from signed systems to projective column distances

Delete a row of the matrix only if both of its orientations were deleted
from the system. A signed collision then descends to a projective one.
Since a row survives, opposite orientations of the same column cannot
collide. Thus both orientations of each isolated column remain isolated.
-/

noncomputable section
namespace SignProjection.Length

open Finset Hierarchy Spectrum
open scoped Classical

/-- Counting both orientations gives an upper bound on the original labels. -/
private lemma count_both {I K : Type} (f : Bool × I → K) (inj : Function.Injective f)
    (E : Finset I) (F : Finset K) (mem : ∀ i ∈ E, ∀ b, f (b,i) ∈ F) :
    2 * #E ≤ #F := by
  rw [← Fintype.card_bool, ← card_univ, ← card_product]
  refine card_le_card_of_injOn f ?_ inj.injOn
  rintro ⟨b,i⟩ hi
  exact mem i (mem_product.mp hi).2 b

private lemma bit_turn (b : Bool) (x : ℝ) : Model.bit b * x = turn b x := by
  cases b <;> simp [Model.bit, turn]

section

variable {I J : Type} [Fintype I] {S : System} {A : Matrix I J ℝ}
  {E : Finset I} {F : Finset S.I}
  {u : S.I ≃ (Bool × I)} {v : S.B ≃ (Bool × J)}
  (table : ∀ i j, Model.signedTable A (u i) (v j) = Model.value S i j)
  (keep : ∀ i ∉ E, ∃ b, u.symm (b,i) ∉ F)

include table keep

omit [Fintype I] in
private lemma project_agreement {p q : Bool × J}
    (eq : restrict Fᶜ (v.symm p).val = restrict Fᶜ (v.symm q).val) :
    ∀ i ∉ E, turn p.1 (A i p.2) = turn q.1 (A i q.2) := by
  intro i hi
  obtain ⟨b,hb⟩ := keep i hi
  have e := congrFun eq ⟨u.symm (b,i),mem_compl.mpr hb⟩
  change Model.value S (u.symm (b,i)) (v.symm p) =
    Model.value S (u.symm (b,i)) (v.symm q) at e
  rw [← table, ← table, u.apply_symm_apply, v.apply_symm_apply, v.apply_symm_apply] at e
  simp only [Model.signedTable, bit_turn] at e
  have h := congrArg (turn b) e
  rw [Labels.turn_twice, Labels.turn_twice] at h
  exact h

private lemma isolated_both (sgn : ∀ i j, IsSign (A i j)) (survive : ∃ i, i ∉ E)
    (j : J) (alone : ¬ ∃ k, k ≠ j ∧ Labels.Same (remaining A E).transpose j k)
    (s : Bool) : (v.symm (s,j)).val ∈ lonely S F := by
  refine mem_filter.mpr ⟨(v.symm _).property, ?_⟩
  intro g hg eq
  obtain ⟨q,hq⟩ := v.symm.surjective ⟨g,hg⟩
  have val : (v.symm q).val = g := congrArg Subtype.val hq
  rw [← val] at eq ⊢
  have agree := project_agreement table keep eq
  have label : q.2 = j := by
    by_contra ne
    refine alone ⟨q.2, ne, s ^^ q.1, fun i => ?_⟩
    change A i.val j = turn (s ^^ q.1) (A i.val q.2)
    rw [← Labels.turn_product, agree i.val (mem_compl.mp i.property), Labels.turn_twice]
  have same : q.1 = s := by
    obtain ⟨i,hi⟩ := survive
    have e : turn q.1 (A i q.2) = turn s (A i j) := agree i hi
    rw [label] at e
    have sn := (sgn i j).ne_neg
    cases hq : q.1 <;> cases s <;> simp [turn,hq] at e ⊢
    · exact sn e
    · exact sn e.symm
  rw [show q = (s,j) from Prod.ext same label]

end

/-- Convert a common deletion in a signed system into a common row deletion
with at most half as many isolated projective columns. -/
theorem to_rows {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {t : ℕ}
    (A : Matrix I J ℝ) (sgn : ∀ i j, IsSign (A i j)) (hr : Reduced A.row)
    (hc : Reduced A.col) (pos : 1 ≤ t) (hsize : 2^(t-1) < Fintype.card I)
    (hyp : ∀ S : System, S.a = Fintype.card I → S.b = Fintype.card J →
      S.rank ≤ A.rank → Covered S t) :
    ∃ E : Finset I, E.card ≤ 2^(t-1) ∧
      (Finset.univ.filter fun j =>
        ¬ ∃ k, k ≠ j ∧ Labels.Same (remaining A E).transpose j k).card ≤ t-1 := by
  obtain ⟨S,ha,hb,rank,u,v,table⟩ := Model.realize_table A sgn hr hc
  obtain ⟨F,small,few⟩ := hyp S ha hb rank
  let E := univ.filter fun i : I => ∀ b : Bool, u.symm (b,i) ∈ F
  have size : #E ≤ 2^(t-1) := by
    have both := count_both u.symm u.symm.injective E F (fun _ hi => (mem_filter.mp hi).2)
    rw [pow_step pos] at small
    omega
  have keep (i : I) (hi : i ∉ E) : ∃ b, u.symm (b,i) ∉ F := by
    by_contra! all
    exact hi (mem_filter.mpr ⟨mem_univ _,all⟩)
  have survive : ∃ i, i ∉ E := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(Eᶜ) by rw [card_compl]; omega)
    exact ⟨i,mem_compl.mp hi⟩
  refine ⟨E,size,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  refine le_trans (count_both (fun q : Bool × J => (v.symm q).val)
    (fun _ _ he => v.symm.injective (Subtype.ext he)) _ _ ?_) few
  exact fun j hj => isolated_both table keep sgn survive j (mem_filter.mp hj).2

/-- A projective collision kills the nonzero difference of two oriented columns. -/
theorem collisions_drop {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℝ}
    (hc : Reduced A.col) (E : Finset I) {j k : J} (ne : k ≠ j)
    (same : Labels.Same (remaining A E).transpose j k) : Drops A E := by
  obtain ⟨b,e⟩ := same
  let V := Submodule.span ℝ (Set.range A.col)
  let L := (restrict Eᶜ).domRestrict V
  have mem (l : J) : A.col l ∈ V := Submodule.subset_span (Set.mem_range_self l)
  let x : V := ⟨A.col j,mem j⟩
  let y : V := ⟨fun i => turn b (A i k), by
    cases b
    · exact mem k
    · exact V.neg_mem (mem k)⟩
  have diff : x ≠ y := by
    intro he
    have eq : (false,j) = (b,k) :=
      hc.unique (false,j) (b,k) (fun i => congrFun (congrArg Subtype.val he) i)
    exact ne (congrArg Prod.snd eq.symm)
  have agree : L x = L y := funext e
  have nonzero : Module.finrank ℝ (LinearMap.ker L) ≠ 0 := by
    intro zero
    exact diff (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp zero) agree)
  have image : LinearMap.range L = Submodule.span ℝ (Set.range (remaining A E).col) := by
    unfold L V
    rw [LinearMap.range_domRestrict, Submodule.map_span, ← Set.range_comp]
    rfl
  have null := L.finrank_range_add_finrank_ker
  rw [image, Matrix.finrank_span_range_col, show Module.finrank ℝ V = A.rank from
    A.finrank_span_range_col] at null
  unfold Drops
  omega

end SignProjection.Length
end
