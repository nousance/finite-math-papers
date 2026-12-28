module

public import Review.BinaryProductProof.SpectrumKernel
public import Review.BinaryProductProof.SpectrumSlots

@[expose] public section

/-!
# Forcing the phases on exceptional rows

After removing the column phases, the two columns in a pair sum to
zero on the ordinary rows and agree at the distinguished row. Minimality
of the deletion makes these sums identical and nonzero on every
exceptional row. A second exceptional row must therefore differ in the
single unpaired column after its row phase is removed.
-/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy Labels
open scoped Classical

section

variable {I J : Type} [Fintype I] {h : ℕ} {E : Finset I} {A : Matrix I J ℝ} {z : I}
  {u : Code E J h}

private def column (A : Matrix I J ℝ) (u : Code E J h) (j : J) : I → ℝ :=
  fun i => turn (u.cs j) (A i j)

private lemma column_mem (A : Matrix I J ℝ) (u : Code E J h) (j : J) :
    column A u j ∈ Submodule.span ℝ (Set.range A.col) := by
  have hm : A.col j ∈ Submodule.span ℝ (Set.range A.col) :=
    Submodule.subset_span (Set.mem_range_self _)
  unfold column
  cases u.cs j
  · exact hm
  · exact Submodule.neg_mem _ hm

private lemma restore {i : I} {j : J} {x : ℝ} (e : column A u j i = x) :
    A i j = turn (u.cs j) x := by
  rw [← e,column,turn_twice]

private lemma anchor_value (hz : z ∈ E) (f : Fits A z u) (j : J) :
    column A u j z = turn (u.rs z) 1 := by
  rw [column,← f.1 j,u.inside z hz,turn_twice,rel,ite_eq_left (.inl rfl)]
  rfl

private lemma cancel_off (f : Fits A z u) {j k : J}
    (same : (u.slot k).1 = (u.slot j).1) (flip : (u.slot k).2 = !(u.slot j).2)
    (i : I) (hi : i ∉ E) : (column A u j + column A u k) i = 0 := by
  let a : Outside E := ⟨i,mem_compl.mpr hi⟩
  change turn (u.cs j) (A a.val j) + turn (u.cs k) (A a.val k) = 0
  rw [← f.2 a j,← f.2 a k,u.outside,u.outside,turn_twice,turn_twice,same,flip]
  cases u.rs a.val <;> cases (u.slot j).2 <;> simp [turn]

end

variable {I J : Type} [Fintype I] [Fintype J] {h : ℕ} {E : Finset I} {A : Matrix I J ℝ}
  {z : I} {u : Code E J h}

private lemma column_sign (p : High A h) (u : Code E J h) (j : J) (i : I) :
    IsSign (column A u j i) := turn_sign _ (p.signs i j)

/-- A pair sum supported on E cannot vanish at any member of E. -/
private lemma pair_sum (p : High A h) (m : Minimal A E) (hz : z ∈ E)
    (f : Fits A z u) {j : J} (hj : Paired u.slot j) :
    ∃ v ∈ Submodule.span ℝ (Set.range A.col), (∀ i ∉ E, v i = 0) ∧
      ∀ i ∈ E, v i = 2 * column A u j i := by
  obtain ⟨k,same,flip,_⟩ := mate _ hj
  have mem := Submodule.add_mem _ (column_mem A u j) (column_mem A u k)
  have off := cancel_off f same flip
  refine ⟨_,mem,off,fun i hi => ?_⟩
  rcases (column_sign p u k i).eq_or_neg (column_sign p u j i) with he|he
  · rw [Pi.add_apply,he,two_mul]
  · have zero := m.determined hi mem off (by rw [Pi.add_apply,he,add_neg_cancel])
    have e := congrFun zero z
    rw [Pi.add_apply,anchor_value hz f,anchor_value hz f,Pi.zero_apply] at e
    exact ((Witness.turn_sign (u.rs z)).ne_neg (eq_neg_of_add_eq_zero_left e)).elim

private lemma paired_value (p : High A h) (m : Minimal A E) (hz : z ∈ E)
    (f : Fits A z u) {j k : J} (hj : Paired u.slot j) (hk : Paired u.slot k)
    {i : I} (hi : i ∈ E) : column A u j i = column A u k i := by
  obtain ⟨v,hv,off,ev⟩ := pair_sum p m hz f hj
  obtain ⟨w,hw,off',ew⟩ := pair_sum p m hz f hk
  have e : v - w = 0 := by
    apply m.determined hz (Submodule.sub_mem _ hv hw)
    · intro l hl
      rw [Pi.sub_apply,off l hl,off' l hl,sub_self]
    · rw [Pi.sub_apply,ev z hz,ew z hz,anchor_value hz f,anchor_value hz f,sub_self]
  have eq := congrFun (sub_eq_zero.mp e) i
  rw [ev i hi,ew i hi] at eq
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) eq

/-- A constant row after column reorientation has the anchor's type. -/
private lemma only_anchor (p : High A h) (hz : z ∈ E) (f : Fits A z u)
    {i : I} {b : Bool} (constant : ∀ j, column A u j i = turn b 1) : i = z := by
  have eq : (b,i) = (u.rs z,z) := by
    apply p.row.unique
    intro j
    change turn b (A i j) = turn (u.rs z) (A z j)
    rw [restore (constant j),restore (anchor_value hz f j),turn_order b,turn_twice,
      turn_order (u.rs z),turn_twice]
  exact congrArg Prod.snd eq

/-- With all slots occupied the exceptional row is unique. In either
case its phase and the phase of any second exceptional row are forced. -/
theorem exceptional (p : High A h) (small : E.card ≤ 2) (m : Minimal A E)
    (hz : z ∈ E) (u : Code E J h) (f : Fits A z u) :
    (Fintype.card J = 2*h → E.card = 1) ∧
    ∀ i ∈ E, ∃! b : Bool, ∀ j, A i j = turn (u.cs j) (turn b (turn (rel u.slot z i j) 1)) := by
  obtain ⟨k,hk⟩ := paired_exists u.slot p.size p.sizes.1
  have bit (i : I) : ∃ b : Bool, column A u k i = turn b 1 := by
    rcases column_sign p u k i with he|he
    · exact ⟨false,he⟩
    · exact ⟨true,he⟩
  have anchor (i : I) (same : ∀ j, column A u j i = column A u k i) : i = z := by
    obtain ⟨b,hb⟩ := bit i
    exact only_anchor p hz f (b := b) (fun j => (same j).trans hb)
  constructor
  · intro full
    have all (i : I) (hi : i ∈ E) : i = z :=
      anchor i (fun j => paired_value p m hz f (paired_all u.slot full j) hk hi)
    rcases small.eq_or_lt with two|one
    · obtain ⟨i,hi,l,hl,ne⟩ := one_lt_card.mp (show 1 < E.card by omega)
      exact (ne ((all i hi).trans (all l hl).symm)).elim
    · have := card_pos.mpr (show E.Nonempty from ⟨z,hz⟩)
      omega
  intro i hi
  obtain ⟨b,hb⟩ := bit i
  refine ⟨b,fun j => restore ?_,?_⟩
  · unfold rel
    split
    · next he =>
        rcases he with rfl|hj
        · rw [anchor_value hz f j,← anchor_value hz f k]
          exact hb
        · exact (paired_value p m hz f hj hk hi).trans hb
    · next he =>
        obtain ⟨ne,single⟩ := not_or.mp he
        have diff : column A u j i ≠ column A u k i := by
          intro eq
          apply ne
          apply anchor
          intro l
          by_cases hl : Paired u.slot l
          · exact paired_value p m hz f hl hk hi
          · rw [single_unique u.slot p.sizes.1 hl single]
            exact eq
        rw [sign_neg_of_ne (column_sign p u j i) (column_sign p u k i) diff,hb]
        cases b <;> rfl
  · intro b' he
    have e := he k
    rw [rel,ite_eq_left (.inr hk)] at e
    have hb' : column A u k i = turn b' 1 := by
      rw [column,e,turn_twice]
      rfl
    exact Witness.turn_inj (hb'.symm.trans hb)

end SignProjection.Spectrum
end
