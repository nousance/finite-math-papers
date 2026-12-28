module

public import Review.CubeSectionExtraProof.Description
public import Review.CubeSectionExtraProof.Tests
public import Review.CubeSectionProof.FixedGrowth

@[expose] public section
/-!
# Dense sections as a described family

Bits outside a bounded set of controls occur alone in their tests. The types that tests
can give do not depend on each other, so all multiplicities occur.
-/
noncomputable section
namespace CubeSections.Quasi
open Finset
open scoped Classical

/-- The sets of control assignments that pass a finite system of tests. -/
def testSets (h : ℕ) : Set (Finset (Finset (Fin h))) :=
  {Φ | ∃ (J : Type) (_ : Fintype J) (a : J → Fin h → ℝ) (b : J → ℝ), Φ = univ.filter (accepts a b)}

/-- The types of a bit under a finite system of tests on the controls and that bit. -/
def testKinds (h : ℕ) : Set (Kind h) :=
  {τ | ∃ (J : Type) (_ : Fintype J) (a : J → Fin h → ℝ) (u b : J → ℝ),
    τ = kind (accepts a b) (accepts a (b+u))}

section Owner
variable {h : ℕ} {I J : Type} [Fintype I] (a : J → Fin h → ℝ) (u : J → I → ℝ) (b : J → ℝ)
  (owner : J → Option I)

/-- The type of one bit under the tests that it owns. -/
private def ownKind (i : I) : Kind h :=
  kind (accepts (fun j : {j // owner j = some i} => a j) fun j => b j)
    (accepts (fun j : {j // owner j = some i} => a j) ((fun j : {j // owner j = some i} => b j) + fun j : {j // owner j = some i} => u j i))

private def ownSet : Finset (Finset (Fin h)) :=
  univ.filter (accepts (fun j : {j // owner j = none} => a j) fun j => b j)

private lemma own_count (hu : ∀ j i, u j i ≠ 0 → owner j = some i) :
    #(solutions univ (fun j => Sum.elim (a j) (u j)) b) =
      ∑ x ∈ ownSet a b owner, ∏ i, (ownKind a u b owner i x : ℕ) := by
  rw [solutions_filter,count_sum,ownSet,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have key (y : Finset I) : accepts (fun j => Sum.elim (a j) (u j)) b (x.disjSum y) ↔
      accepts (fun j : {j // owner j = none} => a j) (fun j => b j) x ∧
      (∀ i ∈ y, accepts (fun j : {j // owner j = some i} => a j) ((fun j : {j // owner j = some i} => b j) + fun j : {j // owner j = some i} => u j i) x) ∧
      ∀ i ∉ y, accepts (fun j : {j // owner j = some i} => a j) (fun j => b j) x := by
    have e (j : J) : b j + ∑ i ∈ x.disjSum y, Sum.elim (a j) (u j) i =
        b j + ∑ i ∈ x, a j i + ∑ i ∈ y, u j i := by
      rw [sum_disjSum,← add_assoc]
      rfl
    have ev (j : J) (i : I) (hj : owner j = some i) :
        ∑ l ∈ y, u j l = if i ∈ y then u j i else 0 := by
      rw [← sum_ite_eq' y i (u j)]
      refine sum_congr rfl fun l _ => ?_
      split
      · rfl
      · by_contra h
        have := hu j l h
        rw [hj] at this
        exact absurd (Option.some.inj this).symm ‹_›
    have none (j : J) (hj : owner j = none) : ∑ i ∈ y, u j i = 0 := by
      refine sum_eq_zero fun i _ => ?_
      by_contra h
      rw [hu j i h] at hj
      cases hj
    unfold accepts
    simp only [e,Subtype.forall,Pi.add_apply]
    constructor
    · intro hh
      refine ⟨fun j hj => ?_,fun i hi j hj => ?_,fun i hi j hj => ?_⟩
      · have := hh j
        rwa [none j hj,add_zero] at this
      · have := hh j
        rwa [ev j i hj,ite_eq_left hi,add_right_comm] at this
      · have := hh j
        rwa [ev j i hj,ite_eq_right hi,add_zero] at this
    · rintro ⟨h1,h2,h3⟩ j
      cases hj : owner j with
      | none =>
        rw [none j hj,add_zero]
        exact h1 j hj
      | some i =>
        rw [ev j i hj]
        split
        next hi => rw [add_right_comm]; exact h2 i hi j hj
        next hi => rw [add_zero]; exact h3 i hi j hj
  simp only [key]
  split
  next hx =>
    simp only [hx,true_and]
    rw [free_product (fun i => accepts (fun j : {j // owner j = some i} => a j) (fun j => b j) x)
      (fun i => accepts (fun j : {j // owner j = some i} => a j)
        ((fun j : {j // owner j = some i} => b j) + fun j : {j // owner j = some i} => u j i) x)]
    rfl
  next hx => simp [hx]

end Owner

lemma solutions_equiv {I I' J : Type} [Fintype I] [Fintype I'] (e : I ≃ I') (a : J → I → ℝ)
    (b : J → ℝ) : #(solutions univ a b) = #(solutions univ (fun j => a j ∘ e.symm) b) := by
  refine card_equiv e.finsetCongr fun x => ?_
  simp [accepts]

/-- Dense sections have few controls. -/
theorem section_down {M k q : ℕ} (hq : q ∈ linearSizes k) (hM : 2^k ≤ M*q) :
    q ∈ family (headLimit M) testSets testKinds k := by
  obtain ⟨n,V,o,hV,rfl⟩ := linear_subset k hq
  obtain ⟨I,_,coord,e,he,hI⟩ := project V
  obtain ⟨a,b,eq⟩ := coordinates V o coord e he
  rw [hV] at hI
  rw [eq] at hM ⊢
  obtain ⟨X,_,hX,single⟩ := bounded_head a univ b (by rwa [card_univ,hI])
  let I' := {i // i ∉ X}
  let t : I ≃ Fin #X ⊕ I' :=
    (Equiv.sumCompl (· ∈ X)).symm.trans (Equiv.sumCongr X.equivFin (Equiv.refl _))
  have tr (i : I') : t.symm (.inr i) = i.val := by
    simp only [t,Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Equiv.symm_symm]
    rfl
  let a' (j : Fin n) (i : Fin #X) := a j (t.symm (.inl i))
  let u (j : Fin n) (i : I') := a j i.val
  let owner (j : Fin n) : Option I' :=
    if h : ∃ i, u j i ≠ 0 then some h.choose else none
  have hu (j) (i) (h : u j i ≠ 0) : owner j = some i := by
    have ex : ∃ i, u j i ≠ 0 := ⟨i,h⟩
    unfold owner
    rw [dite_eq_left ex]
    congr 1
    apply Subtype.ext
    refine card_le_one.mp (single j) _ ?_ _ ?_
    · exact mem_support.mpr ⟨by simpa using ex.choose.property,ex.choose_spec⟩
    · exact mem_support.mpr ⟨by simpa using i.property,h⟩
  have split : (fun j => a j ∘ t.symm) = fun j => Sum.elim (a' j) (u j) := by
    ext j i
    rcases i with i|i
    · rfl
    · exact congrArg (a j) (tr i)
  rw [solutions_equiv t,split,own_count a' u b owner hu,group]
  have card : #X + Fintype.card I' = k := by
    have := Fintype.card_congr t
    rwa [Fintype.card_sum,Fintype.card_fin,hI,eq_comm] at this
  refine ⟨#X,hX,_,⟨_,inferInstance,_,_,rfl⟩,_,?_,?_,rfl⟩
  · intro τ hτ
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hτ)
    exact ⟨_,inferInstance,_,_,_,(mem_filter.mp hi).2.symm⟩
  · rw [← card_eq_sum_card_fiberwise fun _ _ => mem_univ _,card_univ]
    exact card

/-- Every described size that is not zero is the size of a section. -/
theorem section_up {H k q : ℕ} (h : q ∈ family H testSets testKinds k) (hq : 0 < q) :
    q ∈ linearSizes k := by
  obtain ⟨h,_,Φ,⟨J₀,_,a₀,b₀,rfl⟩,μ,hμ,rfl,rfl⟩ := h
  let I := Σ τ : Kind h, Fin (μ τ)
  have each (i : I) : i.1 ∈ testKinds h := hμ i.1 (by have := i.2.isLt; omega)
  choose J fJ a u b e using each
  let owner : J₀ ⊕ (Σ i, J i) → Option I := Sum.elim (fun _ => none) fun j => some j.1
  let A : J₀ ⊕ (Σ i, J i) → Fin h → ℝ := Sum.elim a₀ fun j => a j.1 j.2
  let B : J₀ ⊕ (Σ i, J i) → ℝ := Sum.elim b₀ fun j => b j.1 j.2
  let U : J₀ ⊕ (Σ i, J i) → I → ℝ := Sum.elim (fun _ _ => 0) fun j i => if i = j.1 then u j.1 j.2 else 0
  have hU (j) (i) (h : U j i ≠ 0) : owner j = some i := by
    rcases j with j|j
    · exact (h rfl).elim
    · by_contra hn
      refine h (ite_eq_right fun he => hn ?_)
      rw [he]
      rfl
  have count := own_count A U B owner hU
  have s1 : ownSet A B owner = univ.filter (accepts a₀ b₀) := by
    ext x
    simp only [ownSet,mem_filter,mem_univ,true_and,accepts,Subtype.forall]
    constructor
    · intro hh j
      exact hh (.inl j) rfl
    · rintro hh (j|j) hj
      · exact hh j
      · cases hj
  have s2 (i : I) : ownKind A U B owner i = i.1 := by
    refine Eq.trans ?_ (e i).symm
    unfold ownKind
    congr 1
    · ext x
      simp only [accepts,Subtype.forall]
      constructor
      · intro hh j
        exact hh (.inr ⟨i,j⟩) rfl
      · rintro hh (j|⟨l,j⟩) hj
        · cases hj
        · cases Option.some.inj hj
          exact hh j
    · ext x
      simp only [accepts,Subtype.forall,Pi.add_apply]
      constructor
      · intro hh j
        simpa [A,U,B] using hh (.inr ⟨i,j⟩) rfl
      · rintro hh (j|⟨l,j⟩) hj
        · cases hj
        · cases Option.some.inj hj
          simpa [A,U,B] using hh j
  have eq : #(solutions univ (fun j => Sum.elim (A j) (U j)) B) =
      weight (univ.filter (accepts a₀ b₀)) μ := by
    rw [count,s1]
    unfold weight
    refine sum_congr rfl fun x _ => ?_
    simp only [s2]
    rw [Fintype.prod_sigma]
    simp
  have := of_affine (fun j => Sum.elim (A j) (U j)) B
  rw [eq,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma] at this
  simp only [Fintype.card_fin] at this
  exact linear_of_pos this hq

/-- The number of dense sizes of sections is eventually quasi-polynomial. -/
theorem sections_quasi {α : ℝ} (hα : 0 < α) : IsQuasi fun k => ((linearTail k α).ncard : ℚ) := by
  obtain ⟨M,hM⟩ := exists_nat_ge (1/α)
  have hM : 1 ≤ M*α := (div_le_iff₀ hα).mp hM
  refine family_quasi (H := headLimit M) (𝓕 := testSets) (𝓖 := testKinds) (α := α)
    (fun k => linear_finite k α) fun k n => ?_
  constructor
  · rintro ⟨h,hn⟩
    refine ⟨section_down h ?_,hn⟩
    have : (2:ℝ)^k ≤ M*n := by
      have h2 : (0:ℝ) ≤ 2^k := by positivity
      calc
        (2:ℝ)^k ≤ (M*α)*2^k := le_mul_of_one_le_left h2 hM
        _ = M*(α*2^k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
    exact_mod_cast this
  · rintro ⟨h,hn⟩
    refine ⟨section_up h ?_,hn⟩
    have : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this

theorem sections_mono (α : ℝ) : Monotone fun k => (linearTail k α).ncard := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [← Set.ncard_image_of_injective (linearTail k α) (f := fun n => n*2)
    (fun a b h => Nat.eq_of_mul_eq_mul_right two_pos h)]
  refine Set.ncard_le_ncard ?_ (linear_finite _ α)
  rintro _ ⟨n,⟨h,hn⟩,rfl⟩
  refine ⟨by simpa using pad h 1,?_⟩
  simp only
  rw [pow_succ,← mul_assoc]
  push_cast
  linarith

end CubeSections.Quasi
