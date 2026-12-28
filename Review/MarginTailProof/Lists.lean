module

public import Review.MarginPolyExtra.Sharp

@[expose] public section

/-! # Counting the possible lists in the growing moment -/

noncomputable section
namespace MarginPoly.Tail
open Finset
open scoped Classical

variable {I A : Type} [Fintype I] [Fintype A]

def crowded (I A : Type) [Fintype I] [Fintype A] [DecidableEq I] (l : ℕ) : Finset (I → A) :=
  {f | #(univ.image f) ≤ l}

omit [Fintype A] in
lemma cover_list {l : ℕ} (hl : l ≤ Fintype.card I) {f : I → A}
    (hf : #(univ.image f) ≤ l) :
    ∃ T : Finset I, #T = l ∧ ∀ i, ∃ j ∈ T, f i = f j := by
  let R := univ.image f
  have pre (x : R) : ∃ i, f i = x := by
    obtain ⟨i, -, eq⟩ := mem_image.1 x.2
    exact ⟨i, eq⟩
  choose g hg using pre
  let V := univ.image g
  have c : #V ≤ l := card_image_le.trans (by rw [card_univ, Fintype.card_coe]; exact hf)
  obtain ⟨T, sub, -, card⟩ := exists_subsuperset_card_eq (subset_univ _) c (by rw [card_univ]; exact hl)
  refine ⟨T, card, fun i => ?_⟩
  let x : R := ⟨f i, mem_image_of_mem f (mem_univ _)⟩
  exact ⟨g x, sub (mem_image_of_mem _ (mem_univ _)), (hg x).symm⟩

variable [DecidableEq I]

lemma prescribed_list (T : Finset I) :
    #{f : I → A | ∀ i, ∃ j ∈ T, f i = f j} ≤
      Fintype.card A ^ #T * Fintype.card I ^ (Fintype.card I - #T) := by
  let S := univ.filter fun f : I → A => ∀ i, ∃ j ∈ T, f i = f j
  let R := {i : I // i ∉ T}
  have key (f : S) (i : R) : ∃ j ∈ T, f.val i = f.val j := (mem_filter.1 f.2).2 i
  choose g hg hg' using key
  let enc : S → (T → A) × (R → I) := fun f => (fun i => f.val i, g f)
  have inj : Function.Injective enc := by
    intro f f' eq
    obtain ⟨e1, e2⟩ := Prod.mk.inj eq
    ext i
    have same (j) (hj : j ∈ T) : f.val j = f'.val j := congrFun e1 ⟨j, hj⟩
    by_cases hi : i ∈ T
    · exact same i hi
    let x : R := ⟨i, hi⟩
    exact (hg' f x).trans ((same _ (hg f x)).trans ((congrArg f'.val (congrFun e2 x)).trans
      (hg' f' x).symm))
  have cnt := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_coe, show Fintype.card R = Fintype.card I - #T by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]] at cnt
  exact cnt

/-- Choose l positions, the values there, then one earlier label for every repetition. -/
theorem crowded_count (l : ℕ) (hl : l ≤ Fintype.card I) :
    #(crowded I A l) ≤ 2 ^ Fintype.card I *
      (Fintype.card A ^ l * Fintype.card I ^ (Fintype.card I - l)) := by
  let U := powersetCard l (univ : Finset I)
  let V := fun T : Finset I => univ.filter fun f : I → A => ∀ i, ∃ j ∈ T, f i = f j
  have sub : crowded I A l ⊆ U.biUnion V := by
    intro f hf
    obtain ⟨T, c, h⟩ := cover_list hl (mem_filter.1 hf).2
    exact mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨subset_univ _, c⟩, mem_filter.2 ⟨mem_univ _, h⟩⟩
  have cnt : #U ≤ 2 ^ Fintype.card I := (card_le_univ _).trans Fintype.card_finset.le
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul U V _ ?_).trans
    (Nat.mul_le_mul_right _ cnt))
  intro T hT
  have h := prescribed_list (A := A) T
  rw [(mem_powersetCard.1 hT).2] at h
  exact h

end MarginPoly.Tail
