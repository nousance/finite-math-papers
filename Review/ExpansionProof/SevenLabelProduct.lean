module

public import Review.ExpansionProof.SevenLabelPair
public import Review.ExpansionProof.PlaceProduct
public import Review.ExpansionProof.SixLabelDefs
public import Review.ExpansionProof.SixthDefs

@[expose] public section

/-!
# Bijection for the seven-label family

For a fixed pair of labels and orientation, taking the independent product
with the signed line raises the dimension by one and doubles the number of
signs. In the reverse direction, projection onto the other five labels
loses no information about that factor. The isolated pair can be recovered
intrinsically as the unique pair of signed copies.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth.Seven

open Module Finset Function Core
open scoped Classical

variable (S : Labels) (b : Bool) (U : Space 5)

/-- Impose the independent five-label condition and the copy condition. -/
def lift : Space 7 := Place.join S.axes U (pair b).space

theorem copy_lift : CopyAt (lift S b U) (S.axes (.inr 0)) (S.axes (.inr 1)) := by
  refine ⟨b, fun x hx => ?_⟩
  have h := mem_pair.mp ((Place.mem_join _ _ _).mp hx).2
  rw [Place.projRight_apply, Place.projRight_apply] at h
  rw [h, ← mul_assoc, sign_mul_self, one_mul]

/-- A known isolated pair splits, including over the reals. -/
theorem lift_left {V : Space 7}
    (h : Isolated V (S.axes (.inr 0)) (S.axes (.inr 1)) b) :
    lift S b (Place.left S.axes V) = V := by
  let v := Pi.single (S.axes (.inr 0)) (1 : ℝ) +
    sign b • Pi.single (S.axes (.inr 1)) (1 : ℝ)
  have hv : v ∈ V := h.2
  have h₀ : v (S.axes (.inr 0)) = 1 := by simp [v, S.distinct]
  have h₁ : v (S.axes (.inr 1)) = sign b := by simp [v, S.distinct.symm]
  have hr : Place.right S.axes V = (pair b).space := by
    ext y
    rw [mem_pair]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact h.1 x hx
    intro hy
    refine ⟨y 0 • v, V.smul_mem _ hv, ?_⟩
    funext i
    fin_cases i <;> simp [h₀, h₁, hy, mul_comm]
  rw [lift, ← hr]
  apply Place.split
  intro x hx
  have hres : Place.restrictRight S.axes x = x (S.axes (.inr 0)) • v := by
    funext a
    obtain ⟨i, rfl⟩ := S.axes.surjective a
    cases i with
    | inl i => simp [v, S.axes.injective.eq_iff]
    | inr i => fin_cases i <;> simp [h₀, h₁, h.1 x hx, mul_comm]
  rw [hres]
  exact V.smul_mem _ hv

/-- No copy survives in the hyperplane factor, and a mixed pair is
excluded by a vector supported on the second factor. -/
theorem labels_of_copy (hu : U ∈ fourSpaces 5) {i j : Fin 7}
    (hne : i ≠ j) (h : CopyAt (lift S b U) i j) : {i, j} = S.val := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨hd, ha, -⟩ := mem_fourSpaces.mp hu
  let x := (Place.coords S.axes).symm (0, ![1, sign b])
  have hxr : Place.projRight S.axes x = ![1, sign b] :=
    Place.projRight_coords_symm S.axes (0, ![1, sign b])
  have hx : x ∈ lift S b U := by
    rw [lift, Place.mem_join, hxr, mem_pair]
    simp [x]
  have hl (k : Fin 5) : x (S.axes (.inl k)) = 0 :=
    congrFun (Place.projLeft_coords_symm S.axes (0, ![1, sign b])) k
  have hr (k : Fin 2) : x (S.axes (.inr k)) ≠ 0 := by
    change Place.projRight S.axes x k ≠ 0
    rw [hxr]
    fin_cases k <;> simp
  have hij : i ∈ S.val ∧ j ∈ S.val := by
    obtain ⟨p, rfl⟩ := S.axes.surjective i
    obtain ⟨q, rfl⟩ := S.axes.surjective j
    have he := hc x hx
    rcases p with p|p <;> rcases q with q|q
    · have hcopy : CopyAt U p q := by
        refine ⟨c, fun y hy => ?_⟩
        rw [← Place.left_join S.axes U (pair b).space] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        exact hc z hz
      exact False.elim (hne (congrArg (fun k => S.axes (.inl k)) (no_copy hd ha hcopy)))
    · rw [hl] at he
      exact False.elim (mul_ne_zero (sign_ne_zero c) (hr q) he.symm)
    · rw [hl, mul_zero] at he
      exact False.elim (hr p he)
    · exact ⟨S.inr p, S.inr q⟩
  apply eq_of_subset_of_card_le
  · intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact hij.1
    · exact hij.2
  rw [card_pair hne, S.size]

theorem lift_injective {T : Labels} {c : Bool} {W : Space 5}
    (hw : W ∈ fourSpaces 5) (he : lift S b U = lift T c W) :
    S = T ∧ b = c ∧ U = W := by
  have h := copy_lift S b U
  rw [he] at h
  have hst : S = T := Subtype.ext (S.labels.trans (labels_of_copy T c W hw S.distinct h))
  subst T
  obtain ⟨hu, hp⟩ := (Place.join_eq_join S.axes U (pair b).space).mp he
  exact ⟨rfl, pair_injective hp, hu⟩

/-- The boundary of the mass cutoff on seven active labels. -/
def family := (fullPlanes 7).filter (fun V => fair V = 1/8)

theorem mem_family {V : Space 7} :
    V ∈ family ↔ finrank ℝ V = 5 ∧ active V = univ ∧
      signSpan V = V ∧ (accepted V).card = 16 := by
  have he : fair V = 1/8 ↔ (accepted V).card = 16 := by
    rw [fair, div_eq_iff (by positivity)]
    norm_num
    norm_cast
  rw [family, mem_filter, mem_fullPlanes, mem_planes, closed_sign]
  constructor
  · rintro ⟨⟨⟨hs, hd, -⟩, ha⟩, hf⟩
    exact ⟨by omega, ha, hs, he.mp hf⟩
  · rintro ⟨hd, ha, hs, hc⟩
    exact ⟨⟨⟨hs, by omega, (he.mpr hc).ge⟩, ha⟩, he.mpr hc⟩

theorem lift_mem : lift S b U ∈ family ↔ U ∈ fourSpaces 5 := by
  rw [mem_family, lift, Place.dim_join, SignedCopy.dim, Place.active_join,
    active_pair, Place.card_join, SignedCopy.card, mem_fourSpaces]
  have hw : (accepted (pair b).space).Nonempty := by
    rw [← card_pos, SignedCopy.card]
    decide
  constructor
  · rintro ⟨hd, ⟨ha, -⟩, hs, hc⟩
    have hu : (accepted U).Nonempty := by rw [← card_pos]; omega
    exact ⟨by omega, ha, ((Place.signSpan_join S.axes U _ hu hw).mp hs).1, by omega⟩
  · rintro ⟨hd, ha, hs, hc⟩
    have hu : (accepted U).Nonempty := by rw [← card_pos, hc]; decide
    exact ⟨by omega, ⟨ha, rfl⟩,
      (Place.signSpan_join S.axes U _ hu hw).mpr ⟨hs, (pair b).span_eq⟩, by omega⟩

theorem exists_lift {V : Space 7} (hv : V ∈ family)
    (P : Chart V 5) {i : Fin 7} {j : Fin 5} (h : ¬ ternary (coeff (P.form i) j)) :
    ∃ (T : Labels) (c : Bool) (W : Space 5), W ∈ fourSpaces 5 ∧ lift T c W = V := by
  obtain ⟨-, ha, hs, hc⟩ := mem_family.mp hv
  obtain ⟨i, t, c, hne, hiso⟩ := isolated_of_nonternary P ha hs hc h
  obtain ⟨T, ht⟩ := isolate_labels hne hiso
  have he := lift_left T c ht
  exact ⟨T, c, _, (lift_mem T c _).mp (he.symm ▸ hv), he⟩


/-- A pair, its relative sign, and the fully active five-label factor. -/
abbrev Data := Labels × Bool × ↥(fourSpaces 5)

def assemble (d : Data) : ↥family :=
  ⟨lift d.1 d.2.1 d.2.2.val, (lift_mem _ _ _).mpr d.2.2.property⟩

theorem assemble_injective : Injective assemble := by
  rintro ⟨T, c, W⟩ ⟨R, d, Z⟩ he
  obtain ⟨rfl, rfl, h⟩ := lift_injective T c W.val (T := R) (c := d) (W := Z.val)
    Z.property (congrArg Subtype.val he)
  rw [show W = Z from Subtype.ext h]

end FiniteMath.Boundary.Expansion.Sixth.Seven
end
