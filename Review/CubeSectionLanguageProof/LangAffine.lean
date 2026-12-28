module

public import Review.CubeSectionLanguageProof.LangStatement
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # Affine sets over `𝔽₂`, cylinders and restrictions

A set of assignments is affine exactly when it is closed under `x + y + z`. A nonempty affine set has
a power of two elements, and an affine set inside another one, but not equal to it, has at most half
of its elements. A cylinder fixes the values on a set `E` of coordinates. The restriction `restrict Q B β`
of the statements is the cylinder part of `Q` read on the free coordinates, so that its size, its
fullness and its affineness are those of `Q ∩ cyl B (ext B β)`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset Matrix
open scoped Classical

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

theorem add_three (a : ZMod 2) : a + a + a = a := by revert a; decide

section Affine

variable {Y : Type}

/-- Closed under `x + y + z`. -/
def Closed3 (A : Set (Y → ZMod 2)) : Prop := ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z ∈ A

theorem closed3_of_isAffine [Fintype Y] {A : Set (Y → ZMod 2)} (h : IsAffine A) : Closed3 A := by
  obtain ⟨m, M, c, rfl⟩ := h
  intro x hx y hy z hz
  have hx' : M *ᵥ x = c := hx
  have hy' : M *ᵥ y = c := hy
  have hz' : M *ᵥ z = c := hz
  show M *ᵥ (x + y + z) = c
  rw [mulVec_add, mulVec_add, hx', hy', hz']
  funext i
  exact add_three (c i)

/-- The translate `A - a` of a set closed under `x + y + z`, with `a ∈ A`: an additive subgroup. -/
def shift {A : Set (Y → ZMod 2)} (hA : Closed3 A) {a : Y → ZMod 2} (ha : a ∈ A) :
    AddSubgroup (Y → ZMod 2) where
  carrier := {x | x + a ∈ A}
  zero_mem' := by show 0 + a ∈ A; rw [zero_add]; exact ha
  add_mem' := by
    intro x y hx hy
    have h := hA _ hx _ hy _ ha
    show x + y + a ∈ A
    have e : x + a + (y + a) + a = x + y + a := by
      funext i
      simp only [Pi.add_apply]
      generalize x i = p; generalize y i = q; generalize a i = r
      revert p q r; decide
    rw [← e]; exact h
  neg_mem' := by
    intro x hx
    have e : -x = x := by
      funext i; simp only [Pi.neg_apply]; generalize x i = p; revert p; decide
    show -x + a ∈ A
    rw [e]; exact hx

theorem mem_shift {A : Set (Y → ZMod 2)} (hA : Closed3 A) {a : Y → ZMod 2} (ha : a ∈ A)
    (x : Y → ZMod 2) : x ∈ shift hA ha ↔ x + a ∈ A := Iff.rfl

theorem isAffine_of_closed3 [Fintype Y] {A : Set (Y → ZMod 2)} (hA : Closed3 A) : IsAffine A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨1, 0, 1, by ext y; simp⟩
  let W := AddSubgroup.toZModSubmodule 2 (shift hA ha)
  let b := Module.finBasis (ZMod 2) ((Y → ZMod 2) ⧸ W)
  let f : (Y → ZMod 2) →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) ((Y → ZMod 2) ⧸ W)) → ZMod 2) :=
    b.equivFun.toLinearMap ∘ₗ W.mkQ
  have key : ∀ x, f x = 0 ↔ x + a ∈ A := by
    intro x
    show b.equivFun (W.mkQ x) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  refine ⟨_, LinearMap.toMatrix' f, f a, ?_⟩
  ext y
  show y ∈ A ↔ LinearMap.toMatrix' f *ᵥ y = f a
  rw [LinearMap.toMatrix'_mulVec, ← sub_eq_zero, ← map_sub, key, sub_add_cancel]

theorem isAffine_iff [Fintype Y] (A : Set (Y → ZMod 2)) : IsAffine A ↔ Closed3 A :=
  ⟨closed3_of_isAffine, isAffine_of_closed3⟩

theorem Closed3.inter {A A' : Set (Y → ZMod 2)} (h : Closed3 A) (h' : Closed3 A') :
    Closed3 (A ∩ A') :=
  fun x hx y hy z hz => ⟨h x hx.1 y hy.1 z hz.1, h' x hx.2 y hy.2 z hz.2⟩

theorem closed3_iInter {ι : Type} {A : ι → Set (Y → ZMod 2)} (h : ∀ j, Closed3 (A j)) :
    Closed3 (⋂ j, A j) := by
  intro x hx y hy z hz
  simp only [Set.mem_iInter] at hx hy hz ⊢
  exact fun j => h j x (hx j) y (hy j) z (hz j)

theorem closed3_univ : Closed3 (Set.univ : Set (Y → ZMod 2)) := fun _ _ _ _ _ _ => trivial

theorem Closed3.preimage {Z : Type} {A : Set (Z → ZMod 2)} (h : Closed3 A)
    (f : (Y → ZMod 2) →+ (Z → ZMod 2)) : Closed3 (f ⁻¹' A) := by
  intro x hx y hy z hz
  show f (x + y + z) ∈ A
  rw [map_add, map_add]
  exact h _ hx _ hy _ hz

theorem ncard_shift [Fintype Y] {A : Set (Y → ZMod 2)} (hA : Closed3 A) {a : Y → ZMod 2} (ha : a ∈ A) :
    Nat.card (shift hA ha) = A.ncard := by
  have e : ((shift hA ha : AddSubgroup (Y → ZMod 2)) : Set (Y → ZMod 2)) = (· - a) '' A := by
    ext x
    simp only [SetLike.mem_coe, mem_shift, Set.mem_image]
    constructor
    · intro hx; exact ⟨x + a, hx, add_sub_cancel_right x a⟩
    · rintro ⟨y, hy, rfl⟩; rw [sub_add_cancel]; exact hy
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, e,
    Set.ncard_image_of_injective _ (sub_left_injective)]

/-- A nonempty affine set has a power of two elements. -/
theorem closed3_card [Fintype Y] {A : Set (Y → ZMod 2)} (hA : Closed3 A) (hne : A.Nonempty) :
    ∃ e, A.ncard = 2^e := by
  obtain ⟨a, ha⟩ := hne
  have h := AddSubgroup.card_addSubgroup_dvd_card (shift hA ha)
  rw [ncard_shift, Nat.card_fun, Nat.card_zmod] at h
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
  exact ⟨e, he⟩

/-- An affine set inside another affine set, but not equal to it, has at most half of its elements. -/
theorem closed3_half [Fintype Y] {A C : Set (Y → ZMod 2)} (hA : Closed3 A) (hC : Closed3 C) (hAC : A ⊆ C)
    (hne : A ≠ C) : 2 * A.ncard ≤ C.ncard := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hle : shift hA ha ≤ shift hC (hAC ha) := fun x hx => hAC hx
  obtain ⟨d, hd⟩ := AddSubgroup.card_dvd_of_le hle
  rw [ncard_shift, ncard_shift] at hd
  have hC0 : 0 < C.ncard := (Set.ncard_pos).2 ⟨a, hAC ha⟩
  have hd1 : d ≠ 1 := by
    rintro rfl
    exact hne (Set.eq_of_subset_of_ncard_le hAC (by rw [hd, mul_one]))
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hd
    omega
  rw [hd, mul_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

/-- A nonempty affine set has `0` or `2^e` elements. -/
theorem isAffine_card [Fintype Y] {A : Set (Y → ZMod 2)} (hA : IsAffine A) :
    A.ncard = 0 ∨ ∃ e, A.ncard = 2^e := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact Or.inr (closed3_card (closed3_of_isAffine hA) hne)

end Affine

/-! ## Cylinders and restrictions -/

section Cylinder

variable {Y : Type} [DecidableEq Y]

/-- The cylinder of the assignments with the values `γ` on `E`. -/
def cyl (E : Finset Y) (γ : Y → ZMod 2) : Set (Y → ZMod 2) := {x | ∀ i ∈ E, x i = γ i}

omit [DecidableEq Y] in
theorem closed3_cyl (E : Finset Y) (γ : Y → ZMod 2) : Closed3 (cyl E γ) := by
  intro x hx y hy z hz i hi
  show x i + y i + z i = γ i
  rw [hx i hi, hy i hi, hz i hi, add_three]

/-- The tuple with the values `β` on `B` and `y` elsewhere. -/
def glue (B : Finset Y) (β : B → ZMod 2) (y : {i // i ∉ B} → ZMod 2) : Y → ZMod 2 :=
  fun i => if h : i ∈ B then β ⟨i, h⟩ else y ⟨i, h⟩

/-- The values `β` on `B`, and zero elsewhere. -/
def ext (B : Finset Y) (β : B → ZMod 2) : Y → ZMod 2 :=
  fun i => if h : i ∈ B then β ⟨i, h⟩ else 0

theorem glue_mem_cyl (B : Finset Y) (β : B → ZMod 2) (y : {i // i ∉ B} → ZMod 2) :
    glue B β y ∈ cyl B (ext B β) := by
  intro i hi
  simp only [glue, ext, dite_eq_left hi]

theorem glue_injective (B : Finset Y) (β : B → ZMod 2) : Function.Injective (glue B β) := by
  intro y y' h
  funext i
  have := congrFun h i.1
  simpa only [glue, dite_eq_right i.2] using this

theorem glue_res {B : Finset Y} {β : B → ZMod 2} {x : Y → ZMod 2} (hx : x ∈ cyl B (ext B β)) :
    glue B β (fun i => x i.1) = x := by
  funext i
  by_cases hi : i ∈ B
  · simp only [glue, dite_eq_left hi]
    have := hx i hi
    simp only [ext, dite_eq_left hi] at this
    exact this.symm
  · simp only [glue, dite_eq_right hi]

theorem glue_add3 (B : Finset Y) (β : B → ZMod 2) (y₁ y₂ y₃ : {i // i ∉ B} → ZMod 2) :
    glue B β (y₁ + y₂ + y₃) = glue B β y₁ + glue B β y₂ + glue B β y₃ := by
  funext i
  by_cases hi : i ∈ B
  · simp only [glue, dite_eq_left hi, Pi.add_apply, add_three]
  · simp only [glue, dite_eq_right hi, Pi.add_apply]

theorem image_glue (Q : Set (Y → ZMod 2)) (B : Finset Y) (β : B → ZMod 2) :
    glue B β '' {y | glue B β y ∈ Q} = Q ∩ cyl B (ext B β) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, glue_mem_cyl B β y⟩
  · rintro ⟨hQ, hx⟩
    exact ⟨_, by rw [Set.mem_ofPred_eq, glue_res hx]; exact hQ, glue_res hx⟩

theorem cyl_ext (B : Finset Y) (γ : Y → ZMod 2) : cyl B (ext B (fun i => γ i.1)) = cyl B γ := by
  ext x
  simp only [cyl, ext, Set.mem_ofPred_eq]
  exact forall₂_congr fun i hi => by rw [dite_eq_left hi]

theorem card_free [Fintype Y] (B : Finset Y) : Fintype.card {i // i ∉ B} = Fintype.card Y - #B := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- A cylinder fixing the coordinates in `E` has `2^(|Y| - |E|)` elements. -/
theorem ncard_cyl [Fintype Y] (E : Finset Y) (γ : Y → ZMod 2) :
    (cyl E γ).ncard = 2^(Fintype.card Y - #E) := by
  rw [← cyl_ext, ← Set.inter_univ (cyl _ _), Set.inter_comm, ← image_glue,
    Set.ncard_image_of_injective _ (glue_injective _ _)]
  simp only [Set.mem_univ, Set.ofPred_true, Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [Fintype.card_fun, ZMod.card, card_free]

/-- The sets `{y | glue B β y ∈ Q}`, that is the restrictions, and `Q ∩ cyl B (ext B β)` have the
same size, fullness and affineness. -/
theorem ncard_glue (Q : Set (Y → ZMod 2)) (B : Finset Y) (β : B → ZMod 2) :
    {y | glue B β y ∈ Q}.ncard = (Q ∩ cyl B (ext B β)).ncard := by
  rw [← image_glue, Set.ncard_image_of_injective _ (glue_injective _ _)]

theorem glue_full (Q : Set (Y → ZMod 2)) (B : Finset Y) (β : B → ZMod 2) :
    {y | glue B β y ∈ Q} = Set.univ ↔ cyl B (ext B β) ⊆ Q := by
  constructor
  · intro h x hx
    have : (fun i : {i // i ∉ B} => x i.1) ∈ {y | glue B β y ∈ Q} := by rw [h]; trivial
    rw [Set.mem_ofPred_eq, glue_res hx] at this
    exact this
  · intro h
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact h (glue_mem_cyl B β y)

theorem glue_closed3 (Q : Set (Y → ZMod 2)) (B : Finset Y) (β : B → ZMod 2) :
    Closed3 {y | glue B β y ∈ Q} ↔ Closed3 (Q ∩ cyl B (ext B β)) := by
  constructor
  · intro h x hx y hy z hz
    have hx' := glue_res hx.2
    have hy' := glue_res hy.2
    have hz' := glue_res hz.2
    have := h (fun i => x i.1) (by rw [Set.mem_ofPred_eq, hx']; exact hx.1)
      (fun i => y i.1) (by rw [Set.mem_ofPred_eq, hy']; exact hy.1)
      (fun i => z i.1) (by rw [Set.mem_ofPred_eq, hz']; exact hz.1)
    rw [Set.mem_ofPred_eq, glue_add3, hx', hy', hz'] at this
    exact ⟨this, closed3_cyl _ _ x hx.2 y hy.2 z hz.2⟩
  · intro h y₁ h₁ y₂ h₂ y₃ h₃
    have := h _ ⟨h₁, glue_mem_cyl B β y₁⟩ _ ⟨h₂, glue_mem_cyl B β y₂⟩ _ ⟨h₃, glue_mem_cyl B β y₃⟩
    rw [Set.mem_ofPred_eq, glue_add3]
    exact this.1

end Cylinder

/-! ## The restrictions of the statements -/

section Restrict

variable {s : ℕ}

theorem restrict_eq (Q : Set (Fin s → ZMod 2)) (B : Finset (Fin s)) (β : B → ZMod 2) :
    restrict Q B β = {y | glue B β y ∈ Q} := rfl

theorem ncard_restrict (Q : Set (Fin s → ZMod 2)) (B : Finset (Fin s)) (β : B → ZMod 2) :
    (restrict Q B β).ncard = (Q ∩ cyl B (ext B β)).ncard := ncard_glue Q B β

theorem restrict_full (Q : Set (Fin s → ZMod 2)) (B : Finset (Fin s)) (β : B → ZMod 2) :
    restrict Q B β = Set.univ ↔ cyl B (ext B β) ⊆ Q := glue_full Q B β

theorem restrict_affine (Q : Set (Fin s → ZMod 2)) (B : Finset (Fin s)) (β : B → ZMod 2) :
    IsAffine (restrict Q B β) ↔ Closed3 (Q ∩ cyl B (ext B β)) := by
  rw [isAffine_iff, restrict_eq, glue_closed3]

end Restrict

end FiniteMath.Verification.CubeSectionLanguages.Lang
