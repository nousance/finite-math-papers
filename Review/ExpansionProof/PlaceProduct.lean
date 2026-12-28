module

public import Review.ExpansionProof.ExpansionWitness

@[expose] public section

/-! # Independent factors on disjoint label sets

Use the same relabelling for real vectors and for Boolean sign words. The
product of two nonempty sign sections spans the product of the two spans.
The nonemptiness assumptions matter if one factor has no accepted signs.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Place

open Module Finset Core
open scoped Classical

variable {m n s : ℕ} (e : Fin m ⊕ Fin n ≃ Fin s)
  (U : Space m) (W : Space n) (V : Space s)

include e in
theorem size : m + n = s := by
  simpa using Fintype.card_congr e

def projLeft : (Fin s → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun i => e (.inl i))

def projRight : (Fin s → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun i => e (.inr i))

@[simp] theorem projLeft_apply (x : Fin s → ℝ) (i : Fin m) :
    projLeft e x i = x (e (.inl i)) := rfl

@[simp] theorem projRight_apply (x : Fin s → ℝ) (i : Fin n) :
    projRight e x i = x (e (.inr i)) := rfl

def coords : (Fin s → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) × (Fin n → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ e).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)

theorem coords_apply (x : Fin s → ℝ) :
    coords e x = (projLeft e x, projRight e x) := rfl

@[simp] theorem projLeft_coords_symm (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    projLeft e ((coords e).symm p) = p.1 :=
  congrArg Prod.fst ((coords e).apply_symm_apply p)

@[simp] theorem projRight_coords_symm (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    projRight e ((coords e).symm p) = p.2 :=
  congrArg Prod.snd ((coords e).apply_symm_apply p)

/-- Impose the two independent subspace conditions after relabelling. -/
def join : Space s := (U.prod W).comap (coords e).toLinearMap

theorem mem_join {x : Fin s → ℝ} :
    x ∈ join e U W ↔ projLeft e x ∈ U ∧ projRight e x ∈ W := Iff.rfl

theorem map_join : (join e U W).map (coords e).toLinearMap = U.prod W :=
  Submodule.map_comap_eq_of_surjective (coords e).surjective _

theorem dim_join : finrank ℝ (join e U W) = finrank ℝ U + finrank ℝ W := by
  rw [((coords e).ofSubmodules _ _ (map_join e U W)).finrank_eq,
    (U.prodEquiv W).finrank_eq, finrank_prod]

def left : Space m := V.map (projLeft e)

def right : Space n := V.map (projRight e)

@[simp] theorem left_join : left e (join e U W) = U := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ((mem_join e U W).mp hv).1
  · intro hx
    refine ⟨(coords e).symm (x, 0), ?_, projLeft_coords_symm e _⟩
    simp [mem_join, hx]

@[simp] theorem right_join : right e (join e U W) = W := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ((mem_join e U W).mp hv).2
  · intro hx
    refine ⟨(coords e).symm (0, x), ?_, projRight_coords_symm e _⟩
    simp [mem_join, hx]

theorem join_eq_join {U' : Space m} {W' : Space n} :
    join e U W = join e U' W' ↔ U = U' ∧ W = W' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (left e) h, by simpa using congrArg (right e) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Retain only the right-hand coordinates in the ambient label set. -/
def restrictRight (x : Fin s → ℝ) : Fin s → ℝ :=
  (coords e).symm (0, projRight e x)

@[simp] theorem restrictRight_inl (x : Fin s → ℝ) (i : Fin m) :
    restrictRight e x (e (.inl i)) = 0 :=
  congrFun (projLeft_coords_symm e (0, projRight e x)) i

@[simp] theorem restrictRight_inr (x : Fin s → ℝ) (i : Fin n) :
    restrictRight e x (e (.inr i)) = x (e (.inr i)) :=
  congrFun (projRight_coords_symm e (0, projRight e x)) i

/-- A subspace splits exactly when retaining one set of coordinates
preserves membership. -/
theorem split (h : ∀ x ∈ V, restrictRight e x ∈ V) :
    join e (left e V) (right e V) = V := by
  ext x
  rw [mem_join]
  constructor
  · rintro ⟨⟨y, hy, he⟩, ⟨z, hz, hf⟩⟩
    have heq : y - restrictRight e y + restrictRight e z = x := by
      apply (coords e).injective
      rw [map_add, map_sub, restrictRight, restrictRight, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, coords_apply, coords_apply, he, hf]
      simp
    exact heq ▸ V.add_mem (V.sub_mem hy (h y hy)) (h z hz)
  · exact fun hx => ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩

@[simp] theorem active_inl (i : Fin m) :
    e (.inl i) ∈ active (join e U W) ↔ i ∈ active U := by
  have h : projLeft e (Pi.single (e (.inl i)) 1) = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply, e.injective.eq_iff]
  have h' : projRight e (Pi.single (e (.inl i)) 1) = 0 := by
    ext j
    simp [e.injective.eq_iff]
  simp [mem_join, h, h']

@[simp] theorem active_inr (i : Fin n) :
    e (.inr i) ∈ active (join e U W) ↔ i ∈ active W := by
  have h : projLeft e (Pi.single (e (.inr i)) 1) = 0 := by
    ext j
    simp [e.injective.eq_iff]
  have h' : projRight e (Pi.single (e (.inr i)) 1) = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply, e.injective.eq_iff]
  simp [mem_join, h, h']

theorem active_join :
    active (join e U W) = univ ↔ active U = univ ∧ active W = univ := by
  constructor
  · intro h
    exact ⟨eq_univ_of_forall fun i => (active_inl e U W i).mp (by rw [h]; exact mem_univ _),
      eq_univ_of_forall fun i => (active_inr e U W i).mp (by rw [h]; exact mem_univ _)⟩
  · rintro ⟨hU, hW⟩
    apply eq_univ_of_forall
    intro i
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j with
    | inl j => rw [active_inl, hU]; exact mem_univ _
    | inr j => rw [active_inr, hW]; exact mem_univ _

def signCoords : (Fin s → Bool) ≃ (Fin m → Bool) × (Fin n → Bool) :=
  (e.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem coords_signs (x : Fin s → Bool) :
    coords e (signs x) = (signs (signCoords e x).1, signs (signCoords e x).2) := rfl

theorem mem_accepted_join {x : Fin s → Bool} :
    x ∈ accepted (join e U W) ↔ signCoords e x ∈ accepted U ×ˢ accepted W := by
  rw [mem_accepted, mem_join, mem_product, mem_accepted, mem_accepted]
  rfl

theorem card_join :
    (accepted (join e U W)).card = (accepted U).card * (accepted W).card := by
  rw [← card_product]
  exact card_equiv (signCoords e) fun _ => mem_accepted_join e U W

theorem fair_join : fair (join e U W) = fair U * fair W := by
  have hp : (2 : ℝ)^s = 2^m * 2^n := by rw [← pow_add, size e]
  rw [fair, fair, fair, card_join, Nat.cast_mul, hp, div_mul_div_comm]

/-- Sign span commutes with an independent product when both factors
accept a sign. Holding one factor fixed and negating the other isolates
the two factors by addition and subtraction. -/
theorem span_join (hU : (accepted U).Nonempty) (hW : (accepted W).Nonempty) :
    signSpan (join e U W) = join e (signSpan U) (signSpan W) := by
  apply Submodule.map_injective_of_injective (f := (coords e).toLinearMap) (coords e).injective
  rw [map_join]
  let Q := (signSpan (join e U W)).map (coords e).toLinearMap
  have pair (x) (hx : x ∈ accepted U) (y) (hy : y ∈ accepted W) :
      (signs x, signs y) ∈ Q := by
    obtain ⟨z, hz⟩ := (signCoords e).surjective (x, y)
    have h : z ∈ accepted (join e U W) := (mem_accepted_join e U W).mpr
      (hz.symm ▸ mem_product.mpr ⟨hx, hy⟩)
    refine ⟨signs z, Submodule.subset_span ⟨z, h, rfl⟩, ?_⟩
    rw [LinearEquiv.coe_toLinearMap, coords_signs, hz]
  have axes (x) (hx : x ∈ accepted U) (y) (hy : y ∈ accepted W) :
      (signs x, 0) ∈ Q ∧ (0, signs y) ∈ Q := by
    have hneg : signs (fun i => !(y i)) = -signs y := by
      ext i
      simp only [signs, Function.comp_apply, Pi.neg_apply]
      cases y i <;> norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]
    have hy' : (fun i => !(y i)) ∈ accepted W :=
      mem_accepted.mpr (hneg.symm ▸ W.neg_mem (mem_accepted.mp hy))
    have h := pair _ hx _ hy
    have h' := pair _ hx _ hy'
    rw [hneg] at h'
    constructor
    · apply (Q.smul_mem_iff (by norm_num : (2 : ℝ) ≠ 0)).mp
      simpa [two_smul] using Q.add_mem h h'
    · apply (Q.smul_mem_iff (by norm_num : (2 : ℝ) ≠ 0)).mp
      simpa [two_smul] using Q.sub_mem h h'
  apply le_antisymm
  · rw [signSpan, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have h := mem_product.mp ((mem_accepted_join e U W).mp hx)
    rw [LinearEquiv.coe_toLinearMap, coords_signs]
    exact ⟨Submodule.subset_span ⟨_, h.1, rfl⟩, Submodule.subset_span ⟨_, h.2, rfl⟩⟩
  · change (signSpan U).prod (signSpan W) ≤ Q
    simp only [Submodule.prod_le_iff, signSpan, Submodule.map_span]
    refine ⟨Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨y, hy⟩ := hW
      exact (axes x hx y hy).1
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨x, hx⟩ := hU
      exact (axes x hx y hy).2

theorem signSpan_join (hU : (accepted U).Nonempty) (hW : (accepted W).Nonempty) :
    signSpan (join e U W) = join e U W ↔ signSpan U = U ∧ signSpan W = W := by
  rw [span_join e U W hU hW, join_eq_join]

end FiniteMath.Boundary.Expansion.Place
end
