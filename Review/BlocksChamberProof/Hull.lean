module

public import Review.BlocksChamberProof.Free

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Points that no line in the direction of a root isolates -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace ChangingBlocks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Φ : Finset E} {r : E → E ≃ₗᵢ[ℝ] E}

/-- Some vector is orthogonal to none of finitely many nonzero vectors. -/
theorem exists_off (V : Finset E) (h0 : ∀ v ∈ V, v ≠ 0) : ∃ t : E, ∀ v ∈ V, ⟪v, t⟫_ℝ ≠ 0 := by
  induction V using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert v V hv ih =>
    obtain ⟨t, ht⟩ := ih fun w hw => h0 w (Finset.mem_insert_of_mem hw)
    have v0 := h0 v (Finset.mem_insert_self v V)
    -- the excluded values of the parameter
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
      ((insert v V).image fun w => -⟪w, t⟫_ℝ / ⟪w, v⟫_ℝ)
    by_cases tv : ⟪v, t⟫_ℝ = 0
    · have vv : ⟪v, v⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr v0
      have s0 : s ≠ 0 := by
        rintro rfl
        exact hs (Finset.mem_image.mpr ⟨v, Finset.mem_insert_self v V, by rw [tv]; simp⟩)
      refine ⟨t + s • v, fun w hw => ?_⟩
      rw [inner_add_right, inner_smul_right]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · rw [tv, zero_add]; exact mul_ne_zero s0 vv
      · by_cases wv : ⟪w, v⟫_ℝ = 0
        · rw [wv, mul_zero, add_zero]; exact ht w hw'
        · intro e
          refine hs (Finset.mem_image.mpr ⟨w, hw, ?_⟩)
          rw [div_eq_iff wv]; linarith
    · exact ⟨t, fun w hw => (Finset.mem_insert.mp hw).elim (fun e => e ▸ tv) (ht w)⟩

/-- Each line in the direction of a normal that meets Z contains another point of Z. -/
def pairedAlong (Φ : Finset E) (Z : Finset E) : Prop :=
  ∀ a ∈ Φ, ∀ z ∈ Z, ∃ z' ∈ Z, z' ≠ z ∧ ∃ k : ℝ, z' = z + k • a

/-- The set has at least as many points as the group has elements. -/
theorem Roots.card_le (h : Roots Φ r) {Z : Finset E} (nonempty : Z.Nonempty)
    (pairs : pairedAlong Φ Z) (G : Finset (E ≃ₗᵢ[ℝ] E))
    (hG : ∀ g ∈ G, g ∈ Subgroup.closure {g | ∃ a ∈ Φ, g = r a}) : G.card ≤ Z.card := by
  have adj : ∀ (g : E ≃ₗᵢ[ℝ] E) x y, ⟪x, g y⟫_ℝ = ⟪g.symm x, y⟫_ℝ := by
    intro g x y
    have n := fun z => g.norm_map z
    have : ⟪g (g.symm x), g y⟫_ℝ = ⟪g.symm x, y⟫_ℝ := by
      rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
        real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
        n, n, n]
    rwa [g.apply_symm_apply] at this
  -- a direction in general position
  obtain ⟨t, ht⟩ := exists_off
    ((G ×ˢ Φ).image (fun x => x.1.symm x.2) ∪
      (G ×ˢ (Z ×ˢ Z).filter fun x => x.1 ≠ x.2).image fun x => x.1.symm (x.2.1 - x.2.2)) (by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      have := h.unit x.2 (Finset.mem_product.mp hx).2
      intro e
      have : x.2 = 0 := x.1.symm.map_eq_zero_iff.mp e
      simp_all
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      have := (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
      intro e
      exact this (sub_eq_zero.mp (x.1.symm.map_eq_zero_iff.mp e)))
  have off : ∀ g ∈ G, ∀ a ∈ Φ, ⟪a, g t⟫_ℝ ≠ 0 := fun g hg a ha => by
    rw [adj]
    exact ht _ (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(g, a), Finset.mem_product.mpr ⟨hg, ha⟩, rfl⟩))
  have sep : ∀ g ∈ G, ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ⟪z, g t⟫_ℝ ≠ ⟪z', g t⟫_ℝ := by
    intro g hg z hz z' hz' ne e
    refine ht (g.symm (z - z')) (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(g, (z, z')), Finset.mem_product.mpr ⟨hg, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hz, hz'⟩, ne⟩⟩, rfl⟩)) ?_
    rw [← adj, inner_sub_left, e, sub_self]
  have best : ∀ g : E ≃ₗᵢ[ℝ] E, ∃ z ∈ Z, ∀ z' ∈ Z, ⟪z', g t⟫_ℝ ≤ ⟪z, g t⟫_ℝ :=
    fun g => Z.exists_max_image (fun z => ⟪z, g t⟫_ℝ) nonempty
  choose top mem max using best
  refine Finset.card_le_card_of_injOn top (fun g _ => mem g) fun g hg g' hg' e => ?_
  have hg : g ∈ G := hg
  have hg' : g' ∈ G := hg'
  have e : top g = top g' := e
  set z := top g with hz
  have strict : ∀ f ∈ G, top f = z → ∀ z' ∈ Z, z' ≠ z → ⟪z', f t⟫_ℝ < ⟪z, f t⟫_ℝ := by
    intro f hf ef z' hz' ne
    have := max f z' hz'
    rw [ef] at this
    exact lt_of_le_of_ne this (sep f hf z' hz' z (mem g) ne)
  -- both images lie on the same side of every mirror
  have same : ∀ a ∈ Φ, 0 < ⟪a, g t⟫_ℝ → 0 < ⟪a, g' t⟫_ℝ := by
    intro a ha p
    by_contra no
    have n : ⟪a, g' t⟫_ℝ < 0 := lt_of_le_of_ne (not_lt.mp no) (off g' hg' a ha)
    obtain ⟨z', hz', ne, k, hk⟩ := pairs a ha z (mem g)
    have s1 := strict g hg rfl z' hz' ne
    have s2 := strict g' hg' e.symm z' hz' ne
    rw [hk, inner_add_left, inner_smul_left, RCLike.conj_to_real] at s1 s2
    have k1 : k < 0 := by
      by_contra c
      have := mul_nonneg (not_lt.mp c) p.le
      linarith
    have := mul_pos_of_neg_of_neg k1 n
    linarith
  have w : g' * g⁻¹ = 1 := by
    refine h.free (u := g t) (off g hg) (mul_mem (hG g' hg') (inv_mem (hG g hg))) fun a ha p => ?_
    have : (g' * g⁻¹) (g t) = g' t := by
      change g' (g.symm (g t)) = g' t
      rw [g.symm_apply_apply]
    rw [this]; exact same a ha p
  exact (mul_inv_eq_one.mp w).symm

end ChangingBlocks
