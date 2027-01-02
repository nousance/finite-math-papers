module

public import Review.ExpansionProof.LinkRankWallDefs

@[expose] public section

/-! # Geometry of normalized four-term walls on five labels -/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Module Finset Expansion
open scoped Classical

variable {z w : Code}

private theorem coefficient_zero (a : Fin 3) : wallSign a = 0 ↔ a = 0 := by
  fin_cases a <;> norm_num [wallSign]

private theorem coefficient_injective : Function.Injective wallSign := by
  intro a b
  fin_cases a <;> fin_cases b <;> norm_num [wallSign]

private theorem relation_single (z : Code) (i : Fin 5) (a : ℝ) :
    relation z (Pi.single i a) = wallSign (z i) * a := by
  simp [relation,LinearMap.sum_apply,Pi.single_apply]

private theorem wall_single (z : Code) (i : Fin 5) :
    Pi.single i (1 : ℝ) ∈ wall z ↔ z i = 0 := by
  rw [wall,LinearMap.mem_ker,relation_single,mul_one,coefficient_zero]

/-- Membership of the first unit vector determines which of the first
two labels has the normalized positive coefficient. -/
private theorem common_anchor (hz : z ∈ codes) (hw : w ∈ codes) (he : wall z = wall w) :
    ∃ i, z i = 1 ∧ w i = 1 := by
  have h : z 0 = 0 ↔ w 0 = 0 := by rw [← wall_single,he,wall_single]
  rcases (mem_filter.mp hz).2.2 with h₀|⟨h₀,h₁⟩
  · rcases (mem_filter.mp hw).2.2 with g₀|⟨g₀,_⟩
    · exact ⟨0,h₀,g₀⟩
    · exact absurd ((h.mpr g₀).symm.trans h₀) (by decide)
  · rcases (mem_filter.mp hw).2.2 with g₀|⟨_,g₁⟩
    · exact absurd ((h.mp h₀).symm.trans g₀) (by decide)
    · exact ⟨1,h₁,g₁⟩

/-- Once the common coefficient is fixed to one, subtracting a multiple
of its unit vector recovers every other coefficient from the kernel. -/
theorem wall_inj : Set.InjOn wall (↑codes) := by
  intro z hz w hw he
  obtain ⟨i,hi,hi'⟩ := common_anchor hz hw he
  funext j
  apply coefficient_injective
  have hx : Pi.single j (1 : ℝ) - Pi.single i (wallSign (z j)) ∈ wall z := by
    rw [wall,LinearMap.mem_ker,map_sub,relation_single,relation_single,hi]
    simp [show wallSign 1 = 1 from rfl]
  rw [he,wall,LinearMap.mem_ker,map_sub,relation_single,relation_single,hi',
    show wallSign 1 = 1 from rfl,mul_one,one_mul,sub_eq_zero] at hx
  exact hx.symm

private theorem wall_dimension (hz : z ∈ codes) : finrank ℝ (wall z) = 4 := by
  obtain ⟨i,hi,_⟩ := common_anchor hz hz rfl
  have hr : LinearMap.range (relation z) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    exact ⟨Pi.single i a,by rw [relation_single,hi,show wallSign 1 = 1 from rfl,one_mul]⟩
  have h := (relation z).finrank_range_add_finrank_ker
  rw [hr,finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at h
  unfold wall
  omega

/-- For each pair of labels, choose a nonzero coefficient outside the
pair. The extra coordinate can force the equation while leaving the
two selected coordinates nonzero and zero respectively. -/
private theorem wall_no_copies (hz : z ∈ codes) : Lift.NoCopies (wall z) := by
  rintro i j ⟨b,hb⟩
  by_contra hij
  have hc := (mem_filter.mp hz).2.1
  obtain ⟨l,hl,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset (Fin 5)).card < (univ.filter fun t => z t ≠ 0).card by
      rw [card_pair hij,hc]; decide)
  simp only [mem_insert,mem_singleton,not_or] at hn
  have hx : Pi.single i (wallSign (z l)) - Pi.single l (wallSign (z i)) ∈ wall z := by
    rw [wall,LinearMap.mem_ker,map_sub,relation_single,relation_single,mul_comm,sub_self]
  have h := hb _ hx
  simp [Ne.symm hn.1,Ne.symm hn.2,Ne.symm hij] at h
  exact (mem_filter.mp hl).2 ((coefficient_zero _).mp h)

theorem wall_facet {z : Code} (hz : z ∈ codes)
    (ha : (Core.accepted (wall z)).card = 12) : wall z ∈ facets := by
  have hd := wall_dimension hz
  have hi : Function.Injective (Lift.classRep (wall z)) :=
    fun i j h => wall_no_copies hz i j ((Lift.copy_iff_rep _ _ _).mpr h)
  rw [mem_facets]
  refine ⟨Core.span_eq_of_strict ?_,hd,?_,by omega⟩
  · rw [hd,ha]
    decide
  · rw [Lift.numClasses,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

end FiniteMath.Boundary.Links.Fiber
end
