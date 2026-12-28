module

public import Review.BlocksChamberProof.Half
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

set_option linter.unusedSectionVars false
@[expose] public section

/-! # The count for finite reflection groups -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace ChangingBlocks

variable {d : ℕ}

/-- The reflection in the hyperplane through 0 that is orthogonal to a. -/
def mirror (a : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (ℝ ∙ a)ᗮ.reflection

theorem mirror_apply {a : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1) (y : EuclideanSpace ℝ (Fin d)) :
    mirror a y = y - (2 * ⟪a, y⟫_ℝ) • a := by
  unfold mirror
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, ha]
  simp only [one_pow, RCLike.ofReal_one, div_one, neg_sub]
  rw [two_smul, two_mul, add_smul]

theorem mirror_unit (a : EuclideanSpace ℝ (Fin d)) (ha : a ≠ 0) :
    mirror (‖a‖⁻¹ • a) = mirror a := by
  unfold mirror
  congr 2
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.mpr ha))) a

theorem unit_norm {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) : ‖‖a‖⁻¹ • a‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]

theorem hull (S : Set (EuclideanSpace ℝ (Fin d))) (nonempty : S.Nonempty) (h0 : ∀ a ∈ S, a ≠ 0)
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hW : W = Subgroup.closure (mirror '' S)) (fin : Finite W)
    (Z P : Finset (EuclideanSpace ℝ (Fin d))) (hZ : Z.Nonempty) (sub : P ⊆ Z)
    (good : ∀ a, a ≠ 0 → mirror a ∈ W → ∀ z ∈ Z,
      (∃ y ∈ Z, y ≠ z ∧ ∃ k : ℝ, y = z + k • a) ∧ ∃ p ∈ P, ∃ k : ℝ, p = z + k • a) :
    Nat.card W ≤ Z.card ∧ Nat.card W ≤ 2 * P.card := by
  have move : ∀ {a : EuclideanSpace ℝ (Fin d)}, ‖a‖ = 1 → ∀ x y,
      ⟪mirror a x, y⟫_ℝ = ⟪x, mirror a y⟫_ℝ := by
    intro a ha x y
    rw [mirror_apply ha, mirror_apply ha, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_comm a x]
    ring
  have twice : ∀ (a y : EuclideanSpace ℝ (Fin d)), mirror a (mirror a y) = y :=
    fun a y => Submodule.reflection_reflection _ y
  -- the unit normals are finitely many
  have finΦ : {a : EuclideanSpace ℝ (Fin d) | ‖a‖ = 1 ∧ mirror a ∈ W}.Finite := by
    refine Set.Finite.of_finite_fibers mirror
      ((Set.toFinite (W : Set _)).subset (by rintro _ ⟨a, ha, rfl⟩; exact ha.2)) ?_
    rintro _ ⟨a, ha, rfl⟩
    refine (Set.toFinite ({a, -a} : Set _)).subset ?_
    rintro b ⟨hb, e⟩
    have e : mirror b = mirror a := e
    have h1 : mirror a b = -b := by
      rw [← e, mirror_apply hb.1, real_inner_self_eq_norm_sq, hb.1]
      norm_num
      rw [two_smul]; abel
    rw [mirror_apply ha.1] at h1
    have h2 : b = ⟪a, b⟫_ℝ • a := by
      have : (2:ℝ) • b = (2:ℝ) • (⟪a, b⟫_ℝ • a) := by
        rw [smul_smul, two_smul]
        have := sub_eq_iff_eq_add.mp h1
        calc b + b = b + (-b + (2 * ⟪a, b⟫_ℝ) • a) := by rw [← this]
          _ = _ := by abel
      exact smul_right_injective _ (two_ne_zero) this
    have h3 : |⟪a, b⟫_ℝ| = 1 := by
      have := congrArg norm h2
      rw [norm_smul, hb.1, ha.1, mul_one, Real.norm_eq_abs] at this
      exact this.symm
    rcases (abs_eq zero_le_one).mp h3 with h | h
    · left; rw [h2, h, one_smul]
    · right; rw [Set.mem_singleton_iff, h2, h, neg_smul, one_smul]
  let Φ := finΦ.toFinset
  have mem : ∀ a, a ∈ Φ ↔ ‖a‖ = 1 ∧ mirror a ∈ W := fun a => by simp [Φ]
  have R : Roots Φ mirror := by
    refine ⟨fun a ha => ((mem a).mp ha).1, fun a ha y => mirror_apply ((mem a).mp ha).1 y,
      fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨ua, wa⟩ := (mem a).mp ha
      obtain ⟨ub, wb⟩ := (mem b).mp hb
      have uc : ‖mirror a b‖ = 1 := by rw [LinearIsometryEquiv.norm_map, ub]
      refine (mem _).mpr ⟨uc, ?_⟩
      have : mirror (mirror a b) = mirror a * mirror b * mirror a := by
        ext1 y
        change _ = mirror a (mirror b (mirror a y))
        rw [mirror_apply uc, mirror_apply ub (mirror a y), map_sub, map_smul, twice, move ua b y]
      rw [this]
      exact mul_mem (mul_mem wa wb) wa
    · obtain ⟨ua, wa⟩ := (mem a).mp ha
      have : mirror (-a) = mirror a := by
        ext1 y
        rw [mirror_apply (by rwa [norm_neg]), mirror_apply ua, inner_neg_left, mul_neg, neg_smul_neg]
      exact (mem _).mpr ⟨by rwa [norm_neg], this ▸ wa⟩
  have cl : W = Subgroup.closure {g | ∃ a ∈ Φ, g = mirror a} := by
    refine le_antisymm ?_ ?_
    · rw [hW, Subgroup.closure_le]
      rintro _ ⟨a, ha, rfl⟩
      refine Subgroup.subset_closure ⟨‖a‖⁻¹ • a, (mem _).mpr ⟨unit_norm (h0 a ha), ?_⟩,
        (mirror_unit a (h0 a ha)).symm⟩
      rw [mirror_unit a (h0 a ha), hW]
      exact Subgroup.subset_closure ⟨a, ha, rfl⟩
    · rw [Subgroup.closure_le]
      rintro _ ⟨a, ha, rfl⟩
      exact ((mem a).mp ha).2
  have nz : ∀ a ∈ Φ, a ≠ 0 := fun a ha e => by
    have := ((mem a).mp ha).1
    rw [e, norm_zero] at this
    norm_num at this
  let G : Finset (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (Set.toFinite (W : Set _)).toFinset
  have hG : ∀ g, g ∈ G ↔ g ∈ Subgroup.closure {g | ∃ a ∈ Φ, g = mirror a} := fun g => by
    rw [← cl]; simp [G]
  have card : Nat.card W = G.card := by
    change Nat.card ((W : Set (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) : Type) = _
    exact Nat.card_eq_card_finite_toFinset (Set.toFinite _)
  have pairs : pairedAlong Φ Z := fun a ha z hz => (good a (nz a ha) ((mem a).mp ha).2 z hz).1
  obtain ⟨a, ha⟩ := nonempty
  have a' : ‖a‖⁻¹ • a ∈ Φ := (mem _).mpr ⟨unit_norm (h0 a ha), by
    rw [mirror_unit a (h0 a ha), hW]; exact Subgroup.subset_closure ⟨a, ha, rfl⟩⟩
  rw [card]
  exact ⟨R.card_le hZ pairs G fun g hg => (hG g).mp hg,
    R.half_card_le hZ pairs sub
      (fun a ha z hz => (good a (nz a ha) ((mem a).mp ha).2 z hz).2) G hG a'⟩

end ChangingBlocks
