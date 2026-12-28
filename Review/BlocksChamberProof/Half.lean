module

public import Review.BlocksChamberProof.Hull

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Points of positive weight -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace ChangingBlocks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Φ : Finset E} {r : E → E ≃ₗᵢ[ℝ] E}

theorem inner_symm_apply (g : E ≃ₗᵢ[ℝ] E) (x y : E) : ⟪x, g y⟫_ℝ = ⟪g.symm x, y⟫_ℝ := by
  have n := fun z => g.norm_map z
  have : ⟪g (g.symm x), g y⟫_ℝ = ⟪g.symm x, y⟫_ℝ := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
      n, n, n]
  rwa [g.apply_symm_apply] at this

theorem Roots.orbit (h : Roots Φ r) {g : E ≃ₗᵢ[ℝ] E}
    (hg : g ∈ Subgroup.closure {g | ∃ a ∈ Φ, g = r a}) : ∀ c ∈ Φ, g c ∈ Φ := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact fun c hc => hc
  | mul_left x hx y _ ih =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact fun c hc => h.closed a ha _ (ih c hc)
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨a, ha, rfl⟩ := hx
    have : (r a)⁻¹ = r a := inv_eq_of_mul_eq_one_left (h.square ha)
    rw [this]
    exact fun c hc => h.closed a ha _ (ih c hc)

/-- A set that meets every line in the direction of a normal through a point of Z has at
least half as many points as the group has elements. -/
theorem Roots.half_card_le (h : Roots Φ r) {Z P : Finset E} (nonempty : Z.Nonempty)
    (pairs : pairedAlong Φ Z) (sub : P ⊆ Z)
    (meet : ∀ a ∈ Φ, ∀ z ∈ Z, ∃ p ∈ P, ∃ k : ℝ, p = z + k • a) (G : Finset (E ≃ₗᵢ[ℝ] E))
    (hG : ∀ g, g ∈ G ↔ g ∈ Subgroup.closure {g | ∃ a ∈ Φ, g = r a}) {a : E} (ha : a ∈ Φ) :
    G.card ≤ 2 * P.card := by
  have orb : ∀ g ∈ G, ∀ c ∈ Φ, g c ∈ Φ := fun g hg => h.orbit ((hG g).mp hg)
  have orb' : ∀ g ∈ G, ∀ c ∈ Φ, g.symm c ∈ Φ := fun g hg =>
    h.orbit (g := g⁻¹) (inv_mem ((hG g).mp hg))
  have aa := h.self ha
  -- a generic vector on the mirror of a
  let pr : E → E := fun x => x - ⟪a, x⟫_ℝ • a
  let X : Finset E := (G ×ˢ Φ).image (fun x => x.1.symm x.2) ∪
    (G ×ˢ (Z ×ˢ Z)).image fun x => x.1.symm (x.2.1 - x.2.2)
  obtain ⟨t₁, ht₁⟩ := exists_off ((X.image pr).filter (· ≠ 0)) fun v hv => (Finset.mem_filter.mp hv).2
  set v₀ := pr t₁ with hv₀
  have av : ⟪a, v₀⟫_ℝ = 0 := by
    simp only [hv₀, pr]; rw [inner_sub_right, inner_smul_right, aa]; ring
  have gen : ∀ x ∈ X, ⟪x, v₀⟫_ℝ = 0 → x = ⟪a, x⟫_ℝ • a := by
    intro x hx e
    by_contra ne
    have p0 : pr x ≠ 0 := sub_ne_zero.mpr ne
    refine ht₁ (pr x) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx, p0⟩) ?_
    have : ⟪pr x, t₁⟫_ℝ = ⟪x, v₀⟫_ℝ := by
      simp only [hv₀, pr]
      rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_comm a x]
      ring
    rw [this, e]
  have K1 : ∀ g ∈ G, ∀ c ∈ Φ, ⟪c, g v₀⟫_ℝ = 0 → ∃ k : ℝ, c = k • g a := by
    intro g hg c hc e
    rw [inner_symm_apply] at e
    have := gen _ (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(g, c), Finset.mem_product.mpr ⟨hg, hc⟩, rfl⟩)) e
    refine ⟨⟪a, g.symm c⟫_ℝ, ?_⟩
    rw [← map_smul, ← this, g.apply_symm_apply]
  have K2 : ∀ g ∈ G, ∀ z ∈ Z, ∀ z' ∈ Z, ⟪z - z', g v₀⟫_ℝ = 0 → ∃ k : ℝ, z - z' = k • g a := by
    intro g hg z hz z' hz' e
    rw [inner_symm_apply] at e
    have := gen _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(g, (z, z')), Finset.mem_product.mpr ⟨hg, Finset.mem_product.mpr ⟨hz, hz'⟩⟩, rfl⟩)) e
    refine ⟨⟪a, g.symm (z - z')⟫_ℝ, ?_⟩
    rw [← map_smul, ← this, g.apply_symm_apply]
  have gav : ∀ g : E ≃ₗᵢ[ℝ] E, ⟪g a, g v₀⟫_ℝ = 0 := fun g => by
    rw [inner_symm_apply, g.symm_apply_apply, av]
  have gaa : ∀ g : E ≃ₗᵢ[ℝ] E, ⟪g a, g a⟫_ℝ = 1 := fun g => by
    rw [inner_symm_apply, g.symm_apply_apply, aa]
  -- a small step off the mirror
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ Φ, ⟪c, v₀⟫_ℝ ≠ 0 → ε < |⟪c, v₀⟫_ℝ| := by
    obtain ⟨m, hm, low⟩ := (insert 1 ((Φ.filter fun c => ⟪c, v₀⟫_ℝ ≠ 0).image
      fun c => |⟪c, v₀⟫_ℝ|)).exists_min_image id ⟨1, Finset.mem_insert_self _ _⟩
    have m0 : 0 < m := by
      rcases Finset.mem_insert.mp hm with rfl | hm
      · norm_num
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
        exact abs_pos.mpr (Finset.mem_filter.mp hc).2
    refine ⟨m/2, by linarith, fun c hc ne => ?_⟩
    have := low _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨hc, ne⟩)))
    simp only [id] at this
    linarith
  set t := v₀ + ε • a with ht
  -- values for g (σ = 1) and for g times the reflection (σ = -1)
  let el : Bool → (E ≃ₗᵢ[ℝ] E) → E ≃ₗᵢ[ℝ] E := fun b g => if b then g else g * r a
  let sg : Bool → ℝ := fun b => if b then 1 else -1
  have elG : ∀ b, ∀ g ∈ G, el b g ∈ G := by
    intro b g hg
    cases b
    · exact (hG _).mpr (mul_mem ((hG g).mp hg) (Subgroup.subset_closure ⟨a, ha, rfl⟩))
    · exact hg
  have value : ∀ b g c, ⟪c, el b g t⟫_ℝ = ⟪c, g v₀⟫_ℝ + sg b * ε * ⟪c, g a⟫_ℝ := by
    intro b g c
    cases b
    · have h1 : r a t = v₀ - ε • a := by
        rw [h.refl a ha, ht, inner_add_right, inner_smul_right, av, aa, zero_add, mul_one, two_mul,
          add_smul]
        abel
      change ⟪c, g (r a t)⟫_ℝ = ⟪c, g v₀⟫_ℝ + -1 * ε * ⟪c, g a⟫_ℝ
      rw [h1, map_sub, map_smul, inner_sub_right, inner_smul_right]; ring
    · change ⟪c, g t⟫_ℝ = ⟪c, g v₀⟫_ℝ + 1 * ε * ⟪c, g a⟫_ℝ
      rw [ht, map_add, map_smul, inner_add_right, inner_smul_right]; ring
  have near : ∀ b, ∀ g ∈ G, ∀ c ∈ Φ, ⟪c, g v₀⟫_ℝ ≠ 0 →
      (0 < ⟪c, g v₀⟫_ℝ ↔ 0 < ⟪c, el b g t⟫_ℝ) := by
    intro b g hg c hc ne
    have h1 := hε _ (orb' g hg c hc) (by rwa [← inner_symm_apply])
    rw [← inner_symm_apply] at h1
    have h2 : |⟪c, g a⟫_ℝ| ≤ 1 := by
      have := abs_real_inner_le_norm c (g a)
      rwa [h.unit c hc, g.norm_map, h.unit a ha, one_mul] at this
    have h3 : |sg b * ε * ⟪c, g a⟫_ℝ| ≤ ε := by
      rw [abs_mul, abs_mul, abs_of_pos ε0]
      have : |sg b| = 1 := by cases b <;> simp [sg]
      rw [this, one_mul]
      exact mul_le_of_le_one_right ε0.le h2
    rw [value]
    have h4 := abs_le.mp h3
    constructor
    · intro p; rw [abs_of_pos p] at h1; linarith [h4.1]
    · intro p
      by_contra n
      have n := lt_of_le_of_ne (not_lt.mp n) ne
      rw [abs_of_neg n] at h1; linarith [h4.2]
  have own : ∀ b g, ⟪g a, el b g t⟫_ℝ = sg b * ε := fun b g => by
    rw [value, gav, gaa]; ring
  have off : ∀ b, ∀ g ∈ G, ∀ c ∈ Φ, ⟪c, el b g t⟫_ℝ ≠ 0 := by
    intro b g hg c hc
    by_cases e : ⟪c, g v₀⟫_ℝ = 0
    · obtain ⟨k, hk⟩ := K1 g hg c hc e
      rw [hk, inner_smul_left, own, RCLike.conj_to_real]
      have k0 : k ≠ 0 := by
        rintro rfl
        have := h.unit c hc
        rw [hk, zero_smul, norm_zero] at this
        norm_num at this
      have : sg b ≠ 0 := by cases b <;> simp [sg]
      exact mul_ne_zero k0 (mul_ne_zero this ε0.ne')
    · rcases lt_or_gt_of_ne e with n | p
      · intro z
        have a1 := near b g hg (-c) (h.neg c hc) (by rw [inner_neg_left]; exact neg_ne_zero.mpr e)
        rw [inner_neg_left, inner_neg_left, z] at a1
        have := a1.mp (by linarith)
        norm_num at this
      · exact ((near b g hg c hc e).mp p).ne'
  -- a point of P on the exposed edge
  have choice : ∀ g : E ≃ₗᵢ[ℝ] E, ∃ p, g ∈ G → p ∈ P ∧ ∀ z ∈ Z, ⟪z, g v₀⟫_ℝ ≤ ⟪p, g v₀⟫_ℝ := by
    intro g
    by_cases hg : g ∈ G
    · obtain ⟨z, hz, top⟩ := Z.exists_max_image (fun z => ⟪z, g v₀⟫_ℝ) nonempty
      obtain ⟨p, hp, k, hk⟩ := meet (g a) (orb g hg a ha) z hz
      refine ⟨p, fun _ => ⟨hp, fun z' hz' => ?_⟩⟩
      rw [hk, inner_add_left, inner_smul_left, gav, mul_zero, add_zero]
      exact top z' hz'
    · exact ⟨0, fun k => absurd k hg⟩
  choose f hf using choice
  refine Finset.card_le_mul_card_image_of_maps_to (f := f) (fun g hg => (hf g hg).1) 2 fun p hp => ?_
  rcases (G.filter fun g => f g = p).eq_empty_or_nonempty with e | ⟨g, hg⟩
  · rw [e]; simp
  obtain ⟨hg, fg⟩ := Finset.mem_filter.mp hg
  refine (Finset.card_le_card (t := {g, g * r a}) fun g' hg' => ?_).trans Finset.card_le_two
  obtain ⟨hg', fg'⟩ := Finset.mem_filter.mp hg'
  have hpZ := sub hp
  have mg : ∀ z ∈ Z, ⟪z, g v₀⟫_ℝ ≤ ⟪p, g v₀⟫_ℝ := fg ▸ (hf g hg).2
  have mg' : ∀ z ∈ Z, ⟪z, g' v₀⟫_ℝ ≤ ⟪p, g' v₀⟫_ℝ := fg' ▸ (hf g' hg').2
  -- no mirror separates the two directions strictly
  have cross : ∀ c ∈ Φ, 0 < ⟪c, g v₀⟫_ℝ → ¬ ⟪c, g' v₀⟫_ℝ < 0 := by
    intro c hc pos neg
    obtain ⟨z, hz, ne, k, hk⟩ := pairs c hc p hpZ
    have k0 : k ≠ 0 := by rintro rfl; exact ne (by rw [hk, zero_smul, add_zero])
    have a1 := mg z hz
    have a2 := mg' z hz
    rw [hk, inner_add_left, inner_smul_left, RCLike.conj_to_real] at a1 a2
    have a3 : k ≤ 0 := by
      by_contra n
      have := mul_pos (not_le.mp n) pos
      linarith
    have a4 : 0 ≤ k := by
      by_contra n
      have := mul_pos_of_neg_of_neg (not_le.mp n) neg
      linarith
    exact k0 (le_antisymm a3 a4)
  have agree : ∀ c ∈ Φ, ⟪c, g v₀⟫_ℝ ≠ 0 → ⟪c, g' v₀⟫_ℝ ≠ 0 →
      (0 < ⟪c, g v₀⟫_ℝ ↔ 0 < ⟪c, g' v₀⟫_ℝ) := by
    intro c hc n1 n2
    constructor
    · intro p1; exact lt_of_le_of_ne (not_lt.mp (cross c hc p1)) n2.symm
    · intro p2
      by_contra n
      have n := lt_of_le_of_ne (not_lt.mp n) n1
      refine cross (-c) (h.neg c hc) (by rw [inner_neg_left]; linarith) ?_
      rw [inner_neg_left]; linarith
  have pick : ∀ (g : E ≃ₗᵢ[ℝ] E) (x : ℝ), x ≠ 0 → ∃ b, (0 < ⟪g a, el b g t⟫_ℝ ↔ 0 < x) := by
    intro g x hx
    rcases lt_or_gt_of_ne hx with n | p
    · refine ⟨false, ?_⟩
      rw [own]; simp only [sg, Bool.false_eq_true, ite_false]
      constructor <;> intro <;> linarith
    · refine ⟨true, ?_⟩
      rw [own]; simp only [sg, ite_true, one_mul]
      exact ⟨fun _ => p, fun _ => ε0⟩
  -- multiples of a root on the same line have equal or opposite signs together
  have line : ∀ (d c x y : E) (k : ℝ), c = k • d → k ≠ 0 → ⟪d, x⟫_ℝ ≠ 0 → ⟪d, y⟫_ℝ ≠ 0 →
      (0 < ⟪d, x⟫_ℝ ↔ 0 < ⟪d, y⟫_ℝ) → (0 < ⟪c, x⟫_ℝ ↔ 0 < ⟪c, y⟫_ℝ) := by
    intro d c x y k hk k0 nx ny iff
    rw [hk, inner_smul_left, inner_smul_left, RCLike.conj_to_real]
    rcases lt_or_gt_of_ne k0 with kn | kp
    · have flip : ∀ z : ℝ, z ≠ 0 → (0 < k * z ↔ ¬ 0 < z) := by
        intro z hz
        constructor
        · intro p q; exact absurd p (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg kn.le q.le))
        · intro q; exact mul_pos_of_neg_of_neg kn (lt_of_le_of_ne (not_lt.mp q) hz)
      rw [flip _ nx, flip _ ny, iff]
    · rw [mul_pos_iff_of_pos_left kp, mul_pos_iff_of_pos_left kp]; exact iff
  have nz : ∀ c ∈ Φ, ∀ (k : ℝ) (d : E), c = k • d → k ≠ 0 := by
    rintro c hc k d e rfl
    have := h.unit c hc
    rw [e, zero_smul, norm_zero] at this
    norm_num at this
  obtain ⟨b, hb⟩ : ∃ b, ⟪g a, g' v₀⟫_ℝ ≠ 0 → (0 < ⟪g a, el b g t⟫_ℝ ↔ 0 < ⟪g a, g' v₀⟫_ℝ) := by
    by_cases e : ⟪g a, g' v₀⟫_ℝ = 0
    · exact ⟨true, fun k => absurd e k⟩
    · obtain ⟨b, hb⟩ := pick g _ e; exact ⟨b, fun _ => hb⟩
  obtain ⟨b', hb'⟩ := pick g' ⟪g' a, el b g t⟫_ℝ (off b g hg _ (orb g' hg' a ha))
  have eq : el b' g' = el b g := by
    refine mul_inv_eq_one.mp (h.free (u := el b g t) (off b g hg)
      (mul_mem ((hG _).mp (elG b' g' hg')) (inv_mem ((hG _).mp (elG b g hg)))) fun c hc pos => ?_)
    have e1 : (el b' g' * (el b g)⁻¹) (el b g t) = el b' g' t := by
      change el b' g' ((el b g).symm (el b g t)) = el b' g' t
      rw [LinearIsometryEquiv.symm_apply_apply]
    rw [e1]
    by_cases c' : ⟪c, g' v₀⟫_ℝ = 0
    · obtain ⟨k, hk⟩ := K1 g' hg' c hc c'
      exact (line (g' a) c _ _ k hk (nz c hc k _ hk) (off b g hg _ (orb g' hg' a ha))
        (off b' g' hg' _ (orb g' hg' a ha)) hb'.symm).mp pos
    · refine (near b' g' hg' c hc c').mp ?_
      by_cases c0 : ⟪c, g v₀⟫_ℝ = 0
      · obtain ⟨k, hk⟩ := K1 g hg c hc c0
        have ne : ⟪g a, g' v₀⟫_ℝ ≠ 0 := fun z => c' (by rw [hk, inner_smul_left, z, mul_zero])
        exact (line (g a) c _ _ k hk (nz c hc k _ hk) (off b g hg _ (orb g hg a ha)) ne
          (hb ne)).mp pos
      · exact (agree c hc c0 c').mp ((near b g hg c hc c0).mpr pos)
  have ss := h.square ha
  rw [Finset.mem_insert, Finset.mem_singleton]
  cases b <;> cases b' <;> simp only [el, Bool.false_eq_true, ite_false, ite_true] at eq
  · exact Or.inl (mul_right_cancel eq)
  · exact Or.inr eq
  · right; rw [← eq, mul_assoc, ss, mul_one]
  · exact Or.inl eq

end ChangingBlocks
