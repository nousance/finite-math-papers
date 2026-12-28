module

public import Review.BlocksMirrorProof.Enough

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Orbits of a finite reflection group -/

noncomputable section
open Finset MeasureTheory
open scoped Classical InnerProductSpace
namespace ChangingBlocks
namespace Mirrors

variable {d : ℕ}

/-- The unit normals of the mirrors of reflections in W. -/
def units (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) := {a | ‖a‖ = 1 ∧ mirror a ∈ W}

theorem mirror_neg (a : EuclideanSpace ℝ (Fin d)) : mirror (-a) = mirror a := by
  unfold mirror
  congr 2
  rw [← neg_one_smul ℝ a]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num)) a

theorem units_finite (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (fin : Finite W) : (units W).Finite := by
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

theorem units_roots {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    (fin : (units W).Finite) : Roots fin.toFinset mirror := by
  have move : ∀ {a : EuclideanSpace ℝ (Fin d)}, ‖a‖ = 1 → ∀ x y,
      ⟪mirror a x, y⟫_ℝ = ⟪x, mirror a y⟫_ℝ := by
    intro a ha x y
    rw [mirror_apply ha, mirror_apply ha, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_comm a x]
    ring
  have mem : ∀ a, a ∈ fin.toFinset ↔ ‖a‖ = 1 ∧ mirror a ∈ W := fun a => fin.mem_toFinset
  refine ⟨fun a ha => ((mem a).mp ha).1, fun a ha y => mirror_apply ((mem a).mp ha).1 y,
    fun a ha b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨ua, wa⟩ := (mem a).mp ha
    obtain ⟨ub, wb⟩ := (mem b).mp hb
    have uc : ‖mirror a b‖ = 1 := by rw [LinearIsometryEquiv.norm_map, ub]
    refine (mem _).mpr ⟨uc, ?_⟩
    have : mirror (mirror a b) = mirror a * mirror b * mirror a := by
      ext1 y
      change _ = mirror a (mirror b (mirror a y))
      rw [mirror_apply uc, mirror_apply ub (mirror a y), map_sub, map_smul, mirror_twice,
        move ua b y]
    rw [this]
    exact mul_mem (mul_mem wa wb) wa
  · obtain ⟨ua, wa⟩ := (mem a).mp ha
    exact (mem _).mpr ⟨by rwa [norm_neg], (mirror_neg a).symm ▸ wa⟩

theorem units_closure {S : Set (EuclideanSpace ℝ (Fin d))} (h0 : ∀ a ∈ S, a ≠ 0)
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    (hW : W = Subgroup.closure (mirror '' S)) (fin : (units W).Finite) :
    W ≤ Subgroup.closure {g | ∃ a ∈ fin.toFinset, g = mirror a} := by
  conv_lhs => rw [hW]
  rw [Subgroup.closure_le]
  rintro _ ⟨a, ha, rfl⟩
  refine Subgroup.subset_closure ⟨‖a‖⁻¹ • a, fin.mem_toFinset.mpr ⟨unit_norm (h0 a ha), ?_⟩,
    (mirror_unit a (h0 a ha)).symm⟩
  rw [mirror_unit a (h0 a ha), hW]
  exact Subgroup.subset_closure ⟨a, ha, rfl⟩

/-- An element of W is determined by the sides of the mirrors on which it puts u. -/
theorem same_sides {S : Set (EuclideanSpace ℝ (Fin d))} (h0 : ∀ a ∈ S, a ≠ 0)
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    (hW : W = Subgroup.closure (mirror '' S)) (fin : (units W).Finite)
    {u : EuclideanSpace ℝ (Fin d)} (off : ∀ a ∈ units W, ⟪a, u⟫_ℝ ≠ 0)
    {g k : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)} (hg : g ∈ W) (hk : k ∈ W)
    (same : ∀ a ∈ units W, 0 < ⟪a, g u⟫_ℝ → 0 < ⟪a, k u⟫_ℝ) : g = k := by
  have R := units_roots fin
  have cl := units_closure h0 hW fin
  have : g⁻¹ * k = 1 := by
    refine R.free (u := u) (fun a ha => off a (fin.mem_toFinset.mp ha))
      (cl (mul_mem (inv_mem hg) hk)) fun a ha pa => ?_
    have h1 := fin.mem_toFinset.mp (R.orbit (cl hg) a ha)
    have h2 := same (g a) h1 (by
      have := inner_symm_apply g (g a) u
      rw [LinearIsometryEquiv.symm_apply_apply] at this
      rw [this]; exact pa)
    have h3 := inner_symm_apply g⁻¹ a (k u)
    change 0 < ⟪a, g⁻¹ (k u)⟫_ℝ
    rw [h3]
    exact h2
  exact (inv_mul_eq_one.mp this)

theorem finite_of_units {S : Set (EuclideanSpace ℝ (Fin d))} (h0 : ∀ a ∈ S, a ≠ 0)
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    (hW : W = Subgroup.closure (mirror '' S)) (fin : (units W).Finite) : Finite W := by
  have nz : ∀ a ∈ units W, a ≠ 0 := fun a ha e => by
    have := ha.1
    rw [e, norm_zero] at this
    norm_num at this
  obtain ⟨u, hu⟩ := exists_off fin.toFinset fun a ha => nz a (fin.mem_toFinset.mp ha)
  refine Finite.of_injective (β := Finset.powerset fin.toFinset)
    (fun g => ⟨fin.toFinset.filter fun a => 0 < ⟪a, g.1 u⟫_ℝ,
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩) fun g k e => ?_
  refine Subtype.ext (same_sides h0 hW fin (fun a ha => hu a (fin.mem_toFinset.mpr ha))
    g.2 k.2 fun a ha pa => ?_)
  have : a ∈ fin.toFinset.filter fun a => 0 < ⟪a, g.1 u⟫_ℝ :=
    Finset.mem_filter.mpr ⟨fin.mem_toFinset.mpr ha, pa⟩
  have e' : (fin.toFinset.filter fun a => 0 < ⟪a, g.1 u⟫_ℝ) =
    fin.toFinset.filter fun a => 0 < ⟪a, k.1 u⟫_ℝ := congrArg Subtype.val e
  rw [e'] at this
  exact (Finset.mem_filter.mp this).2

theorem sgn_cases {S : Set (EuclideanSpace ℝ (Fin d))} (h0 : ∀ a ∈ S, a ≠ 0)
    {g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hg : g ∈ Subgroup.closure (mirror '' S)) : sgn g = 1 ∨ sgn g = -1 := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact Or.inl sgn_one
  | mul_left x hx y _ ih =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [sgn_mul, sgn_mirror (h0 a ha)]
    rcases ih with h | h <;> rw [h] <;> norm_num
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [inv_eq_of_mul_eq_one_left (mirror_mul a), sgn_mul, sgn_mirror (h0 a ha)]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- The two halves of a free orbit in K. -/
theorem invisible (S : Set (EuclideanSpace ℝ (Fin d))) (nonempty : S.Nonempty)
    (h0 : ∀ a ∈ S, a ≠ 0) (K : Set (EuclideanSpace ℝ (Fin d))) (compact : IsCompact K)
    (inner : 0 ∈ interior K)
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hW : W = Subgroup.closure (mirror '' S)) (fin : Finite W) :
    ∃ s t : Finset K, 2 * s.card = Nat.card W ∧ 2 * t.card = Nat.card W ∧
      ∃ μ ν : Measure K, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
        (∀ᵐ p ∂μ, p ∈ s) ∧ (∀ᵐ p ∂ν, p ∈ t) ∧
        (∀ p ∈ s, μ.real {p} = 1 / s.card) ∧ (∀ p ∈ t, ν.real {p} = 1 / t.card) ∧
        ∀ (_ : ℕ), ∀ a ∈ S, ∀ P : MvPolynomial (Fin d) ℝ,
          (∀ y, val P (mirror a y) = val P y) → ∫ p : K, val P p ∂μ = ∫ p : K, val P p ∂ν := by
  have finU := units_finite W fin
  have nz : ∀ a ∈ units W, a ≠ 0 := fun a ha e => by
    have := ha.1
    rw [e, norm_zero] at this
    norm_num at this
  obtain ⟨u, hu⟩ := exists_off finU.toFinset fun a ha => nz a (finU.mem_toFinset.mp ha)
  obtain ⟨δ, hδ, ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inner)
  -- a point near 0 off all mirrors
  set c := δ / (2 * (‖u‖ + 1)) with hc
  have cpos : 0 < c := by positivity
  set q := c • u with hq
  have nq : ‖q‖ < δ := by
    rw [hq, norm_smul, Real.norm_of_nonneg cpos.le, hc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg u]
  have offq : ∀ a ∈ units W, ⟪a, q⟫_ℝ ≠ 0 := fun a ha => by
    rw [hq, inner_smul_right]
    exact mul_ne_zero cpos.ne' (hu a (finU.mem_toFinset.mpr ha))
  let pt : (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) → K := fun g =>
    ⟨g q, ball (by rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]; exact nq)⟩
  let G : Finset (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (Set.toFinite (W : Set _)).toFinset
  have hG : ∀ g, g ∈ G ↔ g ∈ W := fun g => by simp [G]
  have card : Nat.card W = G.card := by
    change Nat.card ((W : Set (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) : Type) = _
    exact Nat.card_eq_card_finite_toFinset (Set.toFinite _)
  have inj : ∀ g ∈ G, ∀ k ∈ G, pt g = pt k → g = k := fun g hg k hk e =>
    same_sides h0 hW finU offq ((hG g).mp hg) ((hG k).mp hk) fun a _ pa => by
      have : g q = k q := congrArg Subtype.val e
      rwa [← this]
  let A := G.filter fun g => sgn g = 1
  let B := G.filter fun g => sgn g = -1
  have mW : ∀ a ∈ S, mirror a ∈ W := fun a ha => hW ▸ Subgroup.subset_closure ⟨a, ha, rfl⟩
  have shift : ∀ a ∈ S, ∀ f : (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) → ℝ,
      (∀ g, f (mirror a * g) = f g) → ∑ g ∈ A, f g = ∑ g ∈ B, f g := by
    intro a ha f hf
    refine Finset.sum_bij' (fun g _ => mirror a * g) (fun g _ => mirror a * g)
      (fun g hg => ?_) (fun g hg => ?_) (fun g _ => ?_) (fun g _ => ?_) fun g _ => (hf g).symm
    · obtain ⟨hg, k⟩ := Finset.mem_filter.mp hg
      refine Finset.mem_filter.mpr ⟨(hG _).mpr (mul_mem (mW a ha) ((hG g).mp hg)), ?_⟩
      rw [sgn_mul, sgn_mirror (h0 a ha), k]; norm_num
    · obtain ⟨hg, k⟩ := Finset.mem_filter.mp hg
      refine Finset.mem_filter.mpr ⟨(hG _).mpr (mul_mem (mW a ha) ((hG g).mp hg)), ?_⟩
      rw [sgn_mul, sgn_mirror (h0 a ha), k]; norm_num
    · rw [← mul_assoc, mirror_mul, one_mul]
    · rw [← mul_assoc, mirror_mul, one_mul]
  obtain ⟨a₀, ha₀⟩ := nonempty
  have cAB : A.card = B.card := by
    have := shift a₀ ha₀ (fun _ => 1) fun _ => rfl
    simpa using this
  have dAB : Disjoint A B := Finset.disjoint_filter.mpr fun g _ h k => by
    rw [h] at k; norm_num at k
  have uAB : A ∪ B = G := by
    ext g
    simp only [A, B, Finset.mem_union, Finset.mem_filter, ← and_or_left]
    exact ⟨fun h => h.1, fun h => ⟨h, sgn_cases h0 (hW ▸ (hG g).mp h)⟩⟩
  have sum : A.card + B.card = G.card := by rw [← uAB, Finset.card_union_of_disjoint dAB]
  have injA : Set.InjOn pt A := fun g hg k hk =>
    inj g (Finset.mem_filter.mp hg).1 k (Finset.mem_filter.mp hk).1
  have injB : Set.InjOn pt B := fun g hg k hk =>
    inj g (Finset.mem_filter.mp hg).1 k (Finset.mem_filter.mp hk).1
  have cs : (A.image pt).card = A.card := Finset.card_image_of_injOn injA
  have ct : (B.image pt).card = B.card := Finset.card_image_of_injOn injB
  have one : 1 ∈ A := Finset.mem_filter.mpr ⟨(hG 1).mpr W.one_mem, sgn_one⟩
  have pA : 0 < A.card := Finset.card_pos.mpr ⟨1, one⟩
  have cK : CompactSpace K := isCompact_iff_compactSpace.mp compact
  have weight : ∀ s : Finset K, 0 < s.card → ∑ _x ∈ s, (1 : ℝ) / s.card = 1 := fun s hs => by
    have : (s.card : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have atom : ∀ s : Finset K, ∀ p ∈ s,
      (LostPrinciple.masses s fun _ => (1 : ℝ) / s.card).real {p} = 1 / s.card := by
    intro s p hp
    unfold LostPrinciple.masses Measure.real
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem p hp fun x _ ne => by simp [ne]]
    simp
  refine ⟨A.image pt, B.image pt, by omega, by omega,
    LostPrinciple.masses (A.image pt) (fun _ => 1 / (A.image pt).card),
    LostPrinciple.masses (B.image pt) (fun _ => 1 / (B.image pt).card),
    LostPrinciple.masses_law (fun _ _ => by positivity) (weight _ (by omega)),
    LostPrinciple.masses_law (fun _ _ => by positivity) (weight _ (by omega)), fun e => ?_,
    LostPrinciple.masses_carried fun x hx k => absurd hx k,
    LostPrinciple.masses_carried fun x hx k => absurd hx k, atom _, atom _, fun _ a ha P hP => ?_⟩
  · have h1 := atom (A.image pt) (pt 1) (Finset.mem_image_of_mem _ one)
    have h2 : ∀ᵐ x ∂LostPrinciple.masses (B.image pt) (fun _ => 1 / ((B.image pt).card : ℝ)),
        x ∈ B.image pt := LostPrinciple.masses_carried fun x hx k => absurd hx k
    rw [e] at h1
    have h3 : pt 1 ∉ B.image pt := fun k => by
      obtain ⟨g, hg, k⟩ := Finset.mem_image.mp k
      have := inj g (Finset.mem_filter.mp hg).1 1 (Finset.mem_filter.mp one).1 k
      exact Finset.disjoint_left.mp dAB one (this ▸ hg)
    have h4 : LostPrinciple.masses (B.image pt) (fun _ => 1 / ((B.image pt).card : ℝ)) {pt 1} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr h3) (ae_iff.mp h2)
    rw [Measure.real, h4, cs] at h1
    have : (0 : ℝ) < 1 / A.card := by positivity
    rw [← h1] at this
    exact lt_irrefl _ this
  · have i := fun s : Finset K => LostPrinciple.masses_integral (C := s)
      (v := fun _ => (1 : ℝ) / s.card) (fun _ _ => by positivity) (onK P)
    refine (i _).trans (Eq.trans ?_ (i _).symm)
    rw [Finset.sum_image injA, Finset.sum_image injB, ← Finset.mul_sum, ← Finset.mul_sum, cs, ct,
      cAB]
    congr 1
    exact shift a ha (fun g => val P (g q)) fun g => hP (g q)

end Mirrors
end ChangingBlocks
