module

public import Review.BinaryProductProof.DirectionWedge

@[expose] public section

/-! # Facets through a vertex, and affine equivalence -/

noncomputable section
namespace SignProjection.Polytope

open Set Module
open scoped Classical

variable {d : ℕ} {K L : Set (Space d)} {o x y z : Space d}

/-! ## Affine equivalence -/

theorem AffineEquivalent.symm (h : AffineEquivalent K L) : AffineEquivalent L K := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e.symm, by rw [← image_comp]; simp⟩

theorem AffineEquivalent.trans {M : Set (Space d)} (h : AffineEquivalent K L)
    (h' : AffineEquivalent L M) : AffineEquivalent K M := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨f, rfl⟩ := h'
  exact ⟨e.trans f, by rw [← image_comp]; rfl⟩

theorem image_facets (e : Space d ≃ᵃ[ℝ] Space d) (K : Set (Space d)) :
    facets (e '' K) = (fun F => e '' F) '' facets K := by
  ext G; constructor
  · intro hG
    have back : ∀ S : Set (Space d), e.symm '' (e '' S) = S := fun S => by
      rw [← image_comp]; simp
    have forth : e '' (e.symm '' G) = G := by rw [← image_comp]; simp
    have := Facet.image e.symm hG
    rw [back] at this
    exact ⟨_, this, forth⟩
  · rintro ⟨F, hF, rfl⟩
    exact Facet.image e hF

theorem image_span (e : Space d ≃ᵃ[ℝ] Space d) (F : Set (Space d)) :
    vectorSpan ℝ (e '' F) = (vectorSpan ℝ F).map e.linear.toLinearMap := by
  rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
  exact congrArg _ e.toAffineMap.image_vsub_image

theorem AffineEquivalent.directions_card (h : AffineEquivalent K L) :
    (directions L).ncard = (directions K).ncard := by
  obtain ⟨e, rfl⟩ := h
  have : directions (e '' K) = (Submodule.map e.linear.toLinearMap) '' directions K := by
    ext W; constructor
    · rintro ⟨G, hG, rfl⟩
      rw [image_facets] at hG
      obtain ⟨F, hF, rfl⟩ := hG
      exact ⟨_, ⟨F, hF, rfl⟩, (image_span e F).symm⟩
    · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩
      exact ⟨_, Facet.image e hF, image_span e F⟩
  rw [this]
  exact (Submodule.map_injective_of_injective e.linear.injective).injOn.ncard_image

/-- Every vertex misses a facet without a parallel facet. -/
def Missing (K : Set (Space d)) : Prop :=
  ∀ x ∈ vertices K, ∃ F ∈ facets K, x ∉ F ∧ ∀ G ∈ facets K, vectorSpan ℝ G = vectorSpan ℝ F → G = F

theorem AffineEquivalent.missing (h : AffineEquivalent K L) (m : Missing L) : Missing K := by
  obtain ⟨e, rfl⟩ := h.symm
  intro x hx
  rw [image_vertices] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨F, hF, no, one⟩ := m x hx
  refine ⟨_, Facet.image e hF, ?_, ?_⟩
  · rintro ⟨w, hw, eq⟩
    exact no (e.injective eq ▸ hw)
  · intro G hG eq
    rw [image_facets] at hG
    obtain ⟨G, hG, rfl⟩ := hG
    rw [image_span, image_span] at eq
    rw [one G hG (Submodule.map_injective_of_injective e.linear.injective eq)]

/-! ## Facets through a vertex -/

theorem Body.directions_finite (h : Body K) (dp : 1 ≤ d) : (directions K).Finite := by
  obtain ⟨o, ho⟩ := h.interior_nonempty
  let _ := h.fintype_direction (o := o)
  rw [h.directions_eq dp ho]
  exact finite_range _

theorem TwoLevel.through_injective (h : TwoLevel K) (dp : 1 ≤ d) (hx : x ∈ vertices K) :
    InjOn (fun F : Set (Space d) => vectorSpan ℝ F) (through K x) := by
  obtain ⟨o, ho⟩ := h.1.interior_nonempty
  intro F hF G hG e
  by_contra ne
  obtain ⟨y, hy, rfl⟩ := h.1.exists_normal ho hF.1
  obtain ⟨z, hz, rfl⟩ := h.1.exists_normal ho hG.1
  have m := (h.1.parallel_iff dp hy hz).1 ⟨ne, e⟩
  exact (h.mate_value dp ho hy hz m hx).1 hG.2.2 hF.2.2

theorem TwoLevel.through_le (h : TwoLevel K) (dp : 1 ≤ d) (hx : x ∈ vertices K) :
    (through K x).ncard ≤ (directions K).ncard :=
  ncard_le_ncard_of_injOn _ (fun F hF => ⟨F, hF.1, rfl⟩) (h.through_injective dp hx)
    (h.1.directions_finite dp)

theorem TwoLevel.through_lt (h : TwoLevel K) (dp : 1 ≤ d) (hx : x ∈ vertices K)
    (m : Missing K) : (through K x).ncard < (directions K).ncard := by
  obtain ⟨F, hF, no, one⟩ := m x hx
  rw [← (h.through_injective dp hx).ncard_image]
  refine ncard_lt_ncard ⟨?_, fun sub => ?_⟩ (h.1.directions_finite dp)
  · rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, hG.1, rfl⟩
  · obtain ⟨G, hG, e⟩ := sub ⟨F, hF, rfl⟩
    have := one G hG.1 e
    subst this
    exact no hG.2

theorem Body.facets_le (h : Body K) (dp : 1 ≤ d) :
    (facets K).ncard ≤ 2 * (directions K).ncard := by
  obtain ⟨o, ho⟩ := h.interior_nonempty
  let _ := h.fintype_vertex
  let _ := h.fintype_direction (o := o)
  rw [(h.count dp ho).1, h.directions_card dp ho]
  have := Finset.card_le_univ (pairs K o)
  omega

theorem Body.every_paired (h : Body K) (dp : 1 ≤ d) (ho : o ∈ interior K)
    (all : (facets K).ncard = 2 * (directions K).ncard) (hy : y ∈ normals K o) : Paired K o y := by
  let _ := h.fintype_vertex
  let _ := h.fintype_direction (o := o)
  rw [(h.count dp ho).1, h.directions_card dp ho] at all
  have full : pairs K o = Finset.univ := Finset.eq_univ_of_card _ (by omega)
  by_contra no
  have f : First K o y := ⟨hy, fun z hz m => (no ⟨z, hz, m⟩).elim⟩
  have : (⟨y, f⟩ : Direction K o) ∈ pairs K o := by rw [full]; exact Finset.mem_univ _
  exact no (Finset.mem_filter.1 this).2

theorem TwoLevel.through_eq (h : TwoLevel K) (dp : 1 ≤ d) (hx : x ∈ vertices K)
    (all : (facets K).ncard = 2 * (directions K).ncard) :
    (through K x).ncard = (directions K).ncard := by
  obtain ⟨o, ho⟩ := h.1.interior_nonempty
  rw [← (h.through_injective dp hx).ncard_image]
  congr 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, hG.1, rfl⟩
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h.1.exists_normal ho hF
    by_cases t : y ⬝ᵥ (x - o) = 1
    · exact ⟨_, ⟨hF, extremePoints_subset hx, t⟩, rfl⟩
    · obtain ⟨z, hz, m⟩ := h.1.every_paired dp ho all hy
      refine ⟨face K o z, ⟨h.1.facet dp hz, extremePoints_subset hx,
        (h.mate_value dp ho hy hz m hx).2 t⟩, ?_⟩
      exact (((h.1.parallel_iff dp hy hz).2 m).2).symm

theorem TwoLevel.missing_lt (h : TwoLevel K) (dp : 1 ≤ d) (m : Missing K) :
    (facets K).ncard < 2 * (directions K).ncard := by
  refine lt_of_le_of_ne (h.1.facets_le dp) fun all => ?_
  obtain ⟨o, ho⟩ := h.1.interior_nonempty
  obtain ⟨y, hy⟩ : (normals K o).Nonempty := by
    by_contra no
    have := h.1.normals_span ho
    rw [not_nonempty_iff_eq_empty.1 no, Submodule.span_empty] at this
    have := congrArg (fun U : Submodule ℝ (Space d) => finrank ℝ U) this
    simp only [finrank_bot, finrank_top, finrank_fin_fun] at this
    omega
  obtain ⟨x, hx, -⟩ := tight_nonempty dp (h.1.tight_span hy)
  have := h.through_lt dp hx m
  rw [h.through_eq dp hx all] at this
  exact lt_irrefl _ this

/-- A centrally symmetric polytope has two facets in each direction. -/
theorem TwoLevel.symmetric_facets (h : TwoLevel K) (dp : 1 ≤ d) (sym : ∀ x ∈ K, -x ∈ K) :
    (facets K).ncard = 2 * (directions K).ncard := by
  have inner : (0 : Space d) ∈ interior K := by
    obtain ⟨o, ho⟩ := h.1.interior_nonempty
    have := h.1.convex.combo_interior_self_mem_interior ho (sym o (interior_subset ho))
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  have img : (LinearEquiv.neg ℝ : Space d ≃ₗ[ℝ] Space d).toAffineEquiv '' K = K := by
    ext x; constructor
    · rintro ⟨x, hx, rfl⟩; exact sym x hx
    · intro hx; exact ⟨-x, sym x hx, neg_neg x⟩
  have vsym : ∀ x ∈ vertices K, (2 : ℝ) • (0 : Space d) - x ∈ vertices K := by
    intro x hx
    rw [smul_zero, zero_sub, ← img, image_vertices]
    exact ⟨x, hx, rfl⟩
  have p := h.pairing dp inner vsym
  let _ := h.1.fintype_vertex
  let _ := h.1.fintype_direction (o := 0)
  have full : pairs K 0 = Finset.univ := by
    refine Finset.filter_true_of_mem fun y _ => ⟨-y.val, p.neg' _ y.property.1, -1, by norm_num, ?_⟩
    simp
  rw [(h.1.count dp inner).1, h.1.directions_card dp inner, full, Finset.card_univ]
  omega

/-! ## Models -/

theorem prism_directions {s : ℕ} (hs : 1 ≤ s) (le : s ≤ d) :
    (directions (prism (d := d) s)).ncard = 2 ^ (s - 1) + (d - s) := by
  obtain ⟨⟨two, -, f⟩, -⟩ := models hs le
  have := two.symmetric_facets (by omega) fun x hx => by
    refine ⟨?_, fun i hi => ?_⟩
    · simpa using hx.1
    · simpa using hx.2 i hi
  rw [f] at this
  have : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  omega

theorem Frame.missing {J : Type} [Fintype J] {X : Set (Space d)} {a : J → Space d} {c : J → ℝ}
    (F : Frame X a c) (h : ∀ x ∈ X, ∃ j, a j ⬝ᵥ x ≠ c j ∧ ∀ i (r : ℝ), a j = r • a i → i = j) :
    Missing (convexHull ℝ X) := by
  intro x hx
  rw [F.vertices_eq] at hx
  obtain ⟨j, ne, one⟩ := h x hx
  refine ⟨_, F.facet j, fun m => ne m.2, fun G hG e => ?_⟩
  obtain ⟨i, rfl⟩ := F.exists_part hG
  rw [F.part_span, F.part_span] at e
  obtain ⟨r, e⟩ := F.proportional e
  rw [one i r e]

variable {m k : ℕ}

theorem Pyramid.missing (hm : 1 ≤ m) (hk : 1 ≤ k) : Missing (pyramid (d := m + k) m) := by
  rw [← hull_eq]
  refine (frame hm).missing ?_
  rintro _ ⟨w | j, rfl⟩
  · refine ⟨.inl (⟨0, hm⟩, !w ⟨0, hm⟩), ?_, fun i r e => apart hk _ _ r e⟩
    cases e : w ⟨0, hm⟩ <;> simp [normal, point, bound, dot_append, digit, e]
  · refine ⟨.inr j, ?_, fun i r e => apart hk _ _ r e⟩
    simp [normal, point, bound, dot_append]

theorem Wedge.missing (hm : 2 ≤ m) : Missing (wedge (d := m + k) m) := by
  rw [← hull_eq]
  refine (frame (by omega)).missing ?_
  rintro _ ⟨⟨o, w⟩, rfl⟩
  refine ⟨.inl o, ?_, fun i r e => ?_⟩
  · rcases o with _ | i <;> simp [normal, point, bound, dot_append, corner]
  · have := apart hm _ _ r e
    rcases i with i | i
    · rw [show i = o by simpa [way] using this]
    · simp [way] at this

/-! ## The cube -/

def cube {d : ℕ} : Set (Space d) := {x | ∀ i, |x i| ≤ 1}

def box (d : ℕ) : Set (Space d) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

theorem cube_eq (dp : 1 ≤ d) : cube (d := d) = prism 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' dp
  ext x
  have s : ∑ i : Fin (n + 1) with i.val < 1, |x i| = |x 0| := by
    rw [Finset.sum_filter, Fin.sum_univ_succ]; simp
  change _ ↔ (_ ∧ _)
  rw [s]
  refine ⟨fun h => ⟨h 0, fun i _ => h i⟩, fun h i => ?_⟩
  by_cases e : i = 0
  · rw [e]; exact h.1
  · exact h.2 i (Nat.one_le_iff_ne_zero.2 fun z => e (Fin.ext z))

theorem box_cube : AffineEquivalent (box d) cube := by
  let e : Space d ≃ᵃ[ℝ] Space d :=
    (LinearEquiv.smulOfNeZero ℝ (Space d) (2 : ℝ) two_ne_zero).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℝ (Space d) fun _ => -1)
  have val : ∀ x i, e x i = -1 + 2 * x i := fun x i => rfl
  refine ⟨e, ?_⟩
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩ i
    rw [val, abs_le]
    constructor <;> linarith [(hx i).1, (hx i).2]
  · intro hy
    refine ⟨fun i => (y i + 1) / 2, fun i => ?_, ?_⟩
    · have := abs_le.1 (hy i)
      constructor <;> linarith
    · funext i; rw [val]; ring

theorem pyramid_box : pyramid (d := m + 0) m = box (m + 0) := by
  rw [← Pyramid.hull_eq]
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · have cv : Convex ℝ (box (m + 0)) := by
      intro a ha b hb s t sn tn st i
      change 0 ≤ s * a i + t * b i ∧ s * a i + t * b i ≤ 1
      have := mul_nonneg sn (ha i).1
      have := mul_nonneg tn (hb i).1
      have := mul_le_mul_of_nonneg_left (ha i).2 sn
      have := mul_le_mul_of_nonneg_left (hb i).2 tn
      constructor <;> linarith
    refine convexHull_min ?_ cv hx
    rintro _ ⟨w | j, rfl⟩ i
    · refine Fin.addCases (fun i => ?_) (fun i => i.elim0) i
      simp only [Pyramid.point, Fin.append_left]
      cases w i <;> simp [digit]
    · exact j.elim0
  · set C := convexHull ℝ (range (Pyramid.point : Pyramid.Point m 0 → Space (m + 0))) with hC
    have key : (Fin.append (fun i => x (Fin.castAdd 0 i)) 0 : Space (m + 0)) ∈ C := by
      refine cube_hull (S := {y | (Fin.append y 0 : Space (m + 0)) ∈ C}) ?_ ?_ fun i => hx _
      · intro a ha b hb s t sn tn st
        have := (convex_convexHull ℝ _) ha hb sn tn st
        change (Fin.append (s • a + t • b) 0 : Space (m + 0)) ∈ C
        convert this using 1
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => i.elim0) i
        simp only [Pi.add_apply, Pi.smul_apply, Fin.append_left]
      · intro w
        exact subset_convexHull ℝ _ ⟨.inl w, rfl⟩
    convert key using 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => i.elim0) i
    rw [Fin.append_left]

theorem wedge_box : wedge (d := 1) 1 = box 1 := by
  ext x
  have s : ∑ i : Fin 1 with i.val < 1, x i = x 0 := by
    rw [Finset.sum_filter]; simp
  change (_ ∧ _ ∧ _) ↔ _
  rw [s]
  constructor
  · rintro ⟨a, b, -⟩ i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨a 0, b⟩
  · intro h
    exact ⟨fun i => (h i).1, (h 0).2, fun i _ => (h i).2⟩

end SignProjection.Polytope
