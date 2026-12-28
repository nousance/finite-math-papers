module

public import Review.BinaryProductProof.PolytopeClass
public import Review.BinaryProductProof.FrontDefsLater
public import Review.BinaryProductProof.FrontPairs

@[expose] public section

/-! # Prism and bipyramid

A two-level polytope that is symmetric about the origin is given by its vertices and by the
normals of its facets, two finite symmetric sets with products `±1`. The prism and the
bipyramid belong to simple changes of these two sets, which are dual to each other. So
repeated steps from a segment give a two-level polytope for every pair that steps reach. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open SignProjection.Polytope
open scoped Classical Pointwise

variable {d : ℕ} {X N Q : Set (Space d)}

/-! ## One more coordinate -/

theorem extend_castSucc (x : Space d) (t : ℝ) (i : Fin d) : extend x t i.castSucc = x i := by
  simp [extend]

theorem extend_last (x : Space d) (t : ℝ) : extend x t (Fin.last d) = t := by simp [extend]

theorem exists_extend (z : Space (d+1)) : ∃ x t, z = extend x t :=
  ⟨Fin.init z, z (Fin.last d), (Fin.snoc_init_self z).symm⟩

theorem extend_ext {z z' : Space (d+1)} (h : ∀ i : Fin d, z i.castSucc = z' i.castSucc)
    (h' : z (Fin.last d) = z' (Fin.last d)) : z = z' :=
  funext fun i => Fin.lastCases h' h i

theorem extend_inj {x x' : Space d} {t t' : ℝ} :
    extend x t = extend x' t' ↔ x = x' ∧ t = t' := by
  refine ⟨fun h => ⟨funext fun i => ?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · rw [← extend_castSucc x t, h, extend_castSucc]
  · rw [← extend_last x t, h, extend_last]

theorem extend_dot (x y : Space d) (s t : ℝ) : extend y s ⬝ᵥ extend x t = y ⬝ᵥ x + s*t := by
  simp only [dotProduct, Fin.sum_univ_castSucc, extend_castSucc, extend_last]

theorem extend_neg (x : Space d) (t : ℝ) : -extend x t = extend (-x) (-t) :=
  extend_ext (fun i => by simp only [Pi.neg_apply, extend_castSucc])
    (by simp only [Pi.neg_apply, extend_last])

theorem extend_combo (x y : Space d) (s t a b : ℝ) :
    a • extend x s + b • extend y t = extend (a • x + b • y) (a*s + b*t) :=
  extend_ext (fun i => by simp only [Pi.add_apply, Pi.smul_apply, extend_castSucc])
    (by simp only [Pi.add_apply, Pi.smul_apply, extend_last, smul_eq_mul])

theorem extend_zero : extend (0 : Space d) 0 = 0 :=
  extend_ext (fun i => by simp only [Pi.zero_apply, extend_castSucc])
    (by simp only [Pi.zero_apply, extend_last])

/-- A slice of the hull. -/
theorem slice {S : Set (Space (d+1))} {t : ℝ} (h : ∀ x ∈ X, extend x t ∈ convexHull ℝ S)
    {x : Space d} (hx : x ∈ convexHull ℝ X) : extend x t ∈ convexHull ℝ S := by
  have cv : Convex ℝ {x : Space d | extend x t ∈ convexHull ℝ S} := by
    intro x hx y hy a b ha hb ab
    have := convex_convexHull ℝ S hx hy ha hb ab
    rwa [extend_combo, ← add_mul, ab, one_mul] at this
  exact convexHull_min (fun x hx => h x hx) cv hx

/-- A segment in the hull. -/
theorem segment_mem {S : Set (Space (d+1))} {x : Space d} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (h : extend x 1 ∈ convexHull ℝ S) (h' : extend x (-1) ∈ convexHull ℝ S) :
    extend x t ∈ convexHull ℝ S := by
  have := convex_convexHull ℝ S h h' (a := (1+t)/2) (b := (1-t)/2) (by linarith [ht.1])
    (by linarith [ht.2]) (by ring)
  rw [extend_combo, ← add_smul, show (1+t)/2 + (1-t)/2 = 1 by ring, one_smul,
    show (1+t)/2*1 + (1-t)/2*(-1) = t by ring] at this
  exact this

/-! ## The two steps for pairs of sets -/

/-- The vertices of the prism, and the forms of the bipyramid. -/
def twoLayers (X : Set (Space d)) : Set (Space (d+1)) :=
  {z | ∃ x ∈ X, ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ z = extend x t}

/-- The vertices of the bipyramid, and the forms of the prism. -/
def twoPoints (X : Set (Space d)) : Set (Space (d+1)) :=
  {z | ∃ x ∈ X, z = extend x 0} ∪ {extend 0 1, extend 0 (-1)}

theorem twoLayers_eq : twoLayers X = (fun x => extend x 1) '' X ∪ (fun x => extend x (-1)) '' X := by
  ext z
  constructor
  · rintro ⟨x, hx, t, rfl | rfl, rfl⟩
    · exact .inl ⟨x, hx, rfl⟩
    · exact .inr ⟨x, hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, hx, 1, .inl rfl, rfl⟩
    · exact ⟨x, hx, -1, .inr rfl, rfl⟩

theorem twoPoints_eq : twoPoints X = (fun x => extend x 0) '' X ∪ {extend 0 1, extend 0 (-1)} := by
  ext z
  simp only [twoPoints, mem_union, mem_ofPred_eq, mem_image, eq_comm (a := z)]

theorem extend_injective (t : ℝ) : Function.Injective fun x : Space d => extend x t :=
  fun _ _ h => (extend_inj.1 h).1

theorem twoLayers_finite (h : X.Finite) : (twoLayers X).Finite := by
  rw [twoLayers_eq]; exact (h.image _).union (h.image _)

theorem twoPoints_finite (h : X.Finite) : (twoPoints X).Finite := by
  rw [twoPoints_eq]; exact (h.image _).union (toFinite _)

theorem twoLayers_ncard (h : X.Finite) : (twoLayers X).ncard = 2*X.ncard := by
  rw [twoLayers_eq, ncard_union_eq _ (h.image _) (h.image _),
    ncard_image_of_injective _ (extend_injective _), ncard_image_of_injective _ (extend_injective _),
    two_mul]
  rw [disjoint_left]
  rintro _ ⟨x, _, rfl⟩ ⟨y, _, e⟩
  have := (extend_inj.1 e).2
  norm_num at this

theorem twoPoints_ncard (h : X.Finite) : (twoPoints X).ncard = X.ncard+2 := by
  rw [twoPoints_eq, ncard_union_eq _ (h.image _) (toFinite _),
    ncard_image_of_injective _ (extend_injective _), ncard_pair]
  · intro e
    have := (extend_inj.1 e).2
    norm_num at this
  · rw [disjoint_left]
    rintro _ ⟨x, _, rfl⟩ (e | e)
    · have := (extend_inj.1 e).2
      norm_num at this
    · have := (extend_inj.1 (mem_singleton_iff.1 e)).2
      norm_num at this

theorem twoLayers_pairing (p : Pairing X N) (pos : 1 ≤ d) :
    Pairing (twoLayers X) (twoPoints N) where
  finite := twoLayers_finite p.finite
  finite' := twoPoints_finite p.finite'
  neg := by
    rintro _ ⟨x, hx, t, ht, rfl⟩
    exact ⟨-x, p.neg x hx, -t, by rcases ht with rfl | rfl <;> simp, extend_neg x t⟩
  neg' := by
    rintro _ (⟨y, hy, rfl⟩ | rfl | e)
    · exact .inl ⟨-y, p.neg' y hy, by rw [extend_neg, neg_zero]⟩
    · exact .inr (.inr (by rw [extend_neg, neg_zero]; rfl))
    · rw [mem_singleton_iff.1 e, extend_neg, neg_zero, neg_neg]; exact .inr (.inl rfl)
  span := by
    refine span_top fun z hz => ?_
    obtain ⟨u, s, rfl⟩ := exists_extend z
    have dot : ∀ x ∈ X, x ⬝ᵥ u + s = 0 ∧ x ⬝ᵥ u - s = 0 := fun x hx => by
      have h1 := hz _ ⟨x, hx, 1, .inl rfl, rfl⟩
      have h2 := hz _ ⟨x, hx, -1, .inr rfl, rfl⟩
      rw [extend_dot] at h1 h2
      exact ⟨by linarith, by linarith⟩
    obtain ⟨x, hx⟩ := p.nonempty pos
    have s0 : s = 0 := by linarith [(dot x hx).1, (dot x hx).2]
    have u0 : u = 0 := zero_of_span p.span fun x hx => by linarith [(dot x hx).1, (dot x hx).2]
    rw [s0, u0, extend_zero]
  span' := by
    refine span_top fun z hz => ?_
    obtain ⟨u, s, rfl⟩ := exists_extend z
    have s0 := hz _ (.inr (.inl rfl))
    rw [extend_dot, zero_dotProduct, zero_add, one_mul] at s0
    have u0 : u = 0 := zero_of_span p.span' fun y hy => by
      have := hz _ (.inl ⟨y, hy, rfl⟩)
      rwa [extend_dot, zero_mul, add_zero] at this
    rw [s0, u0, extend_zero]
  sign := by
    rintro _ ⟨x, hx, t, ht, rfl⟩ _ (⟨y, hy, rfl⟩ | rfl | e)
    · rw [extend_dot, zero_mul, add_zero]; exact p.sign x hx y hy
    · rw [extend_dot, zero_dotProduct, zero_add, one_mul]; exact ht
    · rw [mem_singleton_iff.1 e, extend_dot, zero_dotProduct, zero_add]
      rcases ht with rfl | rfl
      · right; norm_num
      · left; norm_num

theorem mem_prism {x : Space d} {t : ℝ} : extend x t ∈ prismOver Q ↔ x ∈ Q ∧ |t| ≤ 1 := by
  rw [abs_le]
  constructor
  · rintro ⟨y, hy, s, hs, e⟩
    obtain ⟨rfl, rfl⟩ := extend_inj.1 e
    exact ⟨hy, hs⟩
  · rintro ⟨hx, ht⟩
    exact ⟨x, hx, t, ht, rfl⟩

theorem prism_hull : convexHull ℝ (twoLayers X) = prismOver (convexHull ℝ X) := by
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨x, hx, t, ht, rfl⟩
      exact mem_prism.2 ⟨subset_convexHull ℝ X hx, by rcases ht with rfl | rfl <;> simp⟩
    · rintro _ ⟨x, hx, s, hs, rfl⟩ _ ⟨y, hy, t, ht, rfl⟩ a b ha hb ab
      rw [extend_combo]
      exact ⟨_, convex_convexHull ℝ X hx hy ha hb ab, _, convex_Icc (-1 : ℝ) 1 hs ht ha hb ab, rfl⟩
  · rintro _ ⟨x, hx, t, ht, rfl⟩
    refine segment_mem ht (slice (fun y hy => ?_) hx) (slice (fun y hy => ?_) hx)
    · exact subset_convexHull ℝ _ ⟨y, hy, 1, .inl rfl, rfl⟩
    · exact subset_convexHull ℝ _ ⟨y, hy, -1, .inr rfl, rfl⟩

theorem prism_rep (rep : convexHull ℝ X = {x | ∀ y ∈ N, y ⬝ᵥ x ≤ 1}) :
    convexHull ℝ (twoLayers X) = {x | ∀ y ∈ twoPoints N, y ⬝ᵥ x ≤ 1} := by
  rw [prism_hull]
  ext z
  obtain ⟨x, t, rfl⟩ := exists_extend z
  rw [mem_prism, rep, abs_le]
  constructor
  · rintro ⟨hx, ht⟩ _ (⟨y, hy, rfl⟩ | rfl | e)
    · rw [extend_dot, zero_mul, add_zero]; exact hx y hy
    · rw [extend_dot, zero_dotProduct]; linarith
    · rw [mem_singleton_iff.1 e, extend_dot, zero_dotProduct]; linarith
  · intro h
    have h1 := h _ (.inr (.inl rfl))
    have h2 := h _ (.inr (.inr rfl))
    rw [extend_dot, zero_dotProduct] at h1 h2
    refine ⟨fun y hy => ?_, by linarith, by linarith⟩
    have := h _ (.inl ⟨y, hy, rfl⟩)
    rwa [extend_dot, zero_mul, add_zero] at this

theorem bipyramid_hull : convexHull ℝ (twoPoints X) = bipyramidOver (convexHull ℝ X) := by
  apply Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ (⟨x, hx, rfl⟩ | rfl | e)
    · exact subset_convexHull ℝ _ (.inl ⟨x, subset_convexHull ℝ X hx, rfl⟩)
    · exact subset_convexHull ℝ _ (.inr ⟨1, by norm_num, rfl⟩)
    · exact subset_convexHull ℝ _ (.inr ⟨-1, by norm_num, e⟩)
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ (⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact slice (fun y hy => subset_convexHull ℝ (twoPoints X) (.inl ⟨y, hy, rfl⟩)) hx
    · exact segment_mem ht (subset_convexHull ℝ _ (.inr (.inl rfl)))
        (subset_convexHull ℝ _ (.inr (.inr rfl)))

/-- With `X` the vertices and `N` the forms, both steps act on the pairs of the library. -/
theorem prism_pairing {X N : Set (Space d)} (p : Pairing X N) (pos : 1 ≤ d)
    (rep : convexHull ℝ X = {x | ∀ y ∈ N, y ⬝ᵥ x ≤ 1}) :
    ∃ X' N' : Set (Space (d+1)), Pairing X' N' ∧ convexHull ℝ X' = prismOver (convexHull ℝ X) ∧
      convexHull ℝ X' = {x | ∀ y ∈ N', y ⬝ᵥ x ≤ 1} ∧
      X' = {z | ∃ x ∈ X, ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ z = extend x t} ∧
      N' = {z | ∃ y ∈ N, z = extend y 0} ∪ {extend 0 1, extend 0 (-1)} :=
  ⟨_, _, twoLayers_pairing p pos, prism_hull, prism_rep rep, rfl, rfl⟩

theorem bipyramid_pairing {X N : Set (Space d)} (p : Pairing X N) (pos : 1 ≤ d)
    (rep : convexHull ℝ X = {x | ∀ y ∈ N, y ⬝ᵥ x ≤ 1}) :
    ∃ X' N' : Set (Space (d+1)), Pairing X' N' ∧
      convexHull ℝ X' = bipyramidOver (convexHull ℝ X) ∧
      convexHull ℝ X' = {x | ∀ y ∈ N', y ⬝ᵥ x ≤ 1} ∧
      X' = {z | ∃ x ∈ X, z = extend x 0} ∪ {extend 0 1, extend 0 (-1)} ∧
      N' = {z | ∃ y ∈ N, ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ z = extend y t} := by
  have q := twoLayers_pairing p.symm pos
  exact ⟨_, _, q.symm, bipyramid_hull, q.bipolar (by omega) (prism_rep (p.bipolar pos rep)),
    rfl, rfl⟩

/-! ## Symmetric two-level polytopes -/

/-- The vertices and the normals of a two-level polytope that is symmetric about the origin. -/
theorem symmetric_pairing (h : TwoLevel Q) (pos : 1 ≤ d) (sym : ∀ x ∈ Q, -x ∈ Q) :
    (0 : Space d) ∈ interior Q ∧ Pairing (vertices Q) (normals Q 0) ∧
      convexHull ℝ (vertices Q) = Q ∧ Q = {x | ∀ y ∈ normals Q 0, y ⬝ᵥ x ≤ 1} := by
  have img : (LinearEquiv.neg ℝ : Space d ≃ₗ[ℝ] Space d) '' Q = Q := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; exact sym y hy
    · intro hz; exact ⟨-z, sym z hz, neg_neg z⟩
  have inner : (0 : Space d) ∈ interior Q := by
    obtain ⟨p, hp⟩ := h.1.interior_nonempty
    have hq : -p ∈ interior Q := by
      have := (Homeomorph.neg (Space d)).image_interior Q
      rw [show (Homeomorph.neg (Space d)) '' Q = Q from img] at this
      rw [← this]; exact ⟨p, hp, rfl⟩
    have := h.1.convex.interior hp hq (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)
    simpa using this
  have vert : ∀ x ∈ vertices Q, -x ∈ vertices Q := by
    intro x hx
    have := image_extremePoints (𝕜 := ℝ) (LinearEquiv.neg ℝ : Space d ≃ₗ[ℝ] Space d) Q
    rw [img] at this
    rw [vertices, ← this]
    exact ⟨x, hx, rfl⟩
  have p := h.pairing pos inner fun x hx => by rw [smul_zero, zero_sub]; exact vert x hx
  simp only [sub_zero, image_id'] at p
  refine ⟨inner, p, h.1.hull, ?_⟩
  ext x
  rw [h.1.mem_iff inner]
  simp only [sub_zero, mem_ofPred_eq]

/-- One form from each pair of opposite ones. -/
theorem half_forms (p : Pairing X N) (pos : 1 ≤ d) : ∃ L : Finset (Space d),
    2*L.card = N.ncard ∧ (↑L : Set (Space d)) ⊆ N ∧ L.Nonempty ∧ ∀ y ∈ N, y ∈ L ∨ -y ∈ L := by
  obtain ⟨x, hx⟩ := p.nonempty pos
  have fin : (N ∩ {y | y ⬝ᵥ x = 1}).Finite := p.finite'.inter_of_left _
  have fin' : (N ∩ {y | y ⬝ᵥ x = -1}).Finite := p.finite'.inter_of_left _
  have all : ∀ y ∈ N, y ∈ N ∩ {y | y ⬝ᵥ x = 1} ∨ -y ∈ N ∩ {y | y ⬝ᵥ x = 1} := by
    intro y hy
    rcases p.sign x hx y hy with e | e
    · exact .inl ⟨hy, e⟩
    · exact .inr ⟨p.neg' y hy, by change -y ⬝ᵥ x = 1; rw [neg_dotProduct, e, neg_neg]⟩
  refine ⟨fin.toFinset, ?_, by rw [Finite.coe_toFinset]; exact inter_subset_left, ?_, by simpa using all⟩
  · have split : N = (N ∩ {y | y ⬝ᵥ x = 1}) ∪ (N ∩ {y | y ⬝ᵥ x = -1}) := by
      rw [← inter_union_distrib_left, eq_comm, inter_eq_left]
      exact fun y hy => p.sign x hx y hy
    have flip : N ∩ {y | y ⬝ᵥ x = -1} = (fun y => -y) '' (N ∩ {y | y ⬝ᵥ x = 1}) := by
      ext y
      constructor
      · rintro ⟨hy, e⟩
        exact ⟨-y, ⟨p.neg' y hy, by change -y ⬝ᵥ x = 1; rw [neg_dotProduct, e, neg_neg]⟩, neg_neg y⟩
      · rintro ⟨z, ⟨hz, e⟩, rfl⟩
        exact ⟨p.neg' z hz, by change -z ⬝ᵥ x = -1; rw [neg_dotProduct, e]⟩
    have disj : Disjoint (N ∩ {y | y ⬝ᵥ x = 1}) (N ∩ {y | y ⬝ᵥ x = -1}) := by
      rw [disjoint_left]
      rintro y ⟨_, e⟩ ⟨_, e'⟩
      have : (1 : ℝ) = -1 := e.symm.trans e'
      norm_num at this
    have count := ncard_union_eq disj fin fin'
    rw [← split, flip, ncard_image_of_injective _ neg_injective] at count
    rw [count, ncard_eq_toFinset_card _ fin, two_mul]
  · obtain ⟨y, hy⟩ := p.symm.nonempty pos
    rcases all y hy with h | h
    · exact ⟨y, by simpa using h⟩
    · exact ⟨-y, by simpa using h⟩

/-- The opposite of a facet is a facet, l. 703. -/
theorem opposite_facet (h : TwoLevel Q) (pos : 1 ≤ d) (sym : ∀ x ∈ Q, -x ∈ Q)
    {F : Set (Space d)} (hF : F ∈ facets Q) :
    {x | -x ∈ F} ∈ facets Q ∧ Disjoint F {x | -x ∈ F} := by
  obtain ⟨inner, p, -, -⟩ := symmetric_pairing h pos sym
  obtain ⟨y, hy, rfl⟩ := h.1.exists_normal inner hF
  constructor
  · have : {x | -x ∈ face Q 0 y} = face Q 0 (-y) := by
      ext x
      simp only [face, sub_zero, mem_ofPred_eq, dotProduct_neg, neg_dotProduct]
      exact and_congr_left fun _ => ⟨fun h => by simpa using sym _ h, sym x⟩
    rw [this]
    exact h.1.facet pos (p.neg' y hy)
  · rw [disjoint_left]
    rintro x ⟨_, e⟩ ⟨_, e'⟩
    rw [sub_zero] at e e'
    rw [dotProduct_neg, e] at e'
    norm_num at e'

/-- The linear forms of l. 703. -/
theorem linear_forms (h : TwoLevel Q) (pos : 1 ≤ d) (sym : ∀ x ∈ Q, -x ∈ Q) :
    ∃ L : Finset (Space d), 2*L.card = (facets Q).ncard ∧
      (∀ a ∈ L, ∀ x ∈ vertices Q, a ⬝ᵥ x = 1 ∨ a ⬝ᵥ x = -1) ∧
      Q = {x | ∀ a ∈ L, |a ⬝ᵥ x| ≤ 1} ∧
      (∀ x t, extend x t ∈ prismOver Q ↔ (∀ a ∈ L, |a ⬝ᵥ x| ≤ 1) ∧ |t| ≤ 1) ∧
      ∀ x t, extend x t ∈ bipyramidOver Q ↔ ∀ a ∈ L, |a ⬝ᵥ x| + |t| ≤ 1 := by
  obtain ⟨inner, p, hull, rep⟩ := symmetric_pairing h pos sym
  obtain ⟨L, card, sub, -, opp⟩ := half_forms p pos
  have mem : Q = {x | ∀ a ∈ L, |a ⬝ᵥ x| ≤ 1} := by
    ext x
    rw [rep]
    simp only [mem_ofPred_eq]
    constructor
    · intro hx a ha
      have h1 := hx a (sub ha)
      have h2 := hx _ (p.neg' a (sub ha))
      rw [neg_dotProduct] at h2
      exact abs_le.2 ⟨by linarith, h1⟩
    · intro hx y hy
      rcases opp y hy with ha | ha
      · exact (abs_le.1 (hx y ha)).2
      · have := (abs_le.1 (hx _ ha)).1
        rw [neg_dotProduct] at this
        linarith
  have rep' : bipyramidOver Q = {x | ∀ y ∈ twoLayers (normals Q 0), y ⬝ᵥ x ≤ 1} := by
    have q := twoLayers_pairing p.symm pos
    have := q.bipolar (by omega) (prism_rep (p.bipolar pos (hull.trans rep)))
    rwa [bipyramid_hull, hull] at this
  refine ⟨L, by rw [card, h.1.facets_card pos inner], fun a ha x hx => p.sign x hx a (sub ha),
    mem, fun x t => ?_, fun x t => ?_⟩
  · rw [mem_prism]
    exact and_congr_left fun _ => by rw [mem]; rfl
  · rw [rep']
    constructor
    · intro hx a ha
      have key : ∀ y ∈ normals Q 0, ∀ s : ℝ, s = 1 ∨ s = -1 → y ⬝ᵥ x + s*t ≤ 1 := fun y hy s hs => by
        have := hx _ ⟨y, hy, s, hs, rfl⟩
        rwa [extend_dot] at this
      have h1 := key a (sub ha) 1 (.inl rfl)
      have h2 := key a (sub ha) (-1) (.inr rfl)
      have h3 := key _ (p.neg' a (sub ha)) 1 (.inl rfl)
      have h4 := key _ (p.neg' a (sub ha)) (-1) (.inr rfl)
      rw [neg_dotProduct] at h3 h4
      rcases abs_cases (a ⬝ᵥ x) with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases t with ⟨e', _⟩ | ⟨e', _⟩ <;>
        rw [e, e'] <;> linarith
    · rintro hx _ ⟨y, hy, s, hs, rfl⟩
      rw [extend_dot]
      have st : s*t ≤ |t| := by
        rcases hs with rfl | rfl
        · rw [one_mul]; exact le_abs_self t
        · rw [neg_one_mul]; exact neg_le_abs t
      rcases opp y hy with ha | ha
      · linarith [hx y ha, le_abs_self (y ⬝ᵥ x)]
      · have := hx _ ha
        rw [neg_dotProduct, abs_neg] at this
        linarith [le_abs_self (y ⬝ᵥ x)]

/-- Both steps preserve the two-level property and the symmetry, with the numbers of l. 703. -/
theorem two_steps (h : TwoLevel Q) (pos : 1 ≤ d) (sym : ∀ x ∈ Q, -x ∈ Q) :
    (TwoLevel (prismOver Q) ∧ (∀ z ∈ prismOver Q, -z ∈ prismOver Q) ∧
      (vertices (prismOver Q)).ncard = 2*(vertices Q).ncard ∧
      (facets (prismOver Q)).ncard = (facets Q).ncard+2) ∧
    (TwoLevel (bipyramidOver Q) ∧ (∀ z ∈ bipyramidOver Q, -z ∈ bipyramidOver Q) ∧
      (vertices (bipyramidOver Q)).ncard = (vertices Q).ncard+2 ∧
      (facets (bipyramidOver Q)).ncard = 2*(facets Q).ncard) := by
  obtain ⟨inner, p, hull, rep⟩ := symmetric_pairing h pos sym
  have opposite : ∀ {e : ℕ} {S : Set (Space e)}, (∀ x ∈ S, -x ∈ S) →
      ∀ z ∈ convexHull ℝ S, -z ∈ convexHull ℝ S := by
    intro e S neg z hz
    have : -z ∈ -convexHull ℝ S := by simpa using hz
    rw [← convexHull_neg] at this
    exact convexHull_mono (fun x hx => by simpa using neg _ hx) this
  have count := h.1.facets_card pos inner
  constructor
  · have q := twoLayers_pairing p pos
    have r := q.twoLevel (by omega) (prism_rep (hull.trans rep))
    have o := opposite q.neg
    rw [prism_hull, hull] at r o
    exact ⟨r.1, o, by rw [r.2.1, twoLayers_ncard p.finite],
      by rw [r.2.2, twoPoints_ncard p.finite', count]⟩
  · have q := twoLayers_pairing p.symm pos
    have r := q.symm.twoLevel (by omega)
      (q.bipolar (by omega) (prism_rep (p.bipolar pos (hull.trans rep))))
    have o := opposite q.neg'
    rw [bipyramid_hull, hull] at r o
    exact ⟨r.1, o, by rw [r.2.1, twoPoints_ncard p.finite],
      by rw [r.2.2, twoLayers_ncard p.finite', count]⟩

/-- The segment `[-1, 1]`. -/
theorem segment_twoLevel : TwoLevel {x : Space 1 | x 0 ∈ Icc (-1 : ℝ) 1} ∧
    (∀ x ∈ {x : Space 1 | x 0 ∈ Icc (-1 : ℝ) 1}, -x ∈ {x : Space 1 | x 0 ∈ Icc (-1 : ℝ) 1}) ∧
    (vertices {x : Space 1 | x 0 ∈ Icc (-1 : ℝ) 1}).ncard = 2 ∧
    (facets {x : Space 1 | x 0 ∈ Icc (-1 : ℝ) 1}).ncard = 2 := by
  have same : prism (d := 1) 1 = {x : Space 1 | x 0 ∈ Icc (-1 : ℝ) 1} := by
    ext x; simp [prism, abs_le]
  obtain ⟨⟨a, b, c⟩, -⟩ := models (d := 1) (s := 1) le_rfl le_rfl
  rw [same] at a b c
  refine ⟨a, fun x hx => ?_, by simpa using b, by simpa using c⟩
  have hx : -1 ≤ x 0 ∧ x 0 ≤ 1 := hx
  exact ⟨by rw [Pi.neg_apply]; linarith, by rw [Pi.neg_apply]; linarith⟩

/-! ## Sequentially Hanner polytopes -/

/-- The sets that arise from the segment `[-1, 1]` by repeated steps, as in the statement
file. -/
inductive Hanner : {d : ℕ} → Set (Space d) → Prop
  | segment : Hanner (d := 1) {x | x 0 ∈ Icc (-1 : ℝ) 1}
  | prism {d : ℕ} {Q : Set (Space d)} : Hanner Q → Hanner (prismOver Q)
  | bipyramid {d : ℕ} {Q : Set (Space d)} : Hanner Q → Hanner (bipyramidOver Q)

theorem Hanner.twoLevel (h : Hanner Q) : 1 ≤ d ∧ TwoLevel Q ∧ ∀ x ∈ Q, -x ∈ Q := by
  induction h with
  | segment => exact ⟨le_rfl, segment_twoLevel.1, segment_twoLevel.2.1⟩
  | prism _ ih =>
    have := (two_steps ih.2.1 ih.1 ih.2.2).1
    exact ⟨by omega, this.1, this.2.1⟩
  | bipyramid _ ih =>
    have := (two_steps ih.2.1 ih.1 ih.2.2).2
    exact ⟨by omega, this.1, this.2.1⟩

/-- Every pair that `m` steps reach is half the pair of a sequentially Hanner polytope. -/
theorem Reach.hanner {m a b : ℕ} (h : Reach m a b) : ∃ Q : Set (Space (m+1)), Hanner Q ∧
    (vertices Q).ncard = 2*a ∧ (facets Q).ncard = 2*b := by
  induction h with
  | zero => exact ⟨_, .segment, segment_twoLevel.2.2.1, segment_twoLevel.2.2.2⟩
  | double _ ih =>
    obtain ⟨Q, hQ, hv, hf⟩ := ih
    obtain ⟨pos, two, sym⟩ := hQ.twoLevel
    obtain ⟨-, -, hv', hf'⟩ := (two_steps two pos sym).1
    exact ⟨_, hQ.prism, by omega, by omega⟩
  | succ _ ih =>
    obtain ⟨Q, hQ, hv, hf⟩ := ih
    obtain ⟨pos, two, sym⟩ := hQ.twoLevel
    obtain ⟨-, -, hv', hf'⟩ := (two_steps two pos sym).2
    exact ⟨_, hQ.bipyramid, by omega, by omega⟩

/-- Every pair `(2a, 2b)` with `(a, b)` in `F_(d-1)` occurs, l. 703. -/
theorem front_hanner (pos : 1 ≤ d) {a b : ℕ} (h : (a, b) ∈ front (d-1)) :
    ∃ Q : Set (Space d), Hanner Q ∧ TwoLevel Q ∧ (vertices Q).ncard = 2*a ∧
      (facets Q).ncard = 2*b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' pos
  obtain ⟨Q, hQ, hv, hf⟩ := (front_reach h).hanner
  exact ⟨Q, hQ, hQ.twoLevel.2.1, hv, hf⟩

end SignProjection.Front
