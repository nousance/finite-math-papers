module

public import Review.BinaryProductProof.DirectionCount

@[expose] public section

/-! # Facets read off from a list of inequalities

The hull of finitely many zero-one points is given by finitely many inequalities, each
with two levels on the points. If every inequality is determined by its tight points, the
facets are exactly the tight sets. -/

noncomputable section
namespace SignProjection.Polytope

open Set Module
open scoped Classical

variable {d : ℕ} {J : Type}

structure Frame (X : Set (Space d)) (a : J → Space d) (c : J → ℝ) : Prop where
  finite : X.Finite
  nonempty : X.Nonempty
  binary : ∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1
  hull : ∀ x, (∀ j, a j ⬝ᵥ x ≤ c j) → x ∈ convexHull ℝ X
  levels : ∀ j, ∀ x ∈ X, a j ⬝ᵥ x = c j ∨ a j ⬝ᵥ x = c j - 1
  ne : ∀ j, a j ≠ 0
  full : ∀ (z : Space d) (t : ℝ), (∀ x ∈ X, z ⬝ᵥ x = t) → z = 0
  rigid : ∀ j (z : Space d) (t : ℝ), (∀ x ∈ X, a j ⬝ᵥ x = c j → z ⬝ᵥ x = t) →
    ∃ r : ℝ, z = r • a j ∧ t = r * c j

theorem halfspace (a : Space d) (c : ℝ) : Convex ℝ {x : Space d | a ⬝ᵥ x ≤ c} :=
  convex_halfSpace_le ⟨fun x y => dotProduct_add a x y, fun r x => dotProduct_smul r a x⟩ c

/-- Zero-one points are the extreme points of their hull. -/
theorem extreme_binary {X : Set (Space d)} (bin : ∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) :
    (convexHull ℝ X).extremePoints ℝ = X := by
  have box : ∀ z ∈ convexHull ℝ X, ∀ i, 0 ≤ z i ∧ z i ≤ 1 := by
    intro z hz i
    have cv : Convex ℝ {z : Space d | 0 ≤ z i ∧ z i ≤ 1} := by
      intro a ha b hb s t sn tn st
      change 0 ≤ s * a i + t * b i ∧ s * a i + t * b i ≤ 1
      constructor
      · have := mul_nonneg sn ha.1; have := mul_nonneg tn hb.1; linarith
      · have := mul_le_mul_of_nonneg_left ha.2 sn
        have := mul_le_mul_of_nonneg_left hb.2 tn; linarith
    refine convexHull_min (fun x hx => ?_) cv hz
    change 0 ≤ x i ∧ x i ≤ 1
    rcases bin x hx i with e | e <;> rw [e] <;> norm_num
  refine extremePoints_convexHull_subset.antisymm fun x hx => ?_
  refine ⟨subset_convexHull ℝ X hx, fun a ha b hb seg => ?_⟩
  obtain ⟨s, t, sp, tp, st, e⟩ := seg
  funext i
  have v : s * a i + t * b i = x i := congrFun e i
  obtain ⟨a0, a1⟩ := box a ha i
  obtain ⟨b0, b1⟩ := box b hb i
  rcases bin x hx i with e | e <;> rw [e] at v ⊢ <;> nlinarith

theorem vectorSpan_top {X : Set (Space d)}
    (full : ∀ (z : Space d) (t : ℝ), (∀ x ∈ X, z ⬝ᵥ x = t) → z = 0) (ne : X.Nonempty) :
    vectorSpan ℝ X = ⊤ := by
  obtain ⟨x₀, h₀⟩ := ne
  rw [vectorSpan_def]
  refine span_top fun z hz => full z (z ⬝ᵥ x₀) fun x hx => ?_
  have := hz (x -ᵥ x₀) (Set.vsub_mem_vsub hx h₀)
  rw [vsub_eq_sub, sub_dotProduct, sub_eq_zero] at this
  rw [dotProduct_comm, this, dotProduct_comm]

theorem affine_top {X : Set (Space d)}
    (full : ∀ (z : Space d) (t : ℝ), (∀ x ∈ X, z ⬝ᵥ x = t) → z = 0) (ne : X.Nonempty) :
    affineSpan ℝ (convexHull ℝ X) = ⊤ := by
  rw [affineSpan_convexHull,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Space d) (Space d) ne]
  exact vectorSpan_top full ne

namespace Frame
variable {X : Set (Space d)} {a : J → Space d} {c : J → ℝ}

theorem le (F : Frame X a c) (j : J) {x : Space d} (hx : x ∈ convexHull ℝ X) : a j ⬝ᵥ x ≤ c j := by
  refine convexHull_min (fun x hx => ?_) (halfspace (a j) (c j)) hx
  change a j ⬝ᵥ x ≤ c j
  rcases F.levels j x hx with e | e <;> rw [e]; linarith

theorem mem (F : Frame X a c) {x : Space d} : x ∈ convexHull ℝ X ↔ ∀ j, a j ⬝ᵥ x ≤ c j :=
  ⟨fun h j => F.le j h, F.hull x⟩

theorem body (F : Frame X a c) : Body (convexHull ℝ X) := by
  exact ⟨⟨F.finite.toFinset, by rw [Finite.coe_toFinset]⟩, affine_top F.full F.nonempty⟩

theorem vertices_eq (F : Frame X a c) : vertices (convexHull ℝ X) = X := extreme_binary F.binary

def part (X : Set (Space d)) (a : J → Space d) (c : J → ℝ) (j : J) : Set (Space d) :=
  {x ∈ convexHull ℝ X | a j ⬝ᵥ x = c j}

theorem part_nonempty (F : Frame X a c) (j : J) : ∃ x ∈ X, a j ⬝ᵥ x = c j := by
  by_contra no
  push Not at no
  obtain ⟨r, e, e'⟩ := F.rigid j 0 1 fun x hx t => (no x hx t).elim
  rcases smul_eq_zero.1 e.symm with rfl | h
  · norm_num at e'
  · exact F.ne j h

theorem part_span (F : Frame X a c) (j : J) : vectorSpan ℝ (part X a c j) = level (a j) := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    change a j ⬝ᵥ (p - q) = 0
    rw [dotProduct_sub, hp.2, hq.2, sub_self]
  · intro w hw
    by_contra no
    obtain ⟨f, ne, le⟩ := Submodule.exists_le_ker_of_notMem no
    obtain ⟨z, eval⟩ := functional f
    obtain ⟨x₀, h₀, t₀⟩ := F.part_nonempty j
    obtain ⟨r, e, -⟩ := F.rigid j z (z ⬝ᵥ x₀) fun x hx t => by
      have : x -ᵥ x₀ ∈ vectorSpan ℝ (part X a c j) := vsub_mem_vectorSpan ℝ
        ⟨subset_convexHull ℝ X hx, t⟩ ⟨subset_convexHull ℝ X h₀, t₀⟩
      have : f (x - x₀) = 0 := le this
      rw [← eval, dotProduct_sub, sub_eq_zero] at this
      exact this
    refine ne ?_
    rw [← eval, e, smul_dotProduct, show a j ⬝ᵥ w = 0 from hw, smul_zero]

theorem facet (F : Frame X a c) (j : J) : Facet (convexHull ℝ X) (part X a c j) := by
  obtain ⟨x, hx, t⟩ := F.part_nonempty j
  refine ⟨⟨x, subset_convexHull ℝ X hx, t⟩, ⟨a j, c j, fun x hx => F.le j hx, rfl⟩, ?_⟩
  exact (congrArg (· + 1) (congrArg (fun W : Submodule ℝ (Space d) => finrank ℝ W)
    (F.part_span j))).trans (level_rank (F.ne j))

theorem exists_part [Fintype J] (F : Frame X a c) {G : Set (Space d)}
    (hG : Facet (convexHull ℝ X) G) : ∃ j, part X a c j = G := by
  have B := F.body
  obtain ⟨⟨x₀, h₀⟩, ⟨b, t, le, rfl⟩, dim⟩ := id hG
  have sub : ∃ j, ∀ x ∈ {x ∈ convexHull ℝ X | b ⬝ᵥ x = t}, a j ⬝ᵥ x = c j := by
    by_contra no
    push Not at no
    choose p hp hn using no
    let q : Option J → Space d := fun j => j.elim x₀ p
    have hq : ∀ j, q j ∈ {x ∈ convexHull ℝ X | b ⬝ᵥ x = t} := by
      rintro (_ | j)
      · exact h₀
      · exact hp j
    have cv : Convex ℝ {x ∈ convexHull ℝ X | b ⬝ᵥ x = t} :=
      (convex_convexHull ℝ X).inter
        (convex_hyperplane ⟨fun x y => dotProduct_add b x y, fun r x => dotProduct_smul r b x⟩ t)
    set n : ℝ := (Fintype.card (Option J) : ℝ) with hn'
    have np : 0 < n := by rw [hn']; exact_mod_cast Fintype.card_pos
    have mid := cv.sum_mem (t := Finset.univ) (w := fun _ : Option J => n⁻¹) (z := q)
      (fun _ _ => (inv_pos.2 np).le) (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ np.ne'])
      (fun j _ => hq j)
    set m := ∑ j, n⁻¹ • q j with hm
    have strict : ∀ j, a j ⬝ᵥ m < c j := by
      intro j
      rw [hm, dotProduct_sum]
      calc ∑ i, a j ⬝ᵥ (n⁻¹ • q i) < ∑ _i : Option J, n⁻¹ * c j := by
            refine Finset.sum_lt_sum (fun i _ => ?_) ⟨some j, Finset.mem_univ _, ?_⟩
            · rw [dotProduct_smul, smul_eq_mul]
              exact mul_le_mul_of_nonneg_left (F.le j (hq i).1) (inv_pos.2 np).le
            · rw [dotProduct_smul, smul_eq_mul]
              exact mul_lt_mul_of_pos_left (lt_of_le_of_ne (F.le j (hq _).1) (hn j)) (inv_pos.2 np)
        _ = c j := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ np.ne', one_mul]
    have inner : m ∈ interior (convexHull ℝ X) := by
      rw [mem_interior]
      refine ⟨⋂ j, {x | a j ⬝ᵥ x < c j}, fun x hx => F.hull x fun j => (mem_iInter.1 hx j).le,
        isOpen_iInter_of_finite fun j => ?_, mem_iInter.2 strict⟩
      exact isOpen_lt (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_apply i)) continuous_const
    have := (B.support inner le hG).1
    rw [mid.2, sub_self] at this
    exact lt_irrefl _ this
  obtain ⟨j, hj⟩ := sub
  have dirs : vectorSpan ℝ {x ∈ convexHull ℝ X | b ⬝ᵥ x = t} = level (a j) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← F.part_span j]
      exact vectorSpan_mono ℝ fun x hx => ⟨hx.1, hj x hx⟩
    · exact Nat.add_right_cancel (dim.trans (level_rank (F.ne j)).symm)
  refine ⟨j, Subset.antisymm (fun x hx => ⟨hx.1, ?_⟩) fun x hx => ⟨hx.1, hj x hx⟩⟩
  have mem : x - x₀ ∈ vectorSpan ℝ {x ∈ convexHull ℝ X | b ⬝ᵥ x = t} := by
    rw [dirs]
    change a j ⬝ᵥ (x - x₀) = 0
    rw [dotProduct_sub, hx.2, hj x₀ h₀, sub_self]
  have flat : vectorSpan ℝ {x ∈ convexHull ℝ X | b ⬝ᵥ x = t} ≤ level b := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    change b ⬝ᵥ (p - q) = 0
    rw [dotProduct_sub, hp.2, hq.2, sub_self]
  have := mem_level.1 (flat mem)
  rw [dotProduct_sub, h₀.2, sub_eq_zero] at this
  exact this

theorem facets_eq [Fintype J] (F : Frame X a c) :
    facets (convexHull ℝ X) = range (part X a c) := by
  ext G
  exact ⟨fun h => F.exists_part h, by rintro ⟨j, rfl⟩; exact F.facet j⟩

theorem twoLevel [Fintype J] (F : Frame X a c) : TwoLevel (convexHull ℝ X) := by
  refine ⟨F.body, fun b t le hG => ?_⟩
  obtain ⟨j, e⟩ := F.exists_part hG
  obtain ⟨r, rfl, rfl⟩ := F.rigid j b t fun x hx v => by
    have : x ∈ part X a c j := ⟨subset_convexHull ℝ X hx, v⟩
    rw [e] at this
    exact this.2
  refine ⟨r * (c j - 1), fun x hx => ?_⟩
  rw [F.vertices_eq] at hx
  rw [smul_dotProduct, smul_eq_mul]
  rcases F.levels j x hx with e | e <;> rw [e]
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem proportional (F : Frame X a c) {i j : J} (e : level (a i) = level (a j)) :
    ∃ r : ℝ, a j = r • a i := by
  obtain ⟨x₀, h₀, t₀⟩ := F.part_nonempty i
  obtain ⟨r, h, -⟩ := F.rigid i (a j) (a j ⬝ᵥ x₀) fun x hx t => by
    have : x - x₀ ∈ level (a i) := by
      change a i ⬝ᵥ (x - x₀) = 0
      rw [dotProduct_sub, t, t₀, sub_self]
    rw [e] at this
    have := mem_level.1 this
    rwa [dotProduct_sub, sub_eq_zero] at this
  exact ⟨r, h⟩

theorem facets_card [Fintype J] (F : Frame X a c)
    (apart : ∀ i j (r : ℝ), a j = r • a i → c j = r * c i → i = j) :
    (facets (convexHull ℝ X)).ncard = Fintype.card J := by
  have inj : Function.Injective (part X a c) := by
    intro i j e
    obtain ⟨r, h, h'⟩ := F.rigid i (a j) (c j) fun x hx t => by
      have : x ∈ part X a c i := ⟨subset_convexHull ℝ X hx, t⟩
      rw [e] at this
      exact this.2
    exact apart i j r h h'
  rw [F.facets_eq, ← image_univ, inj.injOn.ncard_image, ncard_univ, Nat.card_eq_fintype_card]

theorem directions_eq [Fintype J] (F : Frame X a c) :
    directions (convexHull ℝ X) = range fun j => level (a j) := by
  ext W; constructor
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨j, rfl⟩ := F.exists_part hG
    exact ⟨j, (F.part_span j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, F.facet j, F.part_span j⟩

/-- The number of directions, when `g` tells which inequalities are parallel. -/
theorem directions_card [Fintype J] {D : Type} [Fintype D] (F : Frame X a c) (g : J → D)
    (onto : Function.Surjective g) (same : ∀ i j, g i = g j → ∃ r : ℝ, r ≠ 0 ∧ a j = r • a i)
    (apart : ∀ i j (r : ℝ), a j = r • a i → g i = g j) :
    (directions (convexHull ℝ X)).ncard = Fintype.card D := by
  let s := Function.surjInv onto
  have hs : ∀ x, g (s x) = x := Function.surjInv_eq onto
  have eq : directions (convexHull ℝ X) = range fun x => level (a (s x)) := by
    rw [F.directions_eq]
    ext W; constructor
    · rintro ⟨j, rfl⟩
      refine ⟨g j, ?_⟩
      obtain ⟨r, ne, e⟩ := same (s (g j)) j (hs _)
      change level (a (s (g j))) = level (a j)
      rw [e]
      ext w
      rw [mem_level, mem_level, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right ne]
    · rintro ⟨x, rfl⟩
      exact ⟨s x, rfl⟩
  have inj : Function.Injective fun x => level (a (s x)) := by
    intro x y e
    obtain ⟨r, h⟩ := F.proportional e
    have := apart _ _ r h
    rwa [hs, hs] at this
  rw [eq, ← image_univ, inj.injOn.ncard_image, ncard_univ, Nat.card_eq_fintype_card]

end Frame

end SignProjection.Polytope
