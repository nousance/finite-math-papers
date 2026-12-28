module

public import Review.BinaryProductProof.FrontPolytope
public import Review.BinaryProductProof.PolytopeClass

@[expose] public section

/-! # Two-level polytopes whose numbers are a maximal pair

If half the numbers of vertices and facets are a pair in `F_(d-1)`, then every facet has a
parallel one, every facet has half of the vertices, and the polytope has a centre. -/

noncomputable section
namespace SignProjection.Front

open Set Module SignProjection.Polytope
open scoped Classical

variable {d : ℕ} {K : Set (Space d)} {s : facets K → vertices K → ℝ} {a b : ℕ}

/-- On a facet with at least half of the vertices there is equality everywhere, and the facets
give all functions of the configuration. -/
theorem Slack.full_side [Fintype (vertices K)] (h : Slack K s) (pos : 1 ≤ d)
    (hab : (a, b) ∈ front (d-1)) (hf : (facets K).ncard = 2*b) (F : facets K)
    (many : a ≤ Fintype.card {x | s F x = 0}) :
    Fintype.card {x | s F x = 0} = a ∧ (close (trace (range s) {x | s F x = 0})).ncard = 2*b ∧
      ∀ g ∈ close (trace (range s) {x | s F x = 0}), ∃ H, (fun x => s H x.val) = g := by
  obtain ⟨c, φ, f⟩ := h.side pos F
  obtain ⟨b', hb', below⟩ := c.below f
  let R : facets K → {x | s F x = 0} → ℝ := fun G x => s G x.val
  have sub : range R ⊆ close (trace (range s) {x | s F x = 0}) := by
    rintro _ ⟨G, rfl⟩
    exact subset_close _ ⟨s G, ⟨G, rfl⟩, rfl⟩
  have card : (range R).ncard = 2*b := by
    rw [← image_univ, ncard_image_of_injective _ (h.side_injective F), ncard_univ,
      Nat.card_coe_set_eq, hf]
  have le := ncard_le_ncard sub c.finite
  have eq := antichain hab (q := (Fintype.card {x | s F x = 0}, b'))
    ⟨many, by change b ≤ b'; omega⟩ below
  obtain ⟨e1, e2⟩ := Prod.mk.inj eq
  subst e2
  refine ⟨e1, hb', fun g hg => ?_⟩
  rw [← eq_of_subset_of_ncard_le sub (by rw [card, hb']) c.finite] at hg
  exact hg

/-- There are parallel facets. -/
theorem Slack.some_parallel [Fintype (vertices K)] (h : Slack K s) (pos : 1 ≤ d)
    (hab : (a, b) ∈ front (d-1)) (hv : Fintype.card (vertices K) = 2*a)
    (hf : (facets K).ncard = 2*b) : ∃ F G : facets K, Parallel F.val G.val := by
  by_contra none
  push Not at none
  have below := h.whole_below none
  obtain ⟨d, rfl⟩ : ∃ e, d = e+1 := ⟨d-1, by omega⟩
  obtain ⟨a', b', mem, le⟩ := below.cases
  have a1 := (front_reach mem).swap.lower
  have b1 := (front_reach mem).lower
  have eq := antichain hab (q := (a', b')) ⟨by change a ≤ a'; omega, by change b ≤ b'; omega⟩
    ⟨_, mem, le_rfl⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj eq
  omega

/-- Every facet has a parallel one, and half of the vertices. -/
theorem Slack.all_parallel [Fintype (vertices K)] (h : Slack K s) (pos : 1 ≤ d)
    (hab : (a, b) ∈ front (d-1)) (hv : Fintype.card (vertices K) = 2*a)
    (hf : (facets K).ncard = 2*b) :
    (∀ H, ∃ H', s H + s H' = 1) ∧ ∀ H, Fintype.card {x | s H x = 0} = a := by
  have half : ∀ {F G : facets K}, Parallel F.val G.val →
      Fintype.card {x | s F x = 0} = a := by
    intro F G p
    have sum := h.parallel_card p
    rcases le_total a (Fintype.card {x | s F x = 0}) with le | le
    · exact (h.full_side pos hab hf F le).1
    · have := (h.full_side pos hab hf G (by omega)).1
      omega
  obtain ⟨F, G, p⟩ := h.some_parallel pos hab hv hf
  have FG := (h.parallel F G).1 p
  have value : ∀ x, s F x + s G x = 1 := fun x => congrFun FG x
  obtain ⟨c, -⟩ := h.side pos F
  have onto := (h.full_side pos hab hf F (half p).ge).2.2
  have mates : ∀ H, ∃ H', s H + s H' = 1 := by
    intro H
    by_cases hF : H = F
    · exact ⟨G, by rw [hF, FG]⟩
    by_cases hG : H = G
    · exact ⟨F, by rw [hG, add_comm, FG]⟩
    obtain ⟨H', e⟩ := onto _ (c.compl _ (subset_close _ ⟨s H, ⟨H, rfl⟩, rfl⟩))
    have e : ∀ x, s F x = 0 → s H x + s H' x - 1 = 0 := fun x hx => by
      have := congrFun e ⟨x, hx⟩
      simp only [Pi.sub_apply, Pi.one_apply] at this
      linarith
    have mem : ∀ H, s H ∈ Submodule.span ℝ (range s) := fun H =>
      Submodule.subset_span (mem_range_self H)
    obtain ⟨t, ht⟩ := h.only F (s H + s H' - 1)
      (Submodule.sub_mem _ (add_mem (mem H) (mem H')) h.one) e
    have ht : ∀ x, s H x + s H' x - 1 = t * s F x := fun x => congrFun ht x
    refine ⟨H', ?_⟩
    -- the number `t` is zero, or `H` is one of the two facets
    obtain ⟨y, hy⟩ := h.high F
    have hy' := ht y
    rw [hy, mul_one] at hy'
    have off : ∀ x, s G x = 0 → s F x = 1 := fun x hx => by have := value x; linarith
    have cases : t = 0 ∨ t = 1 ∨ t = -1 := by
      rcases h.bin H y with a | a <;> rcases h.bin H' y with b | b <;> rw [a, b] at hy'
      · right; right; linarith
      · left; linarith
      · left; linarith
      · right; left; linarith
    rcases cases with rfl | rfl | rfl
    · funext x
      have := ht x
      simp only [Pi.add_apply, Pi.one_apply]; linarith
    · -- `s H` is one on `G`
      refine absurd (h.inj ?_) hF
      obtain ⟨r, hr⟩ := h.only G (1 - s H) (Submodule.sub_mem _ h.one (mem H)) fun x hx => by
        have := ht x
        rw [off x hx] at this
        simp only [Pi.sub_apply, Pi.one_apply]
        rcases h.bin H x with a | a <;> rcases h.bin H' x with b | b <;> rw [a, b] at this <;>
          rw [a] <;> linarith
      have hr : ∀ x, 1 - s H x = r * s G x := fun x => congrFun hr x
      obtain ⟨z, hz⟩ := h.low H
      have hz' := hr z
      have r1 : r = 1 := by
        rw [hz] at hz'
        rcases h.bin G z with a | a <;> rw [a] at hz' <;> linarith
      funext x
      have := hr x
      have := value x
      rw [r1] at *
      linarith
    · -- `s H` is zero on `G`
      refine absurd (h.inj ?_) hG
      obtain ⟨r, hr⟩ := h.only G (s H) (mem H) fun x hx => by
        have := ht x
        rw [off x hx] at this
        rcases h.bin H x with a | a <;> rcases h.bin H' x with b | b <;> rw [a, b] at this <;>
          rw [a] <;> linarith
      have hr : ∀ x, s H x = r * s G x := fun x => congrFun hr x
      obtain ⟨z, hz⟩ := h.high H
      have hz' := hr z
      have r1 : r = 1 := by
        rw [hz] at hz'
        rcases h.bin G z with a | a <;> rw [a] at hz' <;> linarith
      funext x
      rw [hr x, r1, one_mul]
  refine ⟨mates, fun H => ?_⟩
  obtain ⟨H', e⟩ := mates H
  exact half ((h.parallel H H').2 e)

/-- A normal is the difference of one and a multiple of the function of its facet. -/
theorem normal_slack (h : TwoLevel K) (pos : 1 ≤ d) {o : Space d} (ho : o ∈ interior K)
    {y : Space d} (hy : y ∈ normals K o) :
    ∃ F : facets K, F.val = Polytope.face K o y ∧ ∃ t : ℝ, 0 < t ∧
      ∀ x : vertices K, y ⬝ᵥ (x.val - o) = 1 - t * slackOf K F x := by
  obtain ⟨c, lt, two, -⟩ := h.level pos ho hy
  refine ⟨⟨_, h.1.facet pos hy⟩, rfl, 1 - c, sub_pos.2 lt, fun x => ?_⟩
  unfold slackOf
  split_ifs with hx
  · rw [mul_zero, sub_zero]; exact hx.2
  · rw [(two x x.property).resolve_left fun e => hx ⟨extremePoints_subset x.property, e⟩]; ring

/-- If the function of every facet has the mean value one half, then the centroid of the
vertices is a centre. -/
theorem centre (h : TwoLevel K) (pos : 1 ≤ d) [Fintype (vertices K)]
    (hv : Fintype.card (vertices K) = 2*a)
    (half : ∀ F, Fintype.card {x | slackOf K F x = 0} = a) :
    ∃ o ∈ interior K, ∀ x ∈ vertices K, (2 : ℝ) • o - x ∈ vertices K := by
  obtain ⟨o', ho'⟩ := h.1.interior_nonempty
  have ne : (vertices K).Nonempty := by
    rw [← convexHull_nonempty_iff (𝕜 := ℝ), h.1.hull]
    exact ⟨o', interior_subset ho'⟩
  have apos : 0 < a := by
    have : 0 < Fintype.card (vertices K) := Fintype.card_pos_iff.2 ne.to_subtype
    omega
  have a0 : (a : ℝ) ≠ 0 := by exact_mod_cast apos.ne'
  let o : Space d := (2 * (a : ℝ))⁻¹ • ∑ x : vertices K, x.val
  have sum : ∀ F, ∑ x, slackOf K F x = a := by
    intro F
    have bin : ∀ x, slackOf K F x = 1 - if slackOf K F x = 0 then 1 else 0 := fun x => by
      rcases (slack_all h pos).bin F x with e | e <;> simp [e]
    have card : (Finset.univ.filter fun x => slackOf K F x = 0).card = a := by
      rw [← half F]
      exact (Fintype.card_subtype _).symm
    rw [Finset.sum_congr rfl fun x _ => bin x, Finset.sum_sub_distrib, Finset.sum_boole, card,
      Finset.sum_const, Finset.card_univ, hv]
    simp; ring
  have mean : ∀ y : Space d, 2 * (a : ℝ) * (y ⬝ᵥ (o - o')) = ∑ x : vertices K, y ⬝ᵥ (x.val - o') := by
    intro y
    have : ∑ x : vertices K, y ⬝ᵥ (x.val - o') = y ⬝ᵥ ∑ x : vertices K, x.val - 2 * a * (y ⬝ᵥ o') := by
      simp only [dotProduct_sub, Finset.sum_sub_distrib, dotProduct_sum, Finset.sum_const,
        Finset.card_univ, hv, nsmul_eq_mul]
      push_cast; ring
    rw [this, dotProduct_sub, mul_sub, dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀]
    exact mul_ne_zero two_ne_zero a0
  -- the reflection takes vertices into the polytope
  have into : ∀ x ∈ vertices K, (2 : ℝ) • o - x ∈ K := by
    intro x hx
    refine (h.1.mem_iff ho').2 fun y hy => ?_
    obtain ⟨F, -, t, tp, value⟩ := normal_slack h pos ho' hy
    have m := mean y
    rw [Finset.sum_congr rfl fun x _ => value x, Finset.sum_sub_distrib, ← Finset.mul_sum, sum,
      Finset.sum_const, Finset.card_univ, hv, nsmul_eq_mul, mul_one] at m
    push_cast at m
    have m : 2 * (y ⬝ᵥ (o - o')) = 2 - t := by
      refine mul_left_cancel₀ a0 ?_
      linarith
    have e : (2 : ℝ) • o - x - o' = (2 : ℝ) • (o - o') - (x - o') := by
      simp only [two_smul]; abel
    rw [e, dotProduct_sub, dotProduct_smul, smul_eq_mul, m, value ⟨x, hx⟩]
    rcases (slack_all h pos).bin F ⟨x, hx⟩ with e | e <;> rw [e] <;> linarith
  have reflect : ∀ x ∈ K, (2 : ℝ) • o - x ∈ K := by
    have cv : Convex ℝ {x : Space d | (2 : ℝ) • o - x ∈ K} := by
      intro x hx y hy u v hu hv uv
      have := h.1.convex hx hy hu hv uv
      have e : (2 : ℝ) • o - (u • x + v • y) = u • ((2 : ℝ) • o - x) + v • ((2 : ℝ) • o - y) := by
        have : u • ((2 : ℝ) • o) + v • ((2 : ℝ) • o) = (2 : ℝ) • o := by
          rw [← add_smul, uv, one_smul]
        rw [smul_sub, smul_sub, sub_add_sub_comm, this]
      change (2 : ℝ) • o - (u • x + v • y) ∈ K
      rw [e]; exact this
    intro x hx
    rw [← h.1.hull] at hx
    exact convexHull_min (fun x hx => into x hx) cv hx
  have twice : ∀ x : Space d, (2 : ℝ) • o - ((2 : ℝ) • o - x) = x := fun x => sub_sub_cancel _ _
  refine ⟨o, ?_, fun x hx => ?_⟩
  · have := h.1.convex.combo_interior_self_mem_interior ho' (reflect o' (interior_subset ho'))
      (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    have e : (1/2 : ℝ) • o' + (1/2 : ℝ) • ((2 : ℝ) • o - o') = o := by
      rw [smul_sub, smul_smul]; norm_num
    rwa [e] at this
  · refine mem_extremePoints.2 ⟨into x hx, fun y hy z hz mem => ?_⟩
    have mem' : x ∈ openSegment ℝ ((2 : ℝ) • o - y) ((2 : ℝ) • o - z) := by
      obtain ⟨u, v, hu, hv, uv, e⟩ := mem
      refine ⟨u, v, hu, hv, uv, ?_⟩
      have : u • ((2 : ℝ) • o - y) + v • ((2 : ℝ) • o - z) =
          (u + v) • ((2 : ℝ) • o) - (u • y + v • z) := by
        rw [smul_sub, smul_sub, add_smul]; abel
      rw [this, e, uv, one_smul, twice]
    obtain ⟨e1, e2⟩ := (mem_extremePoints.1 hx).2 _ (reflect y hy) _ (reflect z hz) mem'
    exact ⟨by rw [← e1, twice], by rw [← e2, twice]⟩

/-- At a maximal pair every facet has a parallel one, all are balanced, and there is a centre. -/
theorem balanced (h : TwoLevel K) (pos : 1 ≤ d) (hab : (a, b) ∈ front (d-1))
    (hv : (vertices K).ncard = 2*a) (hf : (facets K).ncard = 2*b) :
    (∀ F ∈ facets K, ∃ G ∈ facets K, Parallel F G) ∧
    (∀ F ∈ facets K, (vertices K ∩ F).ncard = a) ∧
    ∃ o ∈ interior K, ∀ x ∈ vertices K, (2 : ℝ) • o - x ∈ vertices K := by
  let _ : Fintype (vertices K) := h.1.finite.fintype
  have s := slack_all h pos
  have hv' : Fintype.card (vertices K) = 2*a := by
    rw [← hv, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  obtain ⟨mates, half⟩ := s.all_parallel pos hab hv' hf
  refine ⟨fun F hF => ?_, fun F hF => ?_, centre h pos hv' half⟩
  · obtain ⟨G, e⟩ := mates ⟨F, hF⟩
    exact ⟨G.val, G.property, (s.parallel ⟨F, hF⟩ G).2 e⟩
  · rw [← half ⟨F, hF⟩, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ← ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    constructor
    · rintro ⟨hx, hF'⟩
      exact ⟨⟨x, hx⟩, (s.zero ⟨F, hF⟩ ⟨x, hx⟩).2 hF', rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, (s.zero ⟨F, hF⟩ x).1 hx⟩

end SignProjection.Front
