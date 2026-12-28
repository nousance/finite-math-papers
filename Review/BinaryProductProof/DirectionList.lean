module

public import Review.BinaryProductProof.DirectionChart
public import Review.BinaryProductProof.DirectionFacets

@[expose] public section

/-! # All polytopes at equality in the bound for facet directions -/

noncomputable section
namespace SignProjection.Polytope

open Set Module
open scoped Classical
open SignProjection.Hierarchy (threshold target)

variable {d k : ℕ} {K L : Set (Space d)} {o x : Space d}

/-- At positive levels a cross-polytope times a cube, at level zero the cube. -/
def First' (d k : ℕ) (K : Set (Space d)) : Prop :=
  (k = 0 ∧ AffineEquivalent K cube) ∨ (1 ≤ k ∧ AffineEquivalent K (prism (d + 1 - k))) ∨
  (d = 4 ∧ k = 1 ∧ AffineEquivalent K (prism 3))

/-- The other polytopes at equality. -/
def Second' (d k : ℕ) (K : Set (Space d)) : Prop :=
  (k = 0 ∧ d = 2 ∧ AffineEquivalent K (wedge 2)) ∨
  (k = 1 ∧ AffineEquivalent K (pyramid (d - 1))) ∨
  (1 ≤ k ∧ d + 1 - k = 3 ∧ AffineEquivalent K (wedge 2)) ∨
  (d = 4 ∧ k = 1 ∧ AffineEquivalent K (wedge 2))

/-! ## Numbers -/

theorem Body.vertices_large (h : Body K) (two : TwoLevel K) (dp : 1 ≤ d) :
    d + 1 ≤ (vertices K).ncard ∧ d + 1 ≤ (directions K).ncard + 1 := by
  obtain ⟨o, ho⟩ := h.interior_nonempty
  let _ := h.fintype_vertex
  let _ := h.fintype_direction (o := o)
  have T := two.table dp ho
  rw [h.directions_card dp ho, vertex_card, ← Fintype.card_option, ← T.rank]
  exact ⟨Matrix.rank_le_card_height _, Matrix.rank_le_card_width _⟩

/-- Both size tests at a positive level leave no room for `s = 1` or `s = 2`. -/
theorem three_le {s v w : ℕ} (kp : 1 ≤ k) (sp : 1 ≤ s) (a : (s + 1) * 2 ^ k < 2 * v)
    (b : (s + 1) * 2 ^ k < 2 * w) (eq : v * w = s * (2 ^ (s - 1) + k) * 2 ^ k) : 3 ≤ s := by
  by_contra no
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' kp
  have grow : l + 1 ≤ 2 ^ l := Nat.lt_two_pow_self
  rw [pow_succ] at a b eq
  set A := 2 ^ l
  have hs : s = 1 ∨ s = 2 := by omega
  rcases hs with rfl | rfl
  · norm_num at a b eq; nlinarith
  · norm_num at a b eq; nlinarith

theorem pyramid_numbers {m : ℕ} (hm : 2 ≤ m) (kp : 1 ≤ k)
    (eq : (2 ^ m + k) * (2 * m + k + 1) = (m + 1) * (2 ^ m + k) * 2 ^ k) : k = 1 := by
  have pos : 0 < 2 ^ m + k := by positivity
  have e : 2 * m + k + 1 = (m + 1) * 2 ^ k :=
    Nat.eq_of_mul_eq_mul_left pos (by rw [eq]; ring)
  by_contra no
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  have grow : l + 1 ≤ 2 ^ l := Nat.lt_two_pow_self
  rw [pow_add] at e
  nlinarith

theorem wedge_numbers {m : ℕ} (hm : 2 ≤ m)
    (eq : (m + 1) * 2 ^ k * (m + 1 + k + 1) = (m + 1) * (2 ^ m + k) * 2 ^ k) : m = 2 := by
  have pos : 0 < (m + 1) * 2 ^ k := by positivity
  have e : m + 1 + k + 1 = 2 ^ m + k := Nat.eq_of_mul_eq_mul_left pos (by rw [eq]; ring)
  by_contra no
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 3 := ⟨m - 3, by omega⟩
  have grow : l + 1 ≤ 2 ^ l := Nat.lt_two_pow_self
  rw [pow_add] at e
  omega

/-! ## The listed polytopes attain the bound -/

theorem first_counts (dp : 1 ≤ d) (le : k ≤ d) (h : First' d k K) :
    (vertices K).ncard * ((directions K).ncard + 1) = size d k ∧
    (facets K).ncard = 2 * (directions K).ncard := by
  have main : ∀ s, 1 ≤ s → s ≤ d → AffineEquivalent K (prism s) →
      (vertices K).ncard = 2 * (s * 2 ^ (d - s)) ∧
      (directions K).ncard = 2 ^ (s - 1) + (d - s) ∧
      (facets K).ncard = 2 * (directions K).ncard := by
    intro s hs ls e
    obtain ⟨⟨-, v, f⟩, -⟩ := models hs ls
    have u := prism_directions hs ls
    have : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
    refine ⟨by rw [← e.counts.1, v], by rw [← e.directions_card, u], ?_⟩
    rw [← e.counts.2, ← e.directions_card, f, u]; omega
  rcases h with ⟨rfl, e⟩ | ⟨kp, e⟩ | ⟨rfl, rfl, e⟩
  · rw [cube_eq dp] at e
    obtain ⟨v, u, f⟩ := main 1 le_rfl dp e
    refine ⟨?_, f⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' dp
    rw [v, u, size]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.sub_zero, pow_zero, pow_succ]; ring
  · obtain ⟨v, u, f⟩ := main _ (by omega) (by omega) e
    refine ⟨?_, f⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' kp
    rw [v, u, size, show d - (d + 1 - (l + 1)) = l by omega,
      show d + 1 - (l + 1) - 1 = d - (l + 1) by omega,
      show d + 1 - (l + 1) = d - (l + 1) + 1 by omega, pow_succ]
    ring
  · obtain ⟨v, u, f⟩ := main 3 (by norm_num) (by norm_num) e
    exact ⟨by rw [v, u]; norm_num [size], f⟩

theorem second_counts (two : TwoLevel K) (dp : 1 ≤ d)
    (test : Large d k (vertices K).ncard ((directions K).ncard + 1)) (h : Second' d k K) :
    (vertices K).ncard * ((directions K).ncard + 1) = size d k ∧ Missing K := by
  rcases h with ⟨rfl, rfl, e⟩ | ⟨rfl, e⟩ | ⟨kp, dim, e⟩ | ⟨rfl, rfl, e⟩
  · obtain ⟨-, v, u, -⟩ := Wedge.counts (m := 2) (k := 0) le_rfl
    have v : (vertices (wedge (d := 2) 2)).ncard = _ := v
    have u : (directions (wedge (d := 2) 2)).ncard = _ := u
    refine ⟨?_, e.missing (Wedge.missing (m := 2) (k := 0) le_rfl)⟩
    rw [← e.counts.1, ← e.directions_card, v, u]; norm_num [size]
  · rcases dp.eq_or_lt with rfl | lt
    · have b := two.directions_le dp test
      obtain ⟨-, h | ⟨a, c⟩⟩ := test
      · norm_num at h
      · norm_num [size] at a c b; nlinarith
    · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      rw [Nat.add_sub_cancel] at e
      obtain ⟨-, v, u, -⟩ := Pyramid.counts (m := m) (k := 1) (by omega) le_rfl
      refine ⟨?_, e.missing (Pyramid.missing (by omega) le_rfl)⟩
      rw [← e.counts.1, ← e.directions_card, v, u, size, Nat.add_sub_cancel]; ring
  · obtain rfl : d = 2 + k := by omega
    obtain ⟨-, v, u, -⟩ := Wedge.counts (m := 2) (k := k) le_rfl
    refine ⟨?_, e.missing (Wedge.missing le_rfl)⟩
    rw [← e.counts.1, ← e.directions_card, v, u, size, Nat.add_sub_cancel]; ring
  · obtain ⟨-, v, u, -⟩ := Wedge.counts (m := 2) (k := 2) le_rfl
    have v : (vertices (wedge (d := 4) 2)).ncard = _ := v
    have u : (directions (wedge (d := 4) 2)).ncard = _ := u
    refine ⟨?_, e.missing (Wedge.missing (m := 2) (k := 2) le_rfl)⟩
    rw [← e.counts.1, ← e.directions_card, v, u]; norm_num [size]

/-- The numbers in the table, in the parameters of the paper. -/
theorem direction_models {s : ℕ} (dim : d + 1 = s + k) :
    (1 ≤ s → 1 ≤ k → TwoLevel (prism (d := d) s) ∧
      (vertices (prism (d := d) s)).ncard = s * 2 ^ k ∧
      (directions (prism (d := d) s)).ncard = 2 ^ (s - 1) + k - 1 ∧
      (facets (prism (d := d) s)).ncard = 2 * (2 ^ (s - 1) + k - 1)) ∧
    (2 ≤ s → 1 ≤ k → TwoLevel (pyramid (d := d) (s - 1)) ∧
      (vertices (pyramid (d := d) (s - 1))).ncard = 2 ^ (s - 1) + k ∧
      (directions (pyramid (d := d) (s - 1))).ncard = 2 * s - 2 + k ∧
      (facets (pyramid (d := d) (s - 1))).ncard = 2 * s - 2 + k) ∧
    (3 ≤ s → TwoLevel (wedge (d := d) (s - 1)) ∧
      (vertices (wedge (d := d) (s - 1))).ncard = s * 2 ^ k ∧
      (directions (wedge (d := d) (s - 1))).ncard = s + k ∧
      (facets (wedge (d := d) (s - 1))).ncard = s + 2 * k) ∧
    (1 ≤ d → TwoLevel (cube (d := d)) ∧ (vertices (cube (d := d))).ncard = 2 ^ d ∧
      (directions (cube (d := d))).ncard = d ∧ (facets (cube (d := d))).ncard = 2 * d) := by
  refine ⟨fun hs hk => ?_, fun hs hk => ?_, fun hs => ?_, fun dp => ?_⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨⟨a, v, f⟩, -⟩ := models (d := d) hs (by omega)
    have u := prism_directions (d := d) hs (by omega)
    have two : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
    rw [show d - s = l by omega] at v u f
    refine ⟨a, by rw [v, pow_succ]; ring, by rw [u]; omega, by rw [f]; omega⟩
  · obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    obtain rfl : d = m + k := by omega
    obtain ⟨a, v, u, f⟩ := Pyramid.counts (m := m) (k := k) (by omega) hk
    rw [Nat.add_sub_cancel]
    exact ⟨a, v, by rw [u]; omega, by rw [f]; omega⟩
  · obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    obtain rfl : d = m + k := by omega
    rw [Nat.add_sub_cancel]
    exact Wedge.counts (by omega)
  · rw [cube_eq dp]
    obtain ⟨⟨a, v, f⟩, -⟩ := models (d := d) (s := 1) le_rfl dp
    have u := prism_directions (d := d) (s := 1) le_rfl dp
    refine ⟨a, ?_, by rw [u]; simp; omega, by rw [f]; omega⟩
    rw [v, one_mul, ← pow_succ']; congr 1; omega

/-! ## Nothing else attains it -/

theorem TwoLevel.directions_classify (h : TwoLevel K) (dp : 1 ≤ d)
    (test : Large d k (vertices K).ncard ((directions K).ncard + 1))
    (eq : (vertices K).ncard * ((directions K).ncard + 1) = size d k) :
    First' d k K ∨ Second' d k K := by
  have le := test.1
  have big := h.1.vertices_large h dp
  have eq' : (vertices K).ncard * ((directions K).ncard + 1) =
      (d + 1 - k) * (2 ^ (d + 1 - k - 1) + k) * 2 ^ k := by
    rw [eq, ← size_eq le]; rfl
  have sizes : (d + 1 - k + 1) * 2 ^ k < 2 * (vertices K).ncard ∧
      (d + 1 - k + 1) * 2 ^ k < 2 * ((directions K).ncard + 1) := by
    rcases test.eligible.2 with rfl | t
    · constructor <;> · rw [pow_zero]; omega
    · exact t
  obtain ⟨o, ho⟩ := h.1.interior_nonempty
  let _ := h.1.fintype_vertex
  let _ := h.1.fintype_direction (o := o)
  have T := h.table dp ho
  have cu := h.1.directions_card dp ho
  have cv : (vertices K).ncard = Fintype.card (Vertex K) := vertex_card
  have sg : ∀ i j, IsSign (Slab.augment (Polytope.table K o) i j) := by
    rintro i (_ | j)
    · exact Or.inl rfl
    · exact T.signs i j
  have m := Model.equality_sign (s := d + 1 - k) (k := k) (Slab.augment (Polytope.table K o)) sg
    T.reduced.1 T.reduced.2 (by omega) (T.rank.le.trans (by omega))
    (by rw [← cv]; exact sizes.1) (by rw [Fintype.card_option, ← cu]; exact sizes.2)
    (by rw [Fintype.card_option, ← cu, ← cv]; exact eq')
  have vals : ∀ {L : Set (Space d)} {v u : ℕ}, AffineEquivalent K L → (vertices L).ncard = v →
      (directions L).ncard = u → v * (u + 1) =
        (d + 1 - k) * (2 ^ (d + 1 - k - 1) + k) * 2 ^ k := by
    intro L v u e hv hu
    rw [← eq', ← e.counts.1, ← e.directions_card, hv, hu]
  rcases m with m | ⟨hs, rfl, m⟩
  · rcases k.eq_zero_or_pos with rfl | kp
    · rcases h.place dp ho (by omega) (by omega) m with e | e | ⟨no, -⟩
      · refine Or.inl (Or.inl ⟨rfl, e.trans ?_⟩)
        have : pyramid (d := d) d = box d := pyramid_box
        rw [show d + 1 - 0 - 1 = d by omega, this]
        exact box_cube
      · rw [show d + 1 - 0 - 1 = d by omega] at e
        rcases dp.eq_or_lt with rfl | lt
        · rw [wedge_box] at e
          exact Or.inl (Or.inl ⟨rfl, e.trans box_cube⟩)
        · obtain ⟨-, v, u, -⟩ := Wedge.counts (m := d) (k := 0) lt
          have two := wedge_numbers (k := 0) lt (vals e v u)
          subst two
          exact Or.inr (Or.inl ⟨rfl, rfl, e⟩)
      · omega
    · have hs := three_le kp (by omega) sizes.1 sizes.2 eq'
      obtain ⟨m', rfl⟩ : ∃ m', d = m' + k := ⟨d - k, by omega⟩
      have e1 : m' + k + 1 - k = m' + 1 := by omega
      rw [e1] at hs
      rcases h.place dp ho (by omega) (by omega) m with e | e | ⟨-, e⟩
      · rw [e1, Nat.add_sub_cancel] at e
        obtain ⟨-, v, u, -⟩ := Pyramid.counts (m := m') (k := k) (by omega) kp
        have := vals e v u
        rw [e1, Nat.add_sub_cancel] at this
        obtain rfl := pyramid_numbers (by omega) kp this
        exact Or.inr (Or.inr (Or.inl ⟨rfl, by rwa [Nat.add_sub_cancel]⟩))
      · rw [e1, Nat.add_sub_cancel] at e
        obtain ⟨-, v, u, -⟩ := Wedge.counts (m := m') (k := k) (by omega)
        have := vals e v u
        rw [e1, Nat.add_sub_cancel] at this
        obtain rfl := wedge_numbers (by omega) this
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨kp, by omega, e⟩)))
      · exact Or.inl (Or.inr (Or.inl ⟨kp, e⟩))
  · obtain rfl : d = 4 := by omega
    rcases h.place dp ho (s := 3) (k := 2) (by norm_num) (by norm_num) m with e | e | ⟨-, e⟩
    · obtain ⟨-, v, u, -⟩ := Pyramid.counts (m := 2) (k := 2) (by norm_num) (by norm_num)
      have := vals (L := pyramid 2) e v u
      norm_num at this
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, e⟩)))
    · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl, e⟩))

theorem TwoLevel.directions_iff (h : TwoLevel K) (dp : 1 ≤ d)
    (test : Large d k (vertices K).ncard ((directions K).ncard + 1)) :
    (vertices K).ncard * ((directions K).ncard + 1) = size d k ↔ First' d k K ∨ Second' d k K := by
  refine ⟨h.directions_classify dp test, ?_⟩
  rintro (e | e)
  · exact (first_counts dp test.1 e).1
  · exact (second_counts h dp test e).1

/-! ## Facets through a vertex -/

theorem TwoLevel.through_bound (h : TwoLevel K) (dp : 1 ≤ d) (hx : x ∈ vertices K) :
    (through K x).ncard ≤ (directions K).ncard ∧
    (facets K).ncard ≤ 2 * (directions K).ncard ∧
    (Large d k (vertices K).ncard ((directions K).ncard + 1) →
      (vertices K).ncard * ((through K x).ncard + 1) ≤ size d k ∧
      ((vertices K).ncard * ((through K x).ncard + 1) = size d k ↔ First' d k K) ∧
      (vertices K).ncard * ((facets K).ncard + 2) ≤ 2 * size d k ∧
      ((vertices K).ncard * ((facets K).ncard + 2) = 2 * size d k ↔ First' d k K)) := by
  have g := h.through_le dp hx
  have f := h.1.facets_le dp
  refine ⟨g, f, fun test => ?_⟩
  have b := h.directions_le dp test
  have vp : 0 < (vertices K).ncard := (ncard_pos h.1.finite).2 ⟨x, hx⟩
  set v := (vertices K).ncard
  set u := (directions K).ncard
  have le1 : v * ((through K x).ncard + 1) ≤ v * (u + 1) := Nat.mul_le_mul_left _ (by omega)
  have le2 : v * ((facets K).ncard + 2) ≤ 2 * (v * (u + 1)) := by
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨le1.trans b, ⟨fun e => ?_, fun e => ?_⟩, le2.trans (Nat.mul_le_mul_left 2 b),
    ⟨fun e => ?_, fun e => ?_⟩⟩
  · have tot : v * (u + 1) = size d k := by omega
    have same : (through K x).ncard + 1 = u + 1 :=
      Nat.eq_of_mul_eq_mul_left vp (by omega)
    rcases h.directions_classify dp test tot with l | l
    · exact l
    · have := h.through_lt dp hx (second_counts h dp test l).2
      omega
  · obtain ⟨c, all⟩ := first_counts dp test.1 e
    rw [h.through_eq dp hx all]; exact c
  · have tot : v * (u + 1) = size d k := by omega
    have same : (facets K).ncard + 2 = 2 * (u + 1) :=
      Nat.eq_of_mul_eq_mul_left vp (by rw [Nat.mul_left_comm]; omega)
    rcases h.directions_classify dp test tot with l | l
    · exact l
    · have := h.missing_lt dp (second_counts h dp test l).2
      omega
  · obtain ⟨c, all⟩ := first_counts dp test.1 e
    rw [all, ← c]; ring

/-! ## The tests are strict -/

theorem directions_strict (pos : 1 ≤ k) (le : k ≤ d)
    (test : (d - k + 2) * 2 ^ k ≤ 2 ^ (d + 1 - k)) :
    ∃ K : Set (Space d), TwoLevel K ∧
      2 ^ k * (d - k + 2) ≤ 2 * (vertices K).ncard ∧
      2 ^ k * (d - k + 2) ≤ 2 * ((directions K).ncard + 1) ∧
      (2 ^ k * (d - k + 2) = 2 * (vertices K).ncard ∨
        2 ^ k * (d - k + 2) = 2 * ((directions K).ncard + 1)) ∧
      size d k < (vertices K).ncard * ((directions K).ncard + 1) := by
  rcases pos.eq_or_lt with rfl | two
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' le
    obtain ⟨⟨a, v, -⟩, -⟩ := models (d := n + 1) (s := 1) le_rfl (by omega)
    have u := prism_directions (d := n + 1) (s := 1) le_rfl (by omega)
    refine ⟨_, a, ?_, ?_, Or.inr ?_, ?_⟩ <;> (try rw [v]) <;> try rw [u]
    all_goals
      simp only [size, Nat.add_sub_cancel, show n + 1 + 1 - 1 = n + 1 by omega, pow_succ, pow_zero,
        Nat.sub_self] at test ⊢
    · omega
    · omega
    · omega
    · nlinarith
  · obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, d = s + (l + 2) := ⟨d - (l + 2), by omega⟩
    obtain ⟨⟨a, v, -⟩, -⟩ := models (d := s + (l + 2)) (s := s + 2) (by omega) (by omega)
    have u := prism_directions (d := s + (l + 2)) (s := s + 2) (by omega) (by omega)
    rw [show s + (l + 2) - (s + 2) = l by omega] at v u
    rw [show s + 2 - 1 = s + 1 by omega] at u
    rw [show s + (l + 2) - (l + 2) = s by omega, show s + (l + 2) + 1 - (l + 2) = s + 1 by omega]
      at test
    have grow : l + 1 ≤ 2 ^ l := Nat.lt_two_pow_self
    refine ⟨_, a, ?_, ?_, Or.inl ?_, ?_⟩
    · rw [v, show s + (l + 2) - (l + 2) = s by omega, pow_add]; apply le_of_eq; ring
    · rw [u, show s + (l + 2) - (l + 2) = s by omega, mul_comm]
      refine test.trans ?_; omega
    · rw [v, show s + (l + 2) - (l + 2) = s by omega, pow_add]; ring
    · rw [v, u, size, show s + (l + 2) - (l + 2) = s by omega]
      rw [pow_add 2 l 2, pow_succ 2 s] at *
      set A := 2 ^ s
      set B := 2 ^ l
      have key : (A + (l + 2)) * 4 * (s + 1) < 2 * (s + 2) * (A * 2 + l + 1) := by nlinarith
      nlinarith

end SignProjection.Polytope
