module

public import Review.BinaryProductProof.LevelOneSimplex

@[expose] public section

/-! # Every two-level polytope except the cube and the cross-polytope

A pair of parallel facets exists by the bound for directions. If its larger facet has more
than `d` vertices, the sign bound at level one applies. Otherwise both facets are simplices. -/

noncomputable section
namespace SignProjection.Polytope

open Set Module
open scoped Classical
open Slab (Side side_total)

variable {d : ℕ} {K L : Set (Space d)}

theorem stability_value (dim : 2 ≤ d) : 4 * Slab.value d 1 = (d - 1) * (2 ^ (d + 1) + 8) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' dim
  rw [Slab.value, show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel, show n + 2 + 1 = n + 3 by omega,
    pow_add 2 n 3]
  ring

private lemma too_large {v u : ℕ} (dim : 4 ≤ d) (large : (d - 1) * (2 ^ (d + 1) + 8) ≤ v * u)
    (dir : v * (u + 1) ≤ 2 ^ d * (d + 1)) : False := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' dim
  have p : 0 < 2 ^ (n + 4) := by positivity
  rw [show n + 4 - 1 = n + 3 by omega, pow_succ] at large
  generalize 2 ^ (n + 4) = q at large dir p
  nlinarith

private lemma dense_words {u : ℕ} (dim : 4 ≤ d)
    (large : (d - 1) * (2 ^ (d + 1) + 8) ≤ (2 * d) * (2 * u)) : 7 * 2 ^ (d - 1) < 8 * u := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' dim
  have p1 : 2 ^ (n + 4 + 1) = 32 * 2 ^ n := by rw [pow_add, pow_add]; ring
  rw [show n + 4 - 1 = n + 3 by omega, p1] at large
  rw [show n + 4 - 1 = n + 3 by omega, pow_add]
  by_contra no
  have le : u ≤ 7 * 2 ^ n := by omega
  have up : (2 * (n + 4)) * (2 * u) ≤ (2 * (n + 4)) * (2 * (7 * 2 ^ n)) :=
    Nat.mul_le_mul_left _ (by omega)
  have all := large.trans up
  match n, all with
  | 0, all => norm_num at all
  | 1, all => norm_num at all
  | 2, all => norm_num at all
  | 3, all => norm_num at all
  | n + 4, all =>
    generalize 2 ^ (n + 4) = q at all
    nlinarith

/-- A large product forces both counts above the threshold at level one. -/
theorem TwoLevel.level_one (h : TwoLevel K) (dim : 4 ≤ d) (no : ¬ AffineEquivalent K cube)
    (no' : ¬ AffineEquivalent K cross)
    (large : (d - 1) * (2 ^ (d + 1) + 8) ≤ (vertices K).ncard * (facets K).ncard) :
    (vertices K).ncard * (facets K).ncard = (d - 1) * (2 ^ (d + 1) + 8) ∧
      2 * d < (vertices K).ncard ∧ 2 * d < (facets K).ncard := by
  have dp : 1 ≤ d := by omega
  have many : d < (directions K).ncard := by
    by_contra few
    exact no (h.cube_of_few dp (not_lt.1 few))
  have dir := h.directions_le (k := 0) dp ⟨Nat.zero_le _, Or.inl rfl⟩
  obtain ⟨o, ho⟩ := h.1.interior_nonempty
  let _ := h.1.fintype_vertex
  let _ := h.1.fintype_direction (o := o)
  have T := h.table dp ho
  have cu := h.1.directions_card dp ho
  obtain ⟨cf, -⟩ := h.1.count dp ho
  have cp := Finset.card_le_univ (pairs K o)
  rw [cu] at many dir
  rw [cf, vertex_card] at large ⊢
  rw [vertex_card] at dir
  obtain ⟨y, hy⟩ : (pairs K o).Nonempty := by
    by_contra none
    rw [Finset.not_nonempty_iff_eq_empty.1 none, Finset.card_empty, Nat.add_zero] at large
    refine too_large dim large (dir.trans_eq ?_)
    rw [size]; simp
  have tot := side_total (Polytope.table K o) T.signs y
  have low : ∀ b, d ≤ Fintype.card (Side (Polytope.table K o) y b) := fun b => by
    have := (Slab.face (Polytope.table K o) y b).rank_le_card_height
    rwa [T.faces y hy b] at this
  have cap : ∀ b, d < Fintype.card (Side (Polytope.table K o) y b) →
      4 * (Fintype.card (Side (Polytope.table K o) y b) * Fintype.card (Direction K o)) ≤
        (d - 1) * (2 ^ (d + 1) + 8) := by
    intro b lt
    rw [← stability_value (by omega)]
    refine Nat.mul_le_mul_left 4 ?_
    refine Slab.bound (M := Slab.face (Polytope.table K o) y b) (fun x k => T.signs x.val k) ?_
      (T.projected hy b) (T.faces y hy b).le ⟨by omega, Or.inr ?_⟩
    · constructor
      · intro x x' e
        exact Subtype.ext (T.rows (funext e))
      · intro x x' neg
        have e : Polytope.table K o x.val y = -Polytope.table K o x'.val y := neg y
        rw [x'.property.trans x.property.symm] at e
        exact (T.signs _ _).ne_neg e
    · rw [show d - 1 + 1 = d by omega]; omega
  set A := Fintype.card (Side (Polytope.table K o) y false) with hA
  set B := Fintype.card (Side (Polytope.table K o) y true) with hB
  set u := Fintype.card (Direction K o) with hu
  set q := (pairs K o).card
  set t := (d - 1) * (2 ^ (d + 1) + 8) with ht
  have a0 := low false
  have b0 := low true
  rw [← hA] at a0
  rw [← hB] at b0
  rw [← tot] at large ⊢
  have key : ∀ m, d < m → A + B ≤ 2 * m → 4 * (m * u) ≤ t →
      (A + B) * (u + q) = t ∧ 2 * d < A + B ∧ 2 * d < u + q := by
    intro m lt le c
    have upper : (A + B) * (u + q) ≤ (2 * m) * (2 * u) := Nat.mul_le_mul le (by omega)
    have e : (2 * m) * (2 * u) = 4 * (m * u) := by ring
    have eq : (A + B) * (u + q) = t := by omega
    have full : (A + B) * (u + q) = (2 * m) * (2 * u) := by omega
    have x1 : A + B = 2 * m := by
      refine le.antisymm (Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < 2 * u))
      rw [← full]; exact Nat.mul_le_mul_left _ (by omega)
    have x2 : u + q = 2 * u := by
      refine le_antisymm (by omega) (Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 2 * m))
      rw [← full]; exact Nat.mul_le_mul_right _ le
    exact ⟨eq, by omega, by omega⟩
  rcases le_total B A with le | le
  · rcases a0.eq_or_lt with ad | lt
    · exfalso
      refine no' (h.cross_of_simplices dim ho y hy (by rw [← hA, ← ad]) (by rw [← hB]; omega) ?_)
      have : (A + B) * (u + q) ≤ (2 * d) * (2 * u) := Nat.mul_le_mul (by omega) (by omega)
      exact dense_words dim (large.trans this)
    · exact key A lt (by omega) (cap false lt)
  · rcases b0.eq_or_lt with bd | lt
    · exfalso
      refine no' (h.cross_of_simplices dim ho y hy (by rw [← hA]; omega) (by rw [← hB, ← bd]) ?_)
      have : (A + B) * (u + q) ≤ (2 * d) * (2 * u) := Nat.mul_le_mul (by omega) (by omega)
      exact dense_words dim (large.trans this)
    · exact key B lt (by omega) (cap true lt)

/-- The bound of Kupavskii and Tsarev. -/
theorem TwoLevel.stability (h : TwoLevel K) (dim : 2 ≤ d) (no : ¬ AffineEquivalent K cube)
    (no' : ¬ AffineEquivalent K cross) :
    (vertices K).ncard * (facets K).ncard ≤ (d - 1) * (2 ^ (d + 1) + 8) := by
  by_cases big : 4 ≤ d
  · by_contra lt
    exact lt (h.level_one big no no' (not_le.1 lt).le).1.le
  · have b := h.sharp (l := 0) ⟨by omega, Or.inl rfl⟩
    refine b.trans ?_
    have : d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl <;> norm_num [Slab.value]

theorem polar_cross (dp : 1 ≤ d) : polar (prism (d := d) d) = cube := by
  have q := model_pairing (s := d) (k := 0) dp
  ext z
  rw [show polar (prism (d := d) d) = _ from (polar_hull (s := d) (k := 0) dp).symm,
    show convexHull ℝ (range (point : Model.Point d 0 → _)) = _ from point_hull dp]
  change (∀ y ∈ range (test : Model.Test d 0 → Space (d + 0)), y ⬝ᵥ z ≤ 1) ↔ _
  rw [forall_mem_range, test_dot]
  simp [cube]

theorem TwoLevel.stability_small (h : TwoLevel K) (dim : d = 2 ∨ d = 3) :
    (vertices K).ncard * (facets K).ncard = (d - 1) * (2 ^ (d + 1) + 8) ↔
    AffineEquivalent K cube ∨ AffineEquivalent K cross := by
  have e := h.equality_iff (l := 0) ⟨by omega, Or.inl rfl⟩
  have v : 4 * Slab.value d 0 = (d - 1) * (2 ^ (d + 1) + 8) := by
    rcases dim with rfl | rfl <;> norm_num [Slab.value]
  rw [v, Nat.sub_zero, polar_cross (by omega), ← cross_eq] at e
  rw [e]
  constructor
  · rintro (a | a | ⟨-, a, -⟩)
    · exact Or.inr a
    · exact Or.inl a
    · omega
  · rintro (a | a)
    · exact Or.inr (Or.inl a)
    · exact Or.inl a

theorem TwoLevel.stability_equality (h : TwoLevel K) (dim : 4 ≤ d)
    (no : ¬ AffineEquivalent K cube) (no' : ¬ AffineEquivalent K cross) :
    (vertices K).ncard * (facets K).ncard = (d - 1) * (2 ^ (d + 1) + 8) ↔
    AffineEquivalent K (prism (d - 1)) ∨ AffineEquivalent K (polar (prism (d - 1))) ∨
    (d = 5 ∧ (AffineEquivalent K (prism 3) ∨ AffineEquivalent K (polar (prism 3)))) := by
  constructor
  · intro eq
    obtain ⟨-, a, b⟩ := h.level_one dim no no' eq.ge
    have test : Slab.Eligible d 1 (vertices K).ncard (facets K).ncard :=
      ⟨by omega, Or.inr (by rw [show d - 1 + 1 = d by omega]; omega)⟩
    rcases (h.equality_iff test).1 (by rw [eq, stability_value (by omega)]) with e | e | ⟨a, -, e⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨a, e⟩)
  · have pow : 2 ^ (d + 1) = 4 * 2 ^ (d - 1) := by
      rw [show d + 1 = (d - 1) + 2 by omega, pow_add]; ring
    obtain ⟨⟨-, a, b⟩, -, a', b'⟩ := models (d := d) (s := d - 1) (by omega) (by omega)
    rw [show d - (d - 1) = 1 by omega] at a b a' b'
    rw [pow_one] at a b'
    rintro (e | e | ⟨rfl, e | e⟩)
    · rw [← e.counts.1, ← e.counts.2, a, b, pow]; ring
    · rw [← e.counts.1, ← e.counts.2, a', b', pow]; ring
    · obtain ⟨⟨-, a, b⟩, -⟩ := models (d := 5) (s := 3) (by norm_num) (by norm_num)
      rw [← e.counts.1, ← e.counts.2, a, b]; norm_num
    · obtain ⟨-, -, a, b⟩ := models (d := 5) (s := 3) (by norm_num) (by norm_num)
      rw [← e.counts.1, ← e.counts.2, a, b]; norm_num

/-! ## The listed polytopes are different from the excluded pair -/

theorem pair_counts (dp : 1 ≤ d) (h : AffineEquivalent K cube ∨ AffineEquivalent K cross) :
    ((vertices K).ncard = 2 ^ d ∧ (facets K).ncard = 2 * d) ∨
    ((vertices K).ncard = 2 * d ∧ (facets K).ncard = 2 ^ d) := by
  obtain ⟨⟨-, a, b⟩, -, a', b'⟩ := models (d := d) (s := d) dp le_rfl
  rw [polar_cross dp] at a' b'
  rw [← cross_eq] at a b
  rw [Nat.sub_self, pow_zero, mul_one] at a b'
  rw [Nat.sub_self, mul_zero, add_zero] at a' b
  rcases h with e | e
  · exact Or.inl ⟨by rw [← e.counts.1, a'], by rw [← e.counts.2, b']⟩
  · exact Or.inr ⟨by rw [← e.counts.1, a], by rw [← e.counts.2, b]⟩

theorem prism_different (dim : 4 ≤ d) {s : ℕ} (hs : s + 1 = d ∨ (d = 5 ∧ s = 3))
    (e : K = prism s ∨ K = polar (prism s)) :
    TwoLevel K ∧ ¬ AffineEquivalent K cube ∧ ¬ AffineEquivalent K cross := by
  obtain ⟨⟨t, a, b⟩, t', a', b'⟩ := models (d := d) (s := s) (by omega) (by omega)
  have none : ¬ (AffineEquivalent K cube ∨ AffineEquivalent K cross) := by
    intro h
    have c := pair_counts (by omega) h
    rcases hs with rfl | ⟨rfl, rfl⟩
    · rw [show s + 1 - s = 1 by omega] at a b a' b'
      rw [pow_one] at a b'
      obtain ⟨n, rfl⟩ : ∃ n, s = n + 3 := ⟨s - 3, by omega⟩
      have grow : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      have p4 : 2 ^ (n + 3 + 1) = 16 * 2 ^ n := by rw [pow_add, pow_add]; ring
      rw [p4] at c
      rw [pow_add 2 n 3] at a' b
      rcases e with rfl | rfl
      · rw [a, b] at c; omega
      · rw [a', b'] at c; omega
    · rcases e with rfl | rfl
      · rw [a, b] at c; norm_num at c
      · rw [a', b'] at c; norm_num at c
  refine ⟨?_, fun h => none (Or.inl h), fun h => none (Or.inr h)⟩
  rcases e with rfl | rfl
  · exact t
  · exact t'

end SignProjection.Polytope
