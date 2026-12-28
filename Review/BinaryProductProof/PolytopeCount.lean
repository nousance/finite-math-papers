module

public import Review.BinaryProductProof.PolytopeTable
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Counting facets by directions, and the loss estimate -/

noncomputable section
namespace SignProjection.Polytope

open Set Module
open scoped Classical

variable {d l : ℕ} {K F G : Set (Space d)} {o y z : Space d}

/-- The facets with no parallel facet. -/
def single (K : Set (Space d)) : Set (Set (Space d)) :=
  {F ∈ facets K | ∀ G ∈ facets K, ¬ Parallel F G}

theorem Body.facets_card (h : Body K) (dp : 1 ≤ d) (ho : o ∈ interior K) :
    (facets K).ncard = (normals K o).ncard := by
  rw [← (h.bij dp ho).image_eq, h.face_injective.ncard_image]

theorem Body.single_card (h : Body K) (dp : 1 ≤ d) (ho : o ∈ interior K) :
    (single K).ncard = {y ∈ normals K o | ¬ Paired K o y}.ncard := by
  have : single K = Polytope.face K o '' {y ∈ normals K o | ¬ Paired K o y} := by
    ext F; constructor
    · rintro ⟨hF, no⟩
      obtain ⟨y, hy, rfl⟩ := h.exists_normal ho hF
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      rintro ⟨z, hz, m⟩
      exact no _ (h.facet dp hz) ((h.parallel_iff dp hy hz).2 m)
    · rintro ⟨y, ⟨hy, no⟩, rfl⟩
      refine ⟨h.facet dp hy, fun G hG p => ?_⟩
      obtain ⟨z, hz, rfl⟩ := h.exists_normal ho hG
      exact no ⟨z, hz, (h.parallel_iff dp hy hz).1 p⟩
  rw [this, (h.face_injective.mono (sep_subset _ _)).ncard_image]

section Count
variable [Fintype (Vertex K)] [Fintype (Direction K o)]

abbrev pairs (K : Set (Space d)) (o : Space d) [Fintype (Direction K o)] :
    Finset (Direction K o) := Finset.univ.filter fun y => Paired K o y.val

omit [Fintype (Vertex K)] in
theorem Body.count (h : Body K) (dp : 1 ≤ d) (ho : o ∈ interior K) :
    (facets K).ncard = Fintype.card (Direction K o) + (pairs K o).card ∧
    (single K).ncard + (pairs K o).card = Fintype.card (Direction K o) := by
  rw [h.facets_card dp ho, h.single_card dp ho]
  set N := (h.normals_finite (o := o)).toFinset with hN
  have mN : ∀ {y}, y ∈ N ↔ y ∈ normals K o := fun {y} => Set.Finite.mem_toFinset _
  have c1 : (normals K o).ncard = N.card := ncard_eq_toFinset_card _ _
  have c2 : {y ∈ normals K o | ¬ Paired K o y}.ncard = (N.filter fun y => ¬ Paired K o y).card := by
    rw [← ncard_coe_finset]; congr 1; ext y; simp [mN]
  have fN : ∀ {y}, First K o y → y ∈ N := fun f => mN.2 f.1
  have c3 : Fintype.card (Direction K o) = (N.filter fun y => First K o y).card :=
    Fintype.card_of_subtype _ fun y => by
      rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun f => ⟨fN f, f⟩⟩
  have c4 : (pairs K o).card = ((N.filter fun y => First K o y).filter fun y => Paired K o y).card := by
    refine Finset.card_bij (fun y _ => y.val) (fun y hy => ?_) (fun y _ z _ e => Subtype.ext e) ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨fN y.property, y.property⟩,
        (Finset.mem_filter.1 hy).2⟩
    · intro y hy
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hy
      exact ⟨⟨y, (Finset.mem_filter.1 a).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b⟩, rfl⟩
  have lone : ∀ {y}, y ∈ N → ¬ Paired K o y → First K o y := fun hy no =>
    ⟨mN.1 hy, fun z hz m => (no ⟨z, hz, m⟩).elim⟩
  have c5 : (N.filter fun y => ¬ Paired K o y).card =
      ((N.filter fun y => First K o y).filter fun y => ¬ Paired K o y).card := by
    congr 1; ext y; simp only [Finset.mem_filter]
    exact ⟨fun ⟨a, b⟩ => ⟨⟨a, lone a b⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
  let other : Space d → Space d := fun y =>
    if h : ∃ z ∈ normals K o, Mate y z then h.choose else y
  have oth : ∀ {y z}, z ∈ normals K o → y ∈ normals K o → Mate y z → other y = z := by
    intro y z hz hy m
    have ex : ∃ z ∈ normals K o, Mate y z := ⟨z, hz, m⟩
    simp only [other, dite_eq_left ex]
    exact h.mate_unique dp ex.choose_spec.1 hz ex.choose_spec.2 m
  have c6 : (N.filter fun y => ¬ First K o y).card =
      ((N.filter fun y => First K o y).filter fun y => Paired K o y).card := by
    have mate : ∀ y ∈ N, ¬ First K o y → ∃ z ∈ normals K o, Mate y z ∧ First K o z := by
      intro y hy no
      have : Paired K o y := by_contra fun np => no (lone hy np)
      obtain ⟨z, hz, m⟩ := this
      exact ⟨z, hz, m, (first_or (mN.1 hy) hz m h dp).resolve_left no⟩
    refine Finset.card_nbij' other other ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨a, b⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
      obtain ⟨z, hz, m, f⟩ := mate y a b
      rw [oth hz (mN.1 a) m]
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mN.2 hz, f⟩,
        y, mN.1 a, m.symm⟩)
    · intro y hy
      obtain ⟨a, z, hz, m⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
      obtain ⟨a, f⟩ := Finset.mem_filter.1 a
      rw [oth hz (mN.1 a) m]
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mN.2 hz, fun g => not_both h dp f g m⟩)
    · intro y hy
      obtain ⟨a, b⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
      obtain ⟨z, hz, m, f⟩ := mate y a b
      rw [oth hz (mN.1 a) m, oth (mN.1 a) hz m.symm]
    · intro y hy
      obtain ⟨a, z, hz, m⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
      obtain ⟨a, f⟩ := Finset.mem_filter.1 a
      rw [oth hz (mN.1 a) m, oth (mN.1 a) hz m.symm]
  have t1 := Finset.card_filter_add_card_filter_not (s := N) (fun y => First K o y)
  have t2 := Finset.card_filter_add_card_filter_not
    (s := N.filter fun y => First K o y) (fun y => Paired K o y)
  omega

omit [Fintype (Direction K o)] in
theorem vertex_card : (vertices K).ncard = Fintype.card (Vertex K) := by
  rw [← Nat.card_eq_fintype_card]; rfl

omit [Fintype (Direction K o)] in
theorem side_card (y : Direction K o) :
    (vertices K ∩ Polytope.face K o y.val).ncard =
      Fintype.card (Slab.Side (Polytope.table K o) y false) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ⟨fun x => ⟨⟨x.val, x.property.1⟩, ?_⟩, fun s =>
    ⟨s.val.val, s.val.property, extremePoints_subset s.val.property, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · simpa [turn] using table_one.2 x.property.2.2
  · exact table_one.1 (by simpa [turn] using s.property)

omit [Fintype (Direction K o)] in
theorem TwoLevel.mate_card (h : TwoLevel K) (dp : 1 ≤ d) (ho : o ∈ interior K)
    (y : Direction K o) (hz : z ∈ normals K o) (m : Mate y.val z) :
    (vertices K ∩ Polytope.face K o z).ncard =
      Fintype.card (Slab.Side (Polytope.table K o) y true) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  have key : ∀ x : Vertex K, z ⬝ᵥ (x.val - o) = 1 ↔ Polytope.table K o x y = turn true 1 := by
    intro x
    rw [h.mate_value dp ho y.property.1 hz m x.property]
    simpa [turn] using table_neg.symm
  exact Nat.card_congr ⟨fun x => ⟨⟨x.val, x.property.1⟩, (key _).1 x.property.2.2⟩, fun s =>
    ⟨s.val.val, s.val.property, extremePoints_subset s.val.property, (key _).2 s.property⟩,
    fun _ => rfl, fun _ => rfl⟩

end Count

open Slab in
/-- The loss estimate for a pair of parallel facets. The subtraction is truncated, and
exchanging `F` and `G` gives the absolute difference. -/
theorem TwoLevel.loss (h : TwoLevel K)
    (test : Eligible d l (vertices K).ncard (facets K).ncard)
    (hF : F ∈ facets K) (hG : G ∈ facets K) (p : Parallel F G) :
    ((vertices K).ncard + ((vertices K ∩ F).ncard - (vertices K ∩ G).ncard)) *
      ((facets K).ncard + (single K).ncard) ≤ 4 * value d l := by
  have dp : 1 ≤ d := by have := test.1; omega
  obtain ⟨o, ho⟩ := h.1.interior_nonempty
  let _ := h.1.fintype_vertex
  let _ := h.1.fintype_direction (o := o)
  have T := h.table dp ho
  obtain ⟨c1, c2⟩ := h.1.count dp ho
  rw [c1, vertex_card] at test
  have main : ∀ (y : Direction K o) (z : Space d), z ∈ normals K o → Mate y.val z → ∀ a b,
      a = Fintype.card (Side (Polytope.table K o) y false) →
      b = Fintype.card (Side (Polytope.table K o) y true) →
      (Fintype.card (Vertex K) + (a - b)) * (2 * Fintype.card (Direction K o)) ≤ 4 * value d l ∧
      (Fintype.card (Vertex K) + (b - a)) * (2 * Fintype.card (Direction K o)) ≤ 4 * value d l := by
    rintro y z hz m a b rfl rfl
    have hy : y ∈ pairs K o := Finset.mem_filter.2 ⟨Finset.mem_univ _, z, hz, m⟩
    have tot := side_total (Polytope.table K o) T.signs y
    have t0 := T.side test hy false
    have t1 := T.side test hy true
    set A := Fintype.card (Side (Polytope.table K o) y false)
    set B := Fintype.card (Side (Polytope.table K o) y true)
    set u := Fintype.card (Direction K o)
    rcases le_total A B with le | le
    · have := t1 (by omega)
      constructor
      · rw [Nat.sub_eq_zero_of_le le, ← tot]; nlinarith
      · rw [← tot, show A + B + (B - A) = 2 * B by omega]; nlinarith
    · have := t0 (by omega)
      constructor
      · rw [← tot, show A + B + (A - B) = 2 * A by omega]; nlinarith
      · rw [Nat.sub_eq_zero_of_le le, ← tot]; nlinarith
  obtain ⟨y, hy, rfl⟩ := h.1.exists_normal ho hF
  obtain ⟨z, hz, rfl⟩ := h.1.exists_normal ho hG
  have m := (h.1.parallel_iff dp hy hz).1 p
  rw [vertex_card, c1, show ∀ a b c : ℕ, a + b + c = a + (c + b) by intros; omega, c2, ← two_mul]
  rcases first_or hy hz m h.1 dp with f | f
  · exact (main ⟨y, f⟩ z hz m _ _ (side_card ⟨y, f⟩) (h.mate_card dp ho ⟨y, f⟩ hz m)).1
  · exact (main ⟨z, f⟩ y hy m.symm _ _ (side_card ⟨z, f⟩) (h.mate_card dp ho ⟨z, f⟩ hy m.symm)).2

open Slab in
theorem TwoLevel.alone (h : TwoLevel K)
    (test : Eligible d l (vertices K).ncard (facets K).ncard)
    (no : ∀ F ∈ facets K, ∀ G ∈ facets K, ¬ Parallel F G) :
    (vertices K).ncard * ((facets K).ncard + 1) ≤ 4 * value d l := by
  have dp : 1 ≤ d := by have := test.1; omega
  obtain ⟨o, ho⟩ := h.1.interior_nonempty
  let _ := h.1.fintype_vertex
  let _ := h.1.fintype_direction (o := o)
  have T := h.table dp ho
  obtain ⟨c1, -⟩ := h.1.count dp ho
  have none : pairs K o = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun y _ => ?_
    rintro ⟨z, hz, m⟩
    exact no _ (h.1.facet dp y.property.1) _ (h.1.facet dp hz)
      ((h.1.parallel_iff dp y.property.1 hz).2 m)
  rw [none, Finset.card_empty, Nat.add_zero] at c1
  rw [c1, vertex_card] at test ⊢
  change Slab.Table _ (pairs K o) d at T
  rw [none] at T
  exact (T.alone test).1.trans (T.alone test).2

open Slab in
theorem TwoLevel.sharp (h : TwoLevel K)
    (test : Eligible d l (vertices K).ncard (facets K).ncard) :
    (vertices K).ncard * (facets K).ncard ≤ 4 * value d l := by
  have dp : 1 ≤ d := by have := test.1; omega
  obtain ⟨o, ho⟩ := h.1.interior_nonempty
  let _ := h.1.fintype_vertex
  let _ := h.1.fintype_direction (o := o)
  have T := h.table dp ho
  rw [(h.1.count dp ho).1, vertex_card] at test ⊢
  exact (T.sharp test).1

open Slab in
/-- At equality the polytope has a centre of symmetry. -/
theorem TwoLevel.centre (h : TwoLevel K)
    (test : Eligible d l (vertices K).ncard (facets K).ncard)
    (eq : (vertices K).ncard * (facets K).ncard = 4 * value d l) :
    (∀ F ∈ facets K, ∃ G ∈ facets K, Parallel F G) ∧
    (∀ F ∈ facets K, 2 * (vertices K ∩ F).ncard = (vertices K).ncard) ∧
    ∃ c ∈ interior K, (∀ x ∈ vertices K, (2 : ℝ) • c - x ∈ vertices K) ∧
      ∀ x ∈ K, (2 : ℝ) • c - x ∈ K := by
  have dp : 1 ≤ d := by have := test.1; omega
  obtain ⟨o, ho⟩ := h.1.interior_nonempty
  let _ := h.1.fintype_vertex
  let _ := h.1.fintype_direction (o := o)
  have T := h.table dp ho
  rw [(h.1.count dp ho).1, vertex_card] at test eq
  obtain ⟨all, bal, anti⟩ := T.equality test eq
  have paired : ∀ y, First K o y → Paired K o y := fun y f => by
    have : (⟨y, f⟩ : Direction K o) ∈ pairs K o := by
      change _ ∈ Finset.univ.filter _; rw [all]; exact Finset.mem_univ _
    exact (Finset.mem_filter.1 this).2
  have every : ∀ y ∈ normals K o, Paired K o y := fun y hy => by
    by_contra no
    exact no (paired y ⟨hy, fun z hz m => (no ⟨z, hz, m⟩).elim⟩)
  refine ⟨fun F hF => ?_, fun F hF => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := h.1.exists_normal ho hF
    obtain ⟨z, hz, m⟩ := every y hy
    exact ⟨_, h.1.facet dp hz, (h.1.parallel_iff dp hy hz).2 m⟩
  · obtain ⟨y, hy, rfl⟩ := h.1.exists_normal ho hF
    obtain ⟨z, hz, m⟩ := every y hy
    rw [vertex_card]
    rcases first_or hy hz m h.1 dp with f | f
    · rw [side_card ⟨y, f⟩]; exact bal _
    · rw [h.mate_card dp ho ⟨z, f⟩ hy m.symm]
      have := side_total (Polytope.table K o) T.signs ⟨z, f⟩
      have := bal ⟨z, f⟩
      omega
  · have sum : ∀ x x' : Vertex K, (∀ y, Polytope.table K o x' y = -Polytope.table K o x y) →
        ∀ w w' : Vertex K, (∀ y, Polytope.table K o w' y = -Polytope.table K o w y) →
        x.val + x'.val = w.val + w'.val := by
      intro x x' e w w' e'
      refine sub_eq_zero.1 (zero_of_span (h.1.first_span dp ho) fun y f => ?_)
      obtain ⟨c, lt, two, -⟩ := h.level dp ho f.1
      have key : ∀ x x' : Vertex K, (∀ y, Polytope.table K o x' y = -Polytope.table K o x y) →
          y ⬝ᵥ (x.val - o) + y ⬝ᵥ (x'.val - o) = 1 + c := by
        intro x x' e
        have e := e ⟨y, f⟩
        rcases two x.val x.property with a | a
        · have t : Polytope.table K o x ⟨y, f⟩ = 1 := table_one.2 a
          rw [t] at e
          rw [a, (two x'.val x'.property).resolve_left (table_neg.1 e)]
        · have t : Polytope.table K o x ⟨y, f⟩ = -1 := table_neg.2 (by
            change y ⬝ᵥ (x.val - o) ≠ 1
            rw [a]; exact lt.ne)
          rw [t, neg_neg] at e
          have one : y ⬝ᵥ (x'.val - o) = 1 := table_one.1 e
          rw [a, one, add_comm]
      have a := key x x' e
      have b := key w w' e'
      rw [show x.val + x'.val - (w.val + w'.val) =
        ((x.val - o) + (x'.val - o)) - ((w.val - o) + (w'.val - o)) by abel,
        dotProduct_sub, dotProduct_add, dotProduct_add, a, b, sub_self]
    have nev : Nonempty (Vertex K) := by
      obtain ⟨y, hy⟩ : (normals K o).Nonempty := by
        by_contra no
        have := h.1.normals_span ho
        rw [not_nonempty_iff_eq_empty.1 no, Submodule.span_empty] at this
        have := congrArg (fun U : Submodule ℝ (Space d) => finrank ℝ U) this
        simp only [finrank_bot, finrank_top, finrank_fin_fun] at this
        omega
      obtain ⟨x, hx, -⟩ := tight_nonempty dp (h.1.tight_span hy)
      exact ⟨⟨x, hx⟩⟩
    obtain ⟨x₀⟩ := nev
    obtain ⟨x₁, e₁⟩ := anti x₀
    set c : Space d := (1 / 2 : ℝ) • (x₀.val + x₁.val) with hc
    have two : (2 : ℝ) • c = x₀.val + x₁.val := by rw [hc, smul_smul]; norm_num
    have refl : ∀ x ∈ vertices K, (2 : ℝ) • c - x ∈ vertices K := by
      intro x hx
      obtain ⟨x', e⟩ := anti ⟨x, hx⟩
      have := sum ⟨x, hx⟩ x' e x₀ x₁ e₁
      rw [two, ← this, add_sub_cancel_left]
      exact x'.property
    have reflK : ∀ x ∈ K, (2 : ℝ) • c - x ∈ K := by
      intro x hx
      rw [← h.1.hull] at hx
      have cv : Convex ℝ {x | (2 : ℝ) • c - x ∈ K} := by
        intro a ha b hb s t sn tn st
        have := h.1.convex ha hb sn tn st
        change (2 : ℝ) • c - (s • a + t • b) ∈ K
        have e : (2 : ℝ) • c = (s + t) • (2 : ℝ) • c := by rw [st, one_smul]
        convert this using 1
        rw [smul_sub, smul_sub]
        nth_rewrite 1 [e]
        rw [add_smul]; abel
      exact convexHull_min (fun x hx => (refl x hx).1) cv hx
    refine ⟨c, ?_, refl, reflK⟩
    have := h.1.convex.combo_interior_self_mem_interior ho (reflK o (interior_subset ho))
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    convert this using 1
    rw [smul_sub, smul_smul]; norm_num

end SignProjection.Polytope
