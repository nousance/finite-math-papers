module

public import Review.BallsGumbelProof.Isolate

@[expose] public section

/-! # Factorial moments of the isolated high indices -/

noncomputable section
namespace BallsGumbel
open Finset Filter Topology MeasureTheory
open scoped Classical Nat

variable {sides : Finset Bool} {h k : ℕ} {f : ℕ → ℝ} {η : ℝ}

lemma prb_zero {Ω : Type} {S : Finset Ω} {P : Ω → Prop} (h : ∀ ω ∈ S, ¬ P ω) : prb S P = 0 := by
  unfold prb; rw [filter_false_of_mem h, card_empty, Nat.cast_zero, zero_div]

/-- The rescaled score Z. -/
def value (sides : Finset Bool) (h : ℕ) (f : ℕ → ℝ) (a : ℕ × ℕ) (I : Idx sides h a.1) (X : BallsStrip.Table a.1) : ℝ :=
  scale (number sides h a.1) * (root h f a X I.1 - scale (number sides h a.1))

/-- The high indices without a high neighbor. -/
def lone (sides : Finset Bool) (h : ℕ) (f : ℕ → ℝ) (t : ℝ) (a : ℕ × ℕ) (X : BallsStrip.Table a.1) : Finset (Idx sides h a.1) :=
  univ.filter fun I => t < value sides h f a I X ∧ ∀ J, J ≠ I → shared J.1 I.1 ≠ 0 → ¬ t < value sides h f a J X

lemma value_iff {a : ℕ × ℕ} (hb : 0 < scale (number sides h a.1)) (x : ℝ) (I : Idx sides h a.1) (X : BallsStrip.Table a.1) :
    x < value sides h f a I X ↔ level sides h x a.1 < root h f a X I.1 := by
  unfold value level
  rw [← div_lt_iff₀' hb]
  constructor <;> intro <;> linarith

/-- An apart tuple of high indices consists of isolated ones, or has a high neighbor. -/
lemma lone_or {t : ℝ} {a : ℕ × ℕ} {X : BallsStrip.Table a.1} {L : Fin k → Idx sides h a.1} (hL : L ∈ apart sides h a.1 k)
    (hX : ∀ i, t < value sides h f a (L i) X) :
    (∀ i, L i ∈ lone sides h f t a X) ∨ ∃ J : Idx sides h a.1, J.1 ∈ near sides h L ∧ t < value sides h f a J X := by
  by_cases q : ∀ i, L i ∈ lone sides h f t a X
  · exact Or.inl q
  · right
    push Not at q
    obtain ⟨i, hi⟩ := q
    simp only [lone, mem_filter, mem_univ, true_and, not_and] at hi
    have hi := hi (hX i)
    push Not at hi
    obtain ⟨J, j1, j2, j3⟩ := hi
    refine ⟨J, mem_filter.2 ⟨J.2, ?_, fun m e => ?_⟩, j3⟩
    · intro z; exact j2 (sum_eq_zero_iff.1 z i (mem_univ _))
    · have e : J = L m := Subtype.ext e
      subst e
      exact j2 ((mem_filter.1 hL).2 m i fun r => j1 (by rw [r]))

lemma near_sum {a : ℕ × ℕ} {L : Fin k → Idx sides h a.1} {P : BallsStrip.Table a.1 → Prop} {R : Idx sides h a.1 → BallsStrip.Table a.1 → Prop}
    {R' : Index a.1 → BallsStrip.Table a.1 → Prop} (e : ∀ J X, R J X ↔ R' J.1 X)
    (H : ∀ X, P X → ∃ J : Idx sides h a.1, J.1 ∈ near sides h L ∧ R J X) :
    prb (tab a) P ≤ ∑ J ∈ near sides h L, prb (tab a) (R' J) :=
  prb_le_sum _ fun X _ hX => by
    obtain ⟨J, j1, j2⟩ := H X hX
    exact ⟨J.1, j1, (e J X).1 j2⟩

theorem lone_moments (h0 : 0 < h) (hs : sides.Nonempty) (hη : 0 < η) (hf : BallsNormal.Nonaffine h f) {t : ℝ} (x : Fin k → ℝ) (hx : ∀ i, t ≤ x i) :
    Tendsto (fun a : ℕ × ℕ => avg (tab a) fun X => (tuples (value sides h f a) (lone sides h f t a) x X : ℝ)) (reg η) (𝓝 (Real.exp (-∑ i, x i))) := by
  refine tendsto_of_tendsto_of_dist (tuple_sum h0 hs hη hf x) (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (crowd_small h0 hs hη hf t k))
  filter_upwards [(reg_fst (η := η)).eventually ((scale_top (number_top (h := h) h0 hs)).eventually_gt_atTop 0)] with a hb
  have e : (avg (tab a) fun X => (tuples (value sides h f a) (lone sides h f t a) x X : ℝ)) =
      ∑ L : Fin k → Idx sides h a.1, prb (tab a) fun X => Function.Injective L ∧ ∀ i, L i ∈ lone sides h f t a X ∧ x i < value sides h f a (L i) X := by
    simp only [prb_avg]; rw [← avg_sum]
    congr 1; funext X; unfold tuples; rw [card_filter]; push_cast
    exact sum_congr rfl fun L _ => by congr
  have z : ∀ L ∉ apart sides h a.1 k, (prb (tab a) fun X => Function.Injective L ∧ ∀ i, L i ∈ lone sides h f t a X ∧ x i < value sides h f a (L i) X) = 0 := by
    intro L hL
    refine prb_zero ?_
    rintro X _ ⟨inj, H⟩
    refine hL (mem_filter.2 ⟨mem_univ _, fun i j hij => by_contra fun q => ?_⟩)
    have hj := (mem_filter.1 (H j).1).2
    exact hj.2 (L i) (fun r => hij (inj r)) q (mem_filter.1 (H i).1).2.1
  rw [e, ← sum_subset (subset_univ (apart sides h a.1 k)) fun L _ hL => z L hL, Real.dist_eq, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun L hL => ?_)
  have ap := (mem_filter.1 hL).2
  have inj : Function.Injective L := fun i j q => by
    by_contra r
    have := ap i j r
    simp only [q] at this
    rw [shared_self (idx_card _)] at this; omega
  have up : (prb (tab a) fun X => Function.Injective L ∧ ∀ i, L i ∈ lone sides h f t a X ∧ x i < value sides h f a (L i) X) ≤
      prb (tab a) fun X => ∀ i, level sides h (x i) a.1 < root h f a X (L i).1 :=
    prb_mono fun X _ H i => (value_iff hb _ _ _).1 (H.2 i).2
  have lo : (prb (tab a) fun X => ∀ i, level sides h (x i) a.1 < root h f a X (L i).1) ≤
      (prb (tab a) fun X => Function.Injective L ∧ ∀ i, L i ∈ lone sides h f t a X ∧ x i < value sides h f a (L i) X) +
        ∑ J ∈ near sides h L, prb (tab a) fun X => (∀ i, level sides h t a.1 < root h f a X (L i).1) ∧ level sides h t a.1 < root h f a X J := by
    refine (prb_le_add (R := fun X => ∃ J : Idx sides h a.1, J.1 ∈ near sides h L ∧ ((∀ i, t < value sides h f a (L i) X) ∧ t < value sides h f a J X))
      fun X _ H => ?_).trans (add_le_add le_rfl (near_sum (R := fun J X => (∀ i, t < value sides h f a (L i) X) ∧ t < value sides h f a J X)
        (fun J X => by simp only [value_iff hb]) fun X H => H))
    have H : ∀ i, x i < value sides h f a (L i) X := fun i => (value_iff hb _ _ _).2 (H i)
    have H' : ∀ i, t < value sides h f a (L i) X := fun i => (hx i).trans_lt (H i)
    rcases lone_or hL H' with q | ⟨J, j1, j2⟩
    · exact Or.inl ⟨inj, fun i => ⟨q i, H i⟩⟩
    · exact Or.inr ⟨J, j1, H', j2⟩
  rw [abs_of_nonneg (by linarith)]; linarith

theorem lone_all (h0 : 0 < h) (hs : sides.Nonempty) (hη : 0 < η) (hf : BallsNormal.Nonaffine h f) (t : ℝ) :
    Tendsto (fun a : ℕ × ℕ => prb (tab a) fun X => ∃ I, t < value sides h f a I X ∧ I ∉ lone sides h f t a X) (reg η) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => prb_nonneg _ _) ?_ (crowd_small h0 hs hη hf t 1)
  filter_upwards [(reg_fst (η := η)).eventually ((scale_top (number_top (h := h) h0 hs)).eventually_gt_atTop 0)] with a hb
  have ap : ∀ L : Fin 1 → Idx sides h a.1, L ∈ apart sides h a.1 1 := fun L => mem_filter.2 ⟨mem_univ _, fun i j q => absurd (Subsingleton.elim i j) q⟩
  refine (prb_le_sum (apart sides h a.1 1) (Q := fun L X => ∃ J : Idx sides h a.1, J.1 ∈ near sides h L ∧
    ((∀ i, t < value sides h f a (L i) X) ∧ t < value sides h f a J X)) fun X _ H => ?_).trans (sum_le_sum fun L _ =>
      near_sum (R := fun J X => (∀ i, t < value sides h f a (L i) X) ∧ t < value sides h f a J X) (fun J X => by simp only [value_iff hb]) fun X H => H)
  obtain ⟨I, i1, i2⟩ := H
  refine ⟨fun _ => I, ap _, ?_⟩
  rcases lone_or (ap fun _ => I) (fun _ => i1) with q | ⟨J, j1, j2⟩
  · exact absurd (q 0) i2
  · exact ⟨J, j1, fun _ => i1, j2⟩

theorem void (h0 : 0 < h) (hs : sides.Nonempty) (hη : 0 < η) (hf : BallsNormal.Nonaffine h f) (t : ℝ) :
    Tendsto (fun a : ℕ × ℕ => prb (tab a) fun X => ∀ I, value sides h f a I X ≤ t) (reg η) (𝓝 (Real.exp (-Real.exp (-t)))) :=
  void_limit (fun _ _ _ hI => (mem_filter.1 hI).2.1) (fun _ x hx => lone_moments h0 hs hη hf x hx) (lone_all h0 hs hη hf t)

theorem single (h0 : 0 < h) (hs : sides.Nonempty) (hη : 0 < η) (hf : BallsNormal.Nonaffine h f) {s t : ℝ} (hst : t ≤ s) :
    Tendsto (fun a : ℕ × ℕ => prb (tab a) fun X => ∃ I, s < value sides h f a I X ∧ ∀ J, J ≠ I → value sides h f a J X ≤ t) (reg η)
      (𝓝 (Real.exp (-s) * Real.exp (-Real.exp (-t)))) :=
  single_limit hst (fun _ _ _ hI => (mem_filter.1 hI).2.1) (fun _ x hx => lone_moments h0 hs hη hf x hx) (lone_all h0 hs hη hf t)

end BallsGumbel
