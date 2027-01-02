module

public import Review.BallsSpectrumProof.Cover
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # A positive limit gives finitely many marks -/

noncomputable section
namespace BallsSpec
open Finset BallsRect BallsConc Filter Topology
open scoped Classical

variable {r a b : ℕ}

lemma PP_price (hr : 1 ≤ r) (G : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b)) :
    PP r G R C = ((1 / (#(A r) : ℝ)) ^ #R * (1 / (#(Q r) : ℝ)) ^ #C * compatible (A r) (Q r) (rest G R C) +
      (1 / (#(Q r) : ℝ)) ^ #R * (1 / (#(A r) : ℝ)) ^ #C * compatible (Q r) (A r) (rest G R C)) / 2 := by
  unfold PP; rw [price (alph_A hr), price (alph_Q hr)]

lemma PP_nonneg (hr : 1 ≤ r) (G : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b)) :
    0 ≤ PP r G R C := by unfold PP mc; positivity

/-- Finitely many values for boundedly many marks and edges. -/
lemma values (hr : 1 ≤ r) (E : ℕ) : ∃ V : Finset ℝ, ∀ {a b : ℕ} (G : Finset (Fin a × Fin b)) (R : Finset (Fin a))
    (C : Finset (Fin b)), #R ≤ E → #C ≤ E → #(rest G R C) ≤ E → PP r G R C ∈ V := by
  let f (u v : ℕ) {m m' : ℕ} (H : Finset (Fin m × Fin m')) : ℝ :=
    ((1 / (#(A r) : ℝ)) ^ u * (1 / (#(Q r) : ℝ)) ^ v * compatible (A r) (Q r) H +
      (1 / (#(Q r) : ℝ)) ^ u * (1 / (#(A r) : ℝ)) ^ v * compatible (Q r) (A r) H) / 2
  refine ⟨(range (E + 1)).biUnion fun u => (range (E + 1)).biUnion fun v => (range (E + 1)).biUnion fun m =>
    (range (E + 1)).biUnion fun m' => univ.image fun H : Finset (Fin m × Fin m') => f u v H, ?_⟩
  intro a b G R C h1 h2 h3
  obtain ⟨m, m', H', e, g, k1, k2, he, hg, hH⟩ := compress (rest G R C)
  simp only [mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  refine ⟨#R, by omega, #C, by omega, m, by omega, m', by omega, H', ?_⟩
  rw [PP_price hr, hH, compat_place (alph_A hr) H' he hg, compat_place (alph_Q hr) H' he hg]

def dR (H : Finset (Fin a × Fin b)) (i : Fin a) : ℕ := #{j | (i, j) ∈ H}
def dC (H : Finset (Fin a × Fin b)) (j : Fin b) : ℕ := #{i | (i, j) ∈ H}

/-- More marks at lines of large degree change little. -/
lemma step (hr : 1 ≤ r) {θ : ℝ} (θ1 : θ < 1) (t1 : 1 - 1 / (#(A r) : ℝ) ≤ θ) (t2 : 1 - 1 / (#(Q r) : ℝ) ≤ θ)
    (G : Finset (Fin a × Fin b)) {R R' : Finset (Fin a)} {C C' : Finset (Fin b)} (d1 : Disjoint R R') (d2 : Disjoint C C')
    {D : ℕ} (h1 : ∀ i ∈ R', D ≤ dR (rest G R C) i) (h2 : ∀ j ∈ C', D ≤ dC (rest G R C) j) :
    PP r G (R ∪ R') (C ∪ C') ≤ PP r G R C ∧ PP r G R C ≤ PP r G (R ∪ R') (C ∪ C') + (#R' + #C') * θ ^ D := by
  have θ0 : 0 ≤ θ := by
    refine le_trans ?_ t1
    have : (1 : ℝ) ≤ #(A r) := by rw [card_A]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have key {S T : Finset (Fin r → ℕ)} (h : Alph S T) (f1 : ∀ x ∈ S, x ≠ 0 → ∃ y ∈ T, x ⬝ᵥ y ≠ 0)
      (f2 : ∀ x ∈ T, x ≠ 0 → ∃ y ∈ S, x ⬝ᵥ y ≠ 0) (h1' : 1 - 1 / (#T : ℝ) ≤ θ) (h2' : 1 - 1 / (#S : ℝ) ≤ θ) :
      mc S T G (R ∪ R') (C ∪ C') ≤ mc S T G R C ∧
      mc S T G R C ≤ mc S T G (R ∪ R') (C ∪ C') + (#R' + #C') * θ ^ D := by
    have hS0 : (1 : ℝ) ≤ #S := by exact_mod_cast card_pos.mpr ⟨0, h.s0⟩
    have t0 : (1 : ℝ) ≤ #T := by exact_mod_cast card_pos.mpr ⟨0, h.t0⟩
    have l := loss h f1 f2 (rest G R C) R' C' h1' h2' θ1.le h1 h2
    have e : mc S T G (R ∪ R') (C ∪ C') = (1 / (#S : ℝ)) ^ #R * (1 / (#T : ℝ)) ^ #C * mc S T (rest G R C) R' C' := by
      rw [price h, price h, rest_union, card_union_of_disjoint d1, card_union_of_disjoint d2, pow_add, pow_add]; ring
    rw [e, price h G R C]
    have p0 : 0 ≤ (1 / (#S : ℝ)) ^ #R * (1 / (#T : ℝ)) ^ #C := by positivity
    have p1 : (1 / (#S : ℝ)) ^ #R * (1 / (#T : ℝ)) ^ #C ≤ 1 :=
      mul_le_one₀ (pow_le_one₀ (by positivity) (div_le_one_of_le₀ hS0 (by positivity))) (by positivity)
        (pow_le_one₀ (by positivity) (div_le_one_of_le₀ t0 (by positivity)))
    have q0 : 0 ≤ ((#R' : ℝ) + #C') * θ ^ D := by positivity
    refine ⟨mul_le_mul_of_nonneg_left l.1 p0, (mul_le_mul_of_nonneg_left l.2 p0).trans ?_⟩
    rw [mul_add]
    have := mul_le_mul_of_nonneg_right p1 q0
    linarith
  have k1 := key (alph_A hr) full_A full_Q t2 t1
  have k2 := key (alph_Q hr) full_Q full_A t1 t2
  unfold PP; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

def bigR (H : Finset (Fin a × Fin b)) (D : ℕ) : Finset (Fin a) := {i | D ≤ dR H i}
def bigC (H : Finset (Fin a × Fin b)) (D : ℕ) : Finset (Fin b) := {j | D ≤ dC H j}

lemma swp_dR (H : Finset (Fin a × Fin b)) (j : Fin b) : dR (swp H) j = dC H j := by
  unfold dR dC; simp_rw [mem_swp]

lemma big_cover {H : Finset (Fin a × Fin b)} {K : Finset (Fin a)} {K' : Finset (Fin b)}
    (cov : ∀ i j, (i, j) ∈ H → i ∈ K ∨ j ∈ K') {D : ℕ} (h : #K' < D) : bigR H D ⊆ K := by
  intro i hi
  by_contra c
  have : #{j | (i, j) ∈ H} ≤ #K' := card_le_card fun j hj => (cov i j (mem_filter.mp hj).2).resolve_left c
  have := (mem_filter.mp hi).2
  unfold dR at this; omega

lemma few_rest {H : Finset (Fin a × Fin b)} {K : Finset (Fin a)} {K' : Finset (Fin b)}
    (cov : ∀ i j, (i, j) ∈ H → i ∈ K ∨ j ∈ K') (D : ℕ) :
    #(rest H (bigR H D) (bigC H D)) ≤ #K * D + #K' * D := by
  have sub : rest H (bigR H D) (bigC H D) ⊆
      ((K.filter (· ∉ bigR H D)).biUnion fun i => ({j | (i, j) ∈ H} : Finset (Fin b)).image fun j => (i, j)) ∪
      ((K'.filter (· ∉ bigC H D)).biUnion fun j => ({i | (i, j) ∈ H} : Finset (Fin a)).image fun i => (i, j)) := by
    rintro ⟨i, j⟩ h
    obtain ⟨h1, h2, h3⟩ := mem_rest.mp h
    rw [mem_union]
    rcases cov i j h1 with c | c
    · exact .inl (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨c, h2⟩, mem_image.mpr ⟨j, by simpa using h1, rfl⟩⟩)
    · exact .inr (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨c, h3⟩, mem_image.mpr ⟨i, by simpa using h1, rfl⟩⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (card_biUnion_le_card_mul _ _ D fun i hi => ?_).trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
    have := (mem_filter.mp hi).2
    simp only [bigR, mem_filter, mem_univ, true_and, not_le] at this
    exact card_image_le.trans this.le
  · refine (card_biUnion_le_card_mul _ _ D fun i hi => ?_).trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
    have := (mem_filter.mp hi).2
    simp only [bigC, mem_filter, mem_univ, true_and, not_le] at this
    exact card_image_le.trans this.le

theorem compact (hr : 1 ≤ r) (U : Ultrafilter ℕ) {a b : ℕ → ℕ} (G : ∀ k, Finset (Fin (a k) × Fin (b k)))
    (R₀ : ∀ k, Finset (Fin (a k))) (C₀ : ∀ k, Finset (Fin (b k))) {x : ℝ} (x0 : 0 < x)
    (ht : Tendsto (fun k => PP r (G k) (R₀ k) (C₀ k)) U (𝓝 x)) :
    ∃ (R : ∀ k, Finset (Fin (a k))) (C : ∀ k, Finset (Fin (b k))) (E : ℕ),
      (∀ᶠ k in (U : Filter ℕ), PP r (G k) (R₀ k ∪ R k) (C₀ k ∪ C k) = x ∧ #(R₀ k ∪ R k) ≤ E ∧ #(C₀ k ∪ C k) ≤ E ∧
        #(rest (G k) (R₀ k ∪ R k) (C₀ k ∪ C k)) ≤ E) ∧
      (∀ k, Disjoint (R₀ k) (R k) ∧ Disjoint (C₀ k) (C k)) ∧
      ∀ D : ℕ, ∀ᶠ k in (U : Filter ℕ), (∀ i ∈ R k, D ≤ dR (rest (G k) (R₀ k) (C₀ k)) i) ∧
        ∀ j ∈ C k, D ≤ dC (rest (G k) (R₀ k) (C₀ k)) j := by
  obtain ⟨θ, θ0, θ1, t1, t2, t3, t4, t5, t6⟩ := theta hr
  have pw : Tendsto (fun n : ℕ => θ ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one θ0.le θ1
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ n, M ≤ n → θ ^ n < x / 2 := by
    have := pw.eventually (gt_mem_nhds (half_pos x0)); exact eventually_atTop.mp this
  let H k := rest (G k) (R₀ k) (C₀ k)
  -- bounded covers and marks
  have cov : ∀ᶠ k in (U : Filter ℕ), #(R₀ k) ≤ M ∧ #(C₀ k) ≤ M ∧ ∃ (K : Finset (Fin (a k))) (K' : Finset (Fin (b k))),
      #K ≤ M ∧ #K' ≤ M ∧ ∀ i j, (i, j) ∈ H k → i ∈ K ∨ j ∈ K' := by
    filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self x0))] with k hk
    have big : ∀ n, x / 2 < θ ^ n → n ≤ M := fun n h => by
      by_contra c; exact absurd (hM n (by omega)) (not_lt.mpr h.le)
    have aA : 0 ≤ 1 / (#(A r) : ℝ) := by positivity
    have aQ : 0 ≤ 1 / (#(Q r) : ℝ) := by positivity
    have pp1 (u : ℕ) : (1 / (#(A r) : ℝ)) ^ u ≤ 1 := pow_le_one₀ aA (t3.trans θ1.le)
    have pp2 (u : ℕ) : (1 / (#(Q r) : ℝ)) ^ u ≤ 1 := pow_le_one₀ aQ (t4.trans θ1.le)
    have qA (u : ℕ) := pow_le_pow_left₀ aA t3 u
    have qQ (u : ℕ) := pow_le_pow_left₀ aQ t4 u
    rw [PP_price hr] at hk
    obtain ⟨m, K, K', k1, k2, k3, k4, k5⟩ := cover (alph_A hr) (H k)
    have c1 := compat_one (A r) (Q r) (H k); have c1' := compat_nonneg (A r) (Q r) (H k)
    have c2 := compat_one (Q r) (A r) (H k); have c2' := compat_nonneg (Q r) (A r) (H k)
    have cutoff {n : ℕ} (h1 : (1 / (#(A r) : ℝ)) ^ #(R₀ k) * (1 / (#(Q r) : ℝ)) ^ #(C₀ k) * compatible (A r) (Q r) (H k) ≤ θ ^ n)
      (h2 : (1 / (#(Q r) : ℝ)) ^ #(R₀ k) * (1 / (#(A r) : ℝ)) ^ #(C₀ k) * compatible (Q r) (A r) (H k) ≤ θ ^ n) : n ≤ M :=
        big n (by linarith)
    have tri {x y z t : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (h1 : x ≤ 1) (h2 : y ≤ 1) (h3 : z ≤ 1)
        (h : x ≤ t ∨ y ≤ t ∨ z ≤ t) : x * y * z ≤ t := by
      rcases h with h | h | h
      · exact (mul_le_of_le_one_right (by positivity) h3).trans ((mul_le_of_le_one_right x0 h2).trans h)
      · exact (mul_le_of_le_one_right (by positivity) h3).trans ((mul_le_of_le_one_left y0 h1).trans h)
      · exact (mul_le_of_le_one_left z0 (mul_le_one₀ h1 y0 h2)).trans h
    have m1 : m ≤ M := cutoff
      (tri (by positivity) (by positivity) c1' (pp1 _) (pp2 _) c1 (.inr (.inr (k4.trans (pow_le_pow_left₀ (edge_nonneg _ _) t5 m)))))
      (tri (by positivity) (by positivity) c2' (pp2 _) (pp1 _) c2 (.inr (.inr (k5.trans (pow_le_pow_left₀ (edge_nonneg _ _) t6 m)))))
    refine ⟨cutoff ?_ ?_, cutoff ?_ ?_, K, K', k1.trans m1, k2.trans m1, k3⟩
    · exact tri (by positivity) (by positivity) c1' (pp1 _) (pp2 _) c1 (.inl (qA _))
    · exact tri (by positivity) (by positivity) c2' (pp2 _) (pp1 _) c2 (.inl (qQ _))
    · exact tri (by positivity) (by positivity) c1' (pp1 _) (pp2 _) c1 (.inr (.inl (qQ _)))
    · exact tri (by positivity) (by positivity) c2' (pp2 _) (pp1 _) c2 (.inr (.inl (qA _)))
  have szC : ∀ {D : ℕ}, M < D → ∀ᶠ k in (U : Filter ℕ), #(bigR (H k) D) ≤ M ∧ #(bigC (H k) D) ≤ M := by
    intro D hD
    filter_upwards [cov] with k ⟨_, _, K, K', k1, k2, k3⟩
    refine ⟨(card_le_card (big_cover k3 (by omega))).trans k1, ?_⟩
    have := big_cover (H := swp (H k)) (K := K') (K' := K) (fun j i h => (k3 i j (mem_swp.mp h)).symm) (D := D) (by omega)
    have e : bigR (swp (H k)) D = bigC (H k) D := by unfold bigR bigC; simp_rw [swp_dR]
    rw [e] at this
    exact (card_le_card this).trans k2
  -- the number of lines of degree at least D settles
  let Pc c := ∃ D, M < D ∧ ∀ᶠ k in (U : Filter ℕ), #(bigR (H k) D) + #(bigC (H k) D) ≤ c
  have ex : ∃ c, Pc c := ⟨M + M, M + 1, by omega, by
    filter_upwards [szC (D := M + 1) (by omega)] with k hk; omega⟩
  obtain ⟨D₀, hD, hD'⟩ := Nat.find_spec ex
  have stable : ∀ D, D₀ ≤ D → ∀ᶠ k in (U : Filter ℕ), bigR (H k) D₀ = bigR (H k) D ∧ bigC (H k) D₀ = bigC (H k) D := by
    intro D hd
    have low : ∀ᶠ k in (U : Filter ℕ), Nat.find ex ≤ #(bigR (H k) D) + #(bigC (H k) D) := by
      by_contra c
      have c := Ultrafilter.eventually_not.mpr c
      have pos : 0 < Nat.find ex := by
        obtain ⟨k, hk⟩ := c.exists; omega
      refine Nat.find_min ex (m := Nat.find ex - 1) (by omega) ⟨D, by omega, ?_⟩
      filter_upwards [c] with k hk; omega
    filter_upwards [low, hD'] with k h1 h2
    have s1 : bigR (H k) D ⊆ bigR (H k) D₀ := fun i hi => mem_filter.mpr ⟨mem_univ _, hd.trans (mem_filter.mp hi).2⟩
    have s2 : bigC (H k) D ⊆ bigC (H k) D₀ := fun i hi => mem_filter.mpr ⟨mem_univ _, hd.trans (mem_filter.mp hi).2⟩
    have l1 := card_le_card s1; have l2 := card_le_card s2
    exact ⟨(eq_of_subset_of_card_le s1 (by omega)).symm, (eq_of_subset_of_card_le s2 (by omega)).symm⟩
  have deg : ∀ D : ℕ, ∀ᶠ k in (U : Filter ℕ), (∀ i ∈ bigR (H k) D₀, D ≤ dR (H k) i) ∧ ∀ j ∈ bigC (H k) D₀, D ≤ dC (H k) j := by
    intro D
    filter_upwards [stable (max D D₀) (le_max_right _ _)] with k ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [h1] at hi; exact (le_max_left _ _).trans (mem_filter.mp hi).2
    · rw [h2] at hi; exact (le_max_left _ _).trans (mem_filter.mp hi).2
  have dis : ∀ k, Disjoint (R₀ k) (bigR (H k) D₀) ∧ Disjoint (C₀ k) (bigC (H k) D₀) := by
    intro k
    constructor
    · rw [disjoint_left]; intro i hi hb
      have h1 := (mem_filter.mp hb).2
      have : dR (H k) i = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j _ h => (mem_rest.mp h).2.1 hi)
      omega
    · rw [disjoint_left]; intro i hi hb
      have h1 := (mem_filter.mp hb).2
      have : dC (H k) i = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j _ h => (mem_rest.mp h).2.2 hi)
      omega
  let v k := PP r (G k) (R₀ k ∪ bigR (H k) D₀) (C₀ k ∪ bigC (H k) D₀)
  have small : ∀ᶠ k in (U : Filter ℕ), #(R₀ k ∪ bigR (H k) D₀) ≤ 2 * M * D₀ ∧ #(C₀ k ∪ bigC (H k) D₀) ≤ 2 * M * D₀ ∧
      #(rest (G k) (R₀ k ∪ bigR (H k) D₀) (C₀ k ∪ bigC (H k) D₀)) ≤ 2 * M * D₀ := by
    filter_upwards [cov, szC hD] with k ⟨a1, a2, K, K', k1, k2, k3⟩ ⟨b1, b2⟩
    have c1 := card_union_le (R₀ k) (bigR (H k) D₀)
    have c2 := card_union_le (C₀ k) (bigC (H k) D₀)
    have m1 : 2 * M ≤ 2 * M * D₀ := Nat.le_mul_of_pos_right _ (by omega)
    refine ⟨by omega, by omega, ?_⟩
    rw [← rest_union]
    refine (few_rest k3 D₀).trans ?_
    have := Nat.mul_le_mul_right D₀ k1; have := Nat.mul_le_mul_right D₀ k2
    nlinarith
  have lim : Tendsto v U (𝓝 x) := by
    have d0 : Tendsto (fun k => PP r (G k) (R₀ k) (C₀ k) - v k) U (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have pw' : Tendsto (fun n : ℕ => (2 * M : ℝ) * θ ^ n) atTop (𝓝 0) := by simpa using pw.const_mul (2 * M : ℝ)
      obtain ⟨D, hDε⟩ := (pw'.eventually (gt_mem_nhds hε)).exists
      filter_upwards [deg D, szC hD] with k ⟨g1, g2⟩ ⟨b1, b2⟩
      have s := step hr θ1 t1 t2 (G k) (dis k).1 (dis k).2 g1 g2
      have : ((#(bigR (H k) D₀) : ℝ) + #(bigC (H k) D₀)) * θ ^ D ≤ 2 * M * θ ^ D := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (#(bigR (H k) D₀) : ℝ) ≤ M := by exact_mod_cast b1
        have : (#(bigC (H k) D₀) : ℝ) ≤ M := by exact_mod_cast b2
        linarith
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [s.1, s.2]
    simpa using ht.sub d0
  obtain ⟨V, hV⟩ := values hr (2 * M * D₀)
  have fin : ∀ᶠ k in (U : Filter ℕ), v k = x := by
    have op : ((V.erase x : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 x := (V.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [small, lim.eventually op] with k ⟨h1, h2, h3⟩ h4
    by_contra c
    exact h4 (mem_coe.mpr (mem_erase.mpr ⟨c, hV _ _ _ h1 h2 h3⟩))
  exact ⟨fun k => bigR (H k) D₀, fun k => bigC (H k) D₀, 2 * M * D₀, by
    filter_upwards [fin, small] with k h1 h2; exact ⟨h1, h2⟩, dis, deg⟩

end BallsSpec
