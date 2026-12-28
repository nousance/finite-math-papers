module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Set.Finite.List
public import Review.BinaryProductProof.FrontHanner
public import Review.BinaryProductProof.FrontPolytope
public import Review.ProductQuotaProof.Limits
public import Review.ProductQuotaProof.Words

@[expose] public section

/-! # The size of the smaller count

The largest value of the smaller one of the numbers of cliques and of stable sets over all
graphs with `m` vertices, the empty set included in both, and its leading term. The number of
vertices and the number of facets of a two-level polytope of dimension `m+1` are compared in
the same way. -/

noncomputable section
namespace FiniteMath.Verification.ProductOscillation

open Filter Asymptotics Module

/-! ## Graphs -/

def cliques {m : ℕ} (G : SimpleGraph (Fin m)) : ℕ := {S : Set (Fin m) | G.IsClique S}.ncard

def stableSets {m : ℕ} (G : SimpleGraph (Fin m)) : ℕ := {S : Set (Fin m) | G.IsIndepSet S}.ncard

/-- The values of the smaller count. -/
def smaller (m : ℕ) : Set ℕ :=
  {n | ∃ G : SimpleGraph (Fin m), n = min (cliques G) (stableSets G)}

/-- The largest smaller count over graphs with `m` vertices. -/
def M (m : ℕ) : ℕ := sSup (smaller m)

open SignProjection.Front (cl_cliques cl_stable)
open SignProjection.Quota (Best run lead off best_bounds best_spread graph_word word_graph)

private theorem values {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∃ w : List Bool, w.length = m ∧ cliques G ≤ (run w (1,1)).1 ∧
      stableSets G ≤ (run w (1,1)).2 := by
  obtain ⟨w, len, a, b⟩ := graph_word G
  exact ⟨w, len.trans (Fintype.card_fin m), (cl_cliques G).trans_le a, (cl_stable G).trans_le b⟩

private theorem realized (w : List Bool) {m : ℕ} (len : w.length = m) :
    ∃ G : SimpleGraph (Fin m), cliques G = (run w (1,1)).1 ∧ stableSets G = (run w (1,1)).2 := by
  subst len
  obtain ⟨G, -, a, b⟩ := word_graph w
  exact ⟨G, (cl_cliques G).trans a, (cl_stable G).trans b⟩

private theorem finite_words (m : ℕ) : {w : List Bool | w.length = m}.Finite :=
  List.finite_length_eq Bool m

private theorem is_best (m : ℕ) : ∃ n, Best m n ∧ IsGreatest (smaller m) n := by
  obtain ⟨w, len, max⟩ := Set.exists_max_image {w : List Bool | w.length = m}
    (fun w => min (run w (1,1)).1 (run w (1,1)).2) (finite_words m)
    ⟨List.replicate m false, by simp⟩
  refine ⟨_, ⟨max, w, len, rfl⟩, ?_, ?_⟩
  · obtain ⟨G, a, b⟩ := realized w len
    exact ⟨G, by rw [a, b]⟩
  · rintro _ ⟨G, rfl⟩
    obtain ⟨w', len', a, b⟩ := values G
    exact (min_le_min a b).trans (max w' len')

private theorem best (m : ℕ) : Best m (M m) := by
  obtain ⟨n, h, g⟩ := is_best m
  rw [M, g.csSup_eq]; exact h

/-- The value is attained. -/
theorem greatest (m : ℕ) : IsGreatest (smaller m) (M m) := by
  obtain ⟨n, -, h⟩ := is_best m
  rw [M, h.csSup_eq]; exact h

/-- The two counts of the graph of `q` isolated vertices and then `m - q` vertices that are
joined to all earlier ones. -/
def twoRuns (m q : ℕ) : ℕ × ℕ := ((q+1) * 2^(m-q), 2^q + m - q)

/-- The two counts of a graph with a large product are at most those of two runs, up to a
factor `1 + O(log m / m)` that does not depend on the graph, after an exchange if necessary. -/
theorem two_runs : ∃ (C : ℝ) (N : ℕ), ∀ m, N ≤ m → ∀ G : SimpleGraph (Fin m),
    (m : ℝ) * 2^m / 4 ≤ cliques G * stableSets G →
    ∃ q : ℕ, (m : ℝ)/5 ≤ q ∧ q ≤ m ∧
      ((cliques G : ℝ) ≤ (1 + C * (Real.log m / m)) * (twoRuns m q).1 ∧
        (stableSets G : ℝ) ≤ (1 + C * (Real.log m / m)) * (twoRuns m q).2 ∨
       (stableSets G : ℝ) ≤ (1 + C * (Real.log m / m)) * (twoRuns m q).1 ∧
        (cliques G : ℝ) ≤ (1 + C * (Real.log m / m)) * (twoRuns m q).2) := by
  obtain ⟨N, hN⟩ := SignProjection.Quota.eventually_large
  refine ⟨240, max N 3, fun m hm G prod => ?_⟩
  have large := hN m ((le_max_left _ _).trans hm)
  have m3 : 3 ≤ m := (le_max_right _ _).trans hm
  obtain ⟨w, len, a, b⟩ := values G
  have ab : cliques G * stableSets G ≤ (run w (1,1)).1 * (run w (1,1)).2 := Nat.mul_le_mul a b
  have prod' : m * 2^m ≤ 4 * ((run w (1,1)).1 * (run w (1,1)).2) := by
    have h1 : (m : ℝ) * 2^m ≤ 4 * (cliques G * stableSets G) := by linarith
    have h2 : m * 2^m ≤ 4 * (cliques G * stableSets G) := by exact_mod_cast h1
    omega
  obtain ⟨q, big, hq, h⟩ := SignProjection.Quota.two_runs large w len prod'
  have sl := SignProjection.Quota.slack_le m3
  have e : SignProjection.Quota.twoRun m q = twoRuns m q := by
    simp only [SignProjection.Quota.twoRun, twoRuns, Nat.add_sub_assoc hq]
  rw [e] at h
  have a' : (cliques G : ℝ) ≤ (run w (1,1)).1 := by exact_mod_cast a
  have b' : (stableSets G : ℝ) ≤ (run w (1,1)).2 := by exact_mod_cast b
  have up (n : ℕ) : (1 + SignProjection.Quota.slack m) * (n : ℝ) ≤
      (1 + 240 * (Real.log m / m)) * n :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  refine ⟨q, ?_, hq, ?_⟩
  · have : (m : ℝ) ≤ 5 * q := by exact_mod_cast big
    linarith
  · rcases h with ⟨x, y⟩ | ⟨x, y⟩
    · exact Or.inl ⟨a'.trans (x.trans (up _)), b'.trans (y.trans (up _))⟩
    · exact Or.inr ⟨b'.trans (x.trans (up _)), a'.trans (y.trans (up _))⟩

def x (m : ℕ) : ℝ := (m + Real.logb 2 (m/2)) / 2

/-- The distance from `x m` to the nearest integer. -/
def δ (m : ℕ) : ℝ := ⨅ j : ℤ, |x m - j|

/-- The leading term. -/
def leading (m : ℕ) : ℝ := √((m : ℝ)/2 * 2^m) * (2 : ℝ) ^ (-δ m)

private theorem δ_eq (m : ℕ) : δ m = off m := by
  refine le_antisymm (ciInf_le ⟨0, ?_⟩ (round (x m))) (le_ciInf fun j => round_le _ _)
  rintro _ ⟨j, rfl⟩
  exact abs_nonneg _

private theorem leading_eq {m : ℕ} (pos : 0 < m) : leading m = lead m := by
  rw [leading, δ_eq, SignProjection.Quota.lead_eq pos]

/-- The relative error is of the order `log m / m`. -/
theorem oscillation :
    (fun m : ℕ => (M m : ℝ) / leading m - 1) =O[atTop] fun m : ℕ => Real.log m / m := by
  obtain ⟨C, N, hC, h⟩ := best_bounds
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with m hm
  have pos : 0 < m := (le_max_right N 1).trans hm
  obtain ⟨a, b⟩ := h m ((le_max_left _ _).trans hm) _ (best m)
  have lp := SignProjection.Quota.lead_pos m
  have ln : 0 ≤ Real.log m / m := div_nonneg (Real.log_nonneg (by exact_mod_cast pos)) (by positivity)
  rw [leading_eq pos, Real.norm_of_nonneg ln, Real.norm_eq_abs, abs_le]
  have h1 : 1 ≤ (M m : ℝ) / lead m := (one_le_div lp).2 a
  have h2 : (M m : ℝ) / lead m ≤ 1 + C * (Real.log m / m) := (div_le_iff₀ lp).2 b
  constructor <;> nlinarith [mul_nonneg hC.le ln]

/-- The lower and the upper limit. -/
theorem limits :
    liminf (fun m : ℕ => (M m : ℝ) / √(m * 2^m)) atTop = 1/2 ∧
    limsup (fun m : ℕ => (M m : ℝ) / √(m * 2^m)) atTop = 1/√2 :=
  (best_spread best).limits

/-! ## Two-level polytopes -/

abbrev Space (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

/-- A full-dimensional polytope: the hull of finitely many points that affinely span. -/
def Body (K : Set (Space d)) : Prop :=
  (∃ S : Finset (Space d), K = convexHull ℝ (S : Set (Space d))) ∧ affineSpan ℝ K = ⊤

def vertices (K : Set (Space d)) : Set (Space d) := K.extremePoints ℝ

/-- A nonempty intersection with a supporting hyperplane, of dimension `d - 1`. -/
def Facet (K F : Set (Space d)) : Prop :=
  F.Nonempty ∧ (∃ (a : Space d) (b : ℝ), (∀ x ∈ K, a ⬝ᵥ x ≤ b) ∧ F = {x ∈ K | a ⬝ᵥ x = b}) ∧
    finrank ℝ (vectorSpan ℝ F) + 1 = d

def facets (K : Set (Space d)) : Set (Set (Space d)) := {F | Facet K F}

/-- Whenever a hyperplane cuts out a facet, all vertices lie on it or on one
parallel hyperplane. -/
def TwoLevel (K : Set (Space d)) : Prop :=
  Body K ∧ ∀ (a : Space d) (b : ℝ), (∀ x ∈ K, a ⬝ᵥ x ≤ b) → Facet K {x ∈ K | a ⬝ᵥ x = b} →
    ∃ c, ∀ x ∈ vertices K, a ⬝ᵥ x = b ∨ a ⬝ᵥ x = c

/-- The values of the smaller one of the numbers of vertices and facets. -/
def smallerPolytope (d : ℕ) : Set ℕ :=
  {n | ∃ K : Set (Space d), TwoLevel K ∧ n = min (vertices K).ncard (facets K).ncard}

/-- The largest one in dimension `m + 1` is `2 M m`. -/
theorem polytopes (m : ℕ) : IsGreatest (smallerPolytope (m+1)) (2 * M m) := by
  obtain ⟨⟨G, hG⟩, max⟩ := greatest m
  constructor
  · obtain ⟨w, len, a, b⟩ := values G
    have r := SignProjection.Quota.run_reach w
    obtain ⟨⟨p, q⟩, hq, le⟩ := r.le_front
    rw [len] at hq
    obtain ⟨K, -, two, hv, hf⟩ := SignProjection.Front.front_hanner (d := m+1) (by omega) hq
    refine ⟨K, two, ?_⟩
    change (vertices K).ncard = _ at hv
    change (facets K).ncard = _ at hf
    rw [hv, hf]
    have le1 : (run w (1,1)).1 ≤ p := le.1
    have le2 : (run w (1,1)).2 ≤ q := le.2
    have mem : min p q ∈ smaller m := by
      obtain ⟨w', len', e⟩ := SignProjection.Quota.reach_word (SignProjection.Front.front_reach hq)
      obtain ⟨H, c, d⟩ := realized w' len'
      exact ⟨H, by rw [c, d, e]⟩
    have := max mem
    omega
  · rintro _ ⟨K, two, rfl⟩
    obtain ⟨p, q, hq, hv, hf⟩ := SignProjection.Front.polytope_below two (by omega : 1 ≤ m+1)
    have mem : min p q ∈ smaller m := by
      obtain ⟨w', len', e⟩ := SignProjection.Quota.reach_word (SignProjection.Front.front_reach hq)
      obtain ⟨H, c, d⟩ := realized w' len'
      exact ⟨H, by rw [c, d, e]⟩
    have := max mem
    change (vertices K).ncard ≤ _ at hv
    change (facets K).ncard ≤ _ at hf
    omega

/-- The lower and the upper limit for polytopes. -/
theorem polytope_limits :
    liminf (fun d : ℕ => ((sSup (smallerPolytope d) : ℕ) : ℝ) / √(d * 2^d)) atTop = 1/√2 ∧
    limsup (fun d : ℕ => ((sSup (smallerPolytope d) : ℕ) : ℝ) / √(d * 2^d)) atTop = 1 := by
  have s := (best_spread best).shift
  have sq2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have ratio : Tendsto (fun d : ℕ => √2 * √(((d-1 : ℕ) : ℝ) / d)) atTop (nhds √2) := by
    have h : Tendsto (fun d : ℕ => ((d-1 : ℕ) : ℝ) / d) atTop (nhds 1) := by
      have h0 : Tendsto (fun d : ℕ => 1 - 1/(d : ℝ)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
      rw [sub_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with d hd
      have : (0 : ℝ) < d := by exact_mod_cast hd
      rw [Nat.cast_sub hd, Nat.cast_one]
      field_simp
    have := (Real.continuous_sqrt.tendsto 1).comp h
    rw [Real.sqrt_one] at this
    simpa using this.const_mul √2
  have t := s.mul sq2 ratio
  have e1 : (1 : ℝ)/2 * √2 = 1/√2 := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by norm_num) sq2.ne',
      Real.mul_self_sqrt (by norm_num), one_mul]
  have e2 : (1 : ℝ)/√2 * √2 = 1 := div_mul_cancel₀ _ sq2.ne'
  rw [e1, e2] at t
  refine (t.congr ?_).limits
  filter_upwards [eventually_ge_atTop 2] with d hd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [(polytopes m).csSup_eq, Nat.add_sub_cancel]
  have a : √((m : ℝ) * 2^m) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have b : √(((m+1 : ℕ) : ℝ) * 2^(m+1)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [div_mul_eq_mul_div, div_eq_div_iff a b]
  have key : √2 * √((m : ℝ) / ((m+1 : ℕ) : ℝ)) * √(((m+1 : ℕ) : ℝ) * 2^(m+1)) =
      2 * √((m : ℝ) * 2^m) := by
    have two : (2 : ℝ) = √4 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
    conv_rhs => rw [two, ← Real.sqrt_mul (by norm_num)]
    congr 1
    have : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [mul_assoc, key]
  push_cast; ring

end FiniteMath.Verification.ProductOscillation
