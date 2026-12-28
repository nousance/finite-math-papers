module

public import FiniteMath.LostPrinciple.Line
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

/-!
# Free coordinates

Let finitely many functions with weights separate the points of K together, and let
`A n` be spanned by their monomials of weight at most n. A segment in the image of K
along which only coordinates of the largest weight D change is in line. So the two
sizes are D(2h−1) and 2Dh.
-/

noncomputable section
open MeasureTheory Finset Polynomial
open scoped Classical
namespace LostPrinciple

variable {K : Type*} [TopologicalSpace K] {r : ℕ}

/-- The span of the monomials in `g 0, …, g (r-1)` of weight at most n, where `g i` has
weight `d i`. -/
def monomials (g : Fin r → C(K, ℝ)) (d : Fin r → ℕ) (n : ℕ) : Submodule ℝ C(K, ℝ) :=
  Submodule.span ℝ {f | ∃ a : Fin r → ℕ, ∑ i, a i * d i ≤ n ∧ f = ∏ i, g i ^ a i}

theorem monomials_report (g : Fin r → C(K, ℝ)) {d : Fin r → ℕ} (pos : ∀ i, 1 ≤ d i) :
    Report (monomials g d) where
  finite n := by
    refine FiniteDimensional.span_of_finite ℝ
      (((Fintype.piFinset fun _ : Fin r => range (n+1)).finite_toSet.image
        fun a => ∏ i, g i ^ a i).subset ?_)
    rintro f ⟨a, ha, rfl⟩
    refine ⟨a, ?_, rfl⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc a i ≤ a i * d i := Nat.le_mul_of_pos_right _ (pos i)
      _ ≤ ∑ j, a j * d j :=
        Finset.single_le_sum (f := fun j => a j * d j) (fun _ _ => Nat.zero_le _) (mem_univ i)
      _ ≤ n := ha
  mono m n hmn := Submodule.span_mono fun _ ⟨a, ha, e⟩ => ⟨a, ha.trans hmn, e⟩
  one := Submodule.subset_span ⟨fun _ => 0, by simp, by simp⟩
  mul i j f k hf hk := by
    have h := Submodule.mul_mem_mul hf hk
    unfold monomials at h
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a + b, ?_, ?_⟩
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      omega
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem coordinate_mem (g : Fin r → C(K, ℝ)) {d : Fin r → ℕ} {D : ℕ} (i : Fin r) (hi : d i ≤ D) :
    g i ∈ monomials g d D := by
  refine Submodule.subset_span ⟨Pi.single i 1, ?_, ?_⟩
  · simpa [Pi.single_apply, ite_mul] using hi
  · rw [Finset.prod_eq_single i (fun j _ ne => by rw [Pi.single_eq_of_ne ne, pow_zero])
      fun h => absurd (mem_univ i) h, Pi.single_eq_same, pow_one]

theorem monomials_separate (g : Fin r → C(K, ℝ)) {d : Fin r → ℕ} {D : ℕ} (max : ∀ i, d i ≤ D)
    (inj : ∀ x y : K, (∀ i, g i x = g i y) → x = y) : separates (monomials g d) D := by
  intro x y ne
  by_contra! h
  exact ne (inj x y fun i => h (g i) (coordinate_mem g i (max i)))

/-- The points over a line along which only coordinates of weight D change are in line. -/
theorem line_in_line (g : Fin r → C(K, ℝ)) {d : Fin r → ℕ} {D : ℕ} (hD : 0 < D)
    (max : ∀ i, d i ≤ D) {u v : Fin r → ℝ} (huv : u ≠ v) (fixed : ∀ i, d i < D → u i = v i) :
    inLine (monomials g d) D {x | ∃ s : ℝ, ∀ i, g i x = u i + s * (v i - u i)} := by
  obtain ⟨m, hm⟩ := Function.ne_iff.mp huv
  have hm' : v m - u m ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
  refine ⟨g m, coordinate_mem g m (max m), fun n f hf => ?_⟩
  -- on the line the coordinate i is the polynomial p i in the coordinate m
  let p (i : Fin r) : ℝ[X] := C (u i) + C ((v i - u i)/(v m - u m)) * (X - C (u m))
  have val {x : K} (hx : ∃ s : ℝ, ∀ i, g i x = u i + s * (v i - u i)) (i : Fin r) :
      g i x = (p i).eval (g m x) := by
    obtain ⟨s, hs⟩ := hx
    simp only [p, eval_add, eval_mul, eval_sub, eval_C, eval_X, hs]
    rw [add_sub_cancel_left, mul_comm s (v m - u m), ← mul_assoc, div_mul_cancel₀ _ hm']
    ring
  have deg (i : Fin r) : (p i).natDegree * D ≤ d i := by
    by_cases h : d i < D
    · have : p i = C (u i) := by simp [p, fixed i h]
      rw [this, natDegree_C, zero_mul]
      exact Nat.zero_le _
    · have : (p i).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
      calc (p i).natDegree * D ≤ 1 * D := Nat.mul_le_mul_right D this
        _ ≤ d i := by omega
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, ha, rfl⟩ := hf
    refine ⟨∏ i, p i ^ a i, ?_, fun x hx => ?_⟩
    · rw [Nat.le_div_iff_mul_le hD]
      refine le_trans (Nat.mul_le_mul_right D (natDegree_prod_le _ _)) (le_trans ?_ ha)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      calc (p i ^ a i).natDegree * D ≤ a i * (p i).natDegree * D :=
            Nat.mul_le_mul_right D natDegree_pow_le
        _ = a i * ((p i).natDegree * D) := mul_assoc _ _ _
        _ ≤ a i * d i := Nat.mul_le_mul_left _ (deg i)
    · have e : (∏ i, g i ^ a i) x = ∏ i, g i x ^ a i := by simp
      rw [e, eval_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [eval_pow, ← val hx]
  | zero => exact ⟨0, by simp, fun x _ => by simp⟩
  | add f k _ _ hf hk =>
    obtain ⟨q, dq, eq⟩ := hf
    obtain ⟨s, ds, es⟩ := hk
    exact ⟨q + s, (natDegree_add_le _ _).trans (max_le dq ds), fun x hx => by
      rw [add_apply, eq x hx, es x hx, eval_add]⟩
  | smul c f _ hf =>
    obtain ⟨q, dq, eq⟩ := hf
    exact ⟨C c * q, (natDegree_C_mul_le _ _).trans dq, fun x hx => by
      rw [smul_apply, eq x hx, eval_mul, eval_C, smul_eq_mul]⟩

/-- A segment contains any number of points. -/
theorem segment_points (g : Fin r → C(K, ℝ)) {u v : Fin r → ℝ} (huv : u ≠ v)
    (seg : ∀ t ∈ segment ℝ u v, ∃ x : K, ∀ i, g i x = t i) (N : ℕ) :
    ∃ C : Finset K, C.card = N ∧ ∀ x ∈ C, ∃ s : ℝ, ∀ i, g i x = u i + s * (v i - u i) := by
  have ex (k : ℕ) : ∃ x : K, ∀ i, g i x = u i + (1/((k:ℝ)+1)) * (v i - u i) := by
    refine seg (fun i => u i + (1/((k:ℝ)+1)) * (v i - u i)) ?_
    rw [segment_eq_image']
    refine ⟨1/((k:ℝ)+1), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    · funext i
      simp
  choose x hx using ex
  obtain ⟨m, hm⟩ := Function.ne_iff.mp huv
  have inj : Function.Injective x := by
    intro j k e
    have h := hx j m
    rw [e, hx k m, add_right_inj] at h
    simpa using (mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hm)) h).symm
  refine ⟨(range N).image x, by rw [Finset.card_image_of_injective _ inj, card_range], ?_⟩
  intro y hy
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨_, hx k⟩

theorem inLine_subset {A : ℕ → Submodule ℝ C(K, ℝ)} {β : ℕ} {B C : Set K} (h : B ⊆ C)
    (line : inLine A β C) : inLine A β B := by
  obtain ⟨f, hf, k⟩ := line
  refine ⟨f, hf, fun n g hg => ?_⟩
  obtain ⟨q, dq, e⟩ := k n g hg
  exact ⟨q, dq, fun x hx => e x (h hx)⟩

variable [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] [MeasurableSingletonClass K]

/-- A segment along which only coordinates of the largest weight D change gives the
sizes D(2h−1) and 2Dh. -/
theorem free_segment (g : Fin r → C(K, ℝ)) (d : Fin r → ℕ) (D : ℕ)
    (pos : ∀ i, 1 ≤ d i) (max : ∀ i, d i ≤ D)
    (inj : ∀ x y : K, (∀ i, g i x = g i y) → x = y)
    (u v : Fin r → ℝ) (huv : u ≠ v) (fixed : ∀ i, d i < D → u i = v i)
    (seg : ∀ t ∈ segment ℝ u v, ∃ x : K, ∀ i, g i x = t i)
    (h : ℕ) (hh : 0 < h) (n : ℕ) :
    (tellsBounded (monomials g d) h n ↔ D * (2*h-1) ≤ n) ∧
    (tellsAny (monomials g d) h n ↔ 2*D*h ≤ n) := by
  obtain ⟨m, _⟩ := Function.ne_iff.mp huv
  have hD : 0 < D := lt_of_lt_of_le (pos m) (max m)
  have line (N : ℕ) : ∃ C : Finset K, C.card = N ∧ inLine (monomials g d) D C := by
    obtain ⟨C, hC, k⟩ := segment_points g huv seg N
    exact ⟨C, hC, inLine_subset (fun x hx => k x hx) (line_in_line g hD max huv fixed)⟩
  have hA := monomials_report g pos
  have sep := monomials_separate g max inj
  exact ⟨(bounded_sharp hA hD sep hh).mpr (line _) n, any_sharp hA hD sep hh (line _) n⟩

/-- In this case D is the least weight at which points are separated. -/
theorem least_separating (g : Fin r → C(K, ℝ)) (d : Fin r → ℕ) (D : ℕ)
    (pos : ∀ i, 1 ≤ d i) (max : ∀ i, d i ≤ D)
    (inj : ∀ x y : K, (∀ i, g i x = g i y) → x = y)
    (u v : Fin r → ℝ) (huv : u ≠ v) (fixed : ∀ i, d i < D → u i = v i)
    (seg : ∀ t ∈ segment ℝ u v, ∃ x : K, ∀ i, g i x = t i) :
    IsLeast {e | separates (monomials g d) e} D := by
  refine ⟨monomials_separate g max inj, fun e he => ?_⟩
  have := (free_segment g d D pos max inj u v huv fixed seg 1 one_pos e).1.mp
    (bounded_enough (monomials_report g pos) he (by omega))
  omega

/-- The same holds if the image of K has an interior point. -/
theorem free_interior (g : Fin r → C(K, ℝ)) (d : Fin r → ℕ) (D : ℕ)
    (pos : ∀ i, 1 ≤ d i) (max : ∀ i, d i ≤ D) (attained : ∃ i, d i = D)
    (inj : ∀ x y : K, (∀ i, g i x = g i y) → x = y)
    (inner : (interior (Set.range fun (x : K) (i : Fin r) => g i x)).Nonempty)
    (h : ℕ) (hh : 0 < h) (n : ℕ) :
    IsLeast {e | separates (monomials g d) e} D ∧
    (tellsBounded (monomials g d) h n ↔ D * (2*h-1) ≤ n) ∧
    (tellsAny (monomials g d) h n ↔ 2*D*h ≤ n) := by
  obtain ⟨p, hp⟩ := inner
  obtain ⟨m, hm⟩ := attained
  obtain ⟨ε, hε, ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  -- move from p by ε/2 in the direction of the coordinate m
  have eq (i : Fin r) (ne : i ≠ m) : p i = Function.update p m (p m + ε/2) i := by
    rw [Function.update_of_ne ne]
  have far : Function.update p m (p m + ε/2) ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    by_cases k : i = m
    · subst k
      rw [Function.update_self, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · rw [Function.update_of_ne k, dist_self]
      exact hε
  have ne : p ≠ Function.update p m (p m + ε/2) := fun e => by
    have := congrFun e m
    rw [Function.update_self] at this
    linarith
  have fixed (i : Fin r) (hi : d i < D) : p i = Function.update p m (p m + ε/2) i :=
    eq i fun k => by
      subst k
      omega
  have seg (t : Fin r → ℝ) (ht : t ∈ segment ℝ p (Function.update p m (p m + ε/2))) :
      ∃ x : K, ∀ i, g i x = t i := by
    obtain ⟨x, hx⟩ := ball ((convex_ball p ε).segment_subset (Metric.mem_ball_self hε) far ht)
    exact ⟨x, fun i => congrFun hx i⟩
  exact ⟨least_separating g d D pos max inj _ _ ne fixed seg,
    free_segment g d D pos max inj _ _ ne fixed seg h hh n⟩

end LostPrinciple
