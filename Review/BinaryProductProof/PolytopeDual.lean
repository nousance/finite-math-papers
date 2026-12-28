module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # Facets of a polytope as extreme points of the dual body

The origin of the duality is an interior point `o`. Every facet is
`{x ∈ K | y ⬝ᵥ (x - o) = 1}` for exactly one extreme point `y` of the dual body.
The Krein–Milman theorem for that body shows that the facet normals span. -/

noncomputable section
namespace SignProjection.Polytope

open Set Module Filter Topology
open scoped Classical

abbrev Space (d : ℕ) := Fin d → ℝ

variable {d : ℕ} {K F : Set (Space d)} {o y z : Space d}

/-- The convex hull of finitely many points that affinely span the space. -/
def Body (K : Set (Space d)) : Prop :=
  (∃ S : Finset (Space d), K = convexHull ℝ (S : Set (Space d))) ∧ affineSpan ℝ K = ⊤

def vertices (K : Set (Space d)) : Set (Space d) := K.extremePoints ℝ

/-- A nonempty intersection with a supporting hyperplane, of dimension `d - 1`. -/
def Facet (K F : Set (Space d)) : Prop :=
  F.Nonempty ∧ (∃ (a : Space d) (b : ℝ), (∀ x ∈ K, a ⬝ᵥ x ≤ b) ∧ F = {x ∈ K | a ⬝ᵥ x = b}) ∧
    finrank ℝ (vectorSpan ℝ F) + 1 = d

def facets (K : Set (Space d)) : Set (Set (Space d)) := {F | Facet K F}

/-! ## Spanning sets and the dot product -/

/-- Every linear functional is a dot product. -/
theorem functional (f : Space d →ₗ[ℝ] ℝ) : ∃ a : Space d, ∀ x, a ⬝ᵥ x = f x := by
  refine ⟨fun i => f (Pi.single i 1), fun x => ?_⟩
  rw [dotProduct_comm]
  conv_rhs => rw [← Finset.univ_sum_single x]
  simp only [map_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (x i) : Space d) = x i • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul]

theorem span_top {N : Set (Space d)} (h : ∀ z, (∀ y ∈ N, y ⬝ᵥ z = 0) → z = 0) :
    Submodule.span ℝ N = ⊤ := by
  by_contra ne
  obtain ⟨f, hf, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne)
  obtain ⟨a, eval⟩ := functional f
  have zero := h a fun y hy => by
    rw [dotProduct_comm, eval]; exact le (Submodule.subset_span hy)
  apply hf
  ext x
  have := eval (Pi.single x 1)
  rw [zero, zero_dotProduct] at this
  simpa using this.symm

theorem zero_of_span {N : Set (Space d)} (h : Submodule.span ℝ N = ⊤)
    (hz : ∀ y ∈ N, y ⬝ᵥ z = 0) : z = 0 := by
  have all : ∀ x : Space d, x ⬝ᵥ z = 0 := by
    intro x
    have hx : x ∈ Submodule.span ℝ N := by rw [h]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact hz x hx
    | zero => exact zero_dotProduct z
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  exact dotProduct_self_eq_zero.1 (all z)

/-! ## Vertices -/

theorem Body.convex (h : Body K) : Convex ℝ K := by
  obtain ⟨⟨S, rfl⟩, _⟩ := h
  exact convex_convexHull _ _

theorem Body.compact (h : Body K) : IsCompact K := by
  obtain ⟨⟨S, rfl⟩, _⟩ := h
  exact S.finite_toSet.isCompact_convexHull ℝ

theorem Body.finite (h : Body K) : (vertices K).Finite := by
  obtain ⟨⟨S, rfl⟩, _⟩ := h
  exact S.finite_toSet.subset extremePoints_convexHull_subset

theorem Body.hull (h : Body K) : convexHull ℝ (vertices K) = K := by
  have : closure (convexHull ℝ (vertices K)) = K :=
    closure_convexHull_extremePoints h.compact h.convex
  rwa [(h.finite.isClosed_convexHull ℝ).closure_eq] at this

theorem Body.interior_nonempty (h : Body K) : (interior K).Nonempty :=
  h.convex.interior_nonempty_iff_affineSpan_eq_top.2 h.2

theorem Body.le_iff (h : Body K) (a : Space d) (b : ℝ) :
    (∀ x ∈ K, a ⬝ᵥ x ≤ b) ↔ ∀ x ∈ vertices K, a ⬝ᵥ x ≤ b := by
  refine ⟨fun H x hx => H x (extremePoints_subset hx), fun H => ?_⟩
  have cv : Convex ℝ {x : Space d | a ⬝ᵥ x ≤ b} :=
    convex_halfSpace_le ⟨fun x y => dotProduct_add a x y, fun c x => dotProduct_smul c a x⟩ b
  intro x hx
  rw [← h.hull] at hx
  exact convexHull_min (fun x hx => H x hx) cv hx

/-! ## The dual body -/

/-- The dual of `K` with respect to `o`. -/
def dual (K : Set (Space d)) (o : Space d) : Set (Space d) := {y | ∀ x ∈ K, y ⬝ᵥ (x - o) ≤ 1}

/-- The extreme points of the dual body. They are the normals of the facets. -/
def normals (K : Set (Space d)) (o : Space d) : Set (Space d) := (dual K o).extremePoints ℝ

theorem ball (ho : o ∈ interior K) : ∃ r : ℝ, 0 < r ∧ ∀ z : Space d, ‖z‖ ≤ r → o + z ∈ K := by
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 ho)
  exact ⟨r, hr, fun z hz => sub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)⟩

theorem dual_convex : Convex ℝ (dual K o) := by
  have : dual K o = ⋂ x ∈ K, {y | y ⬝ᵥ (x - o) ≤ 1} := by ext; simp [dual]
  rw [this]
  exact convex_iInter₂ fun x _ => convex_halfSpace_le
    ⟨fun a b => add_dotProduct a b _, fun c a => smul_dotProduct c a _⟩ 1

theorem dual_compact (ho : o ∈ interior K) : IsCompact (dual K o) := by
  obtain ⟨r, hr, hb⟩ := ball ho
  have closed : IsClosed (dual K o) := by
    have : dual K o = ⋂ x ∈ K, {y | y ⬝ᵥ (x - o) ≤ 1} := by ext; simp [dual]
    rw [this]
    refine isClosed_biInter fun x _ => isClosed_le ?_ continuous_const
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  refine isCompact_Icc.of_isClosed_subset closed
    (s := Icc (fun _ => -r⁻¹) (fun _ => r⁻¹)) fun y hy => ?_
  have coord : ∀ (i : Fin d) (c : ℝ), |c| = r → y i * c ≤ 1 := by
    intro i c hc
    have := hy (o + Pi.single i c) (hb _ (by rw [Pi.norm_single, Real.norm_eq_abs, hc]))
    simpa using this
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := coord i (-r) (by rw [abs_neg, abs_of_pos hr])
    change -r⁻¹ ≤ y i
    rw [neg_le, ← one_div, le_div_iff₀ hr]; linarith
  · have := coord i r (abs_of_pos hr)
    change y i ≤ r⁻¹
    rw [← one_div, le_div_iff₀ hr]; exact this

theorem Body.mem_dual (h : Body K) : y ∈ dual K o ↔ ∀ x ∈ vertices K, y ⬝ᵥ (x - o) ≤ 1 := by
  have := h.le_iff y (1 + y ⬝ᵥ o)
  simp only [dual, mem_ofPred_eq, dotProduct_sub, sub_le_iff_le_add]
  exact this

/-- The facet normals span the space. -/
theorem Body.normals_span (h : Body K) (ho : o ∈ interior K) :
    Submodule.span ℝ (normals K o) = ⊤ := by
  refine span_top fun z hz => ?_
  have flat : ∀ y ∈ dual K o, y ⬝ᵥ z = 0 := by
    intro y hy
    rw [← closure_convexHull_extremePoints (dual_compact ho) dual_convex] at hy
    have cv : Convex ℝ {y : Space d | y ⬝ᵥ z = 0} :=
      convex_hyperplane ⟨fun a b => add_dotProduct a b _, fun c a => smul_dotProduct c a _⟩ 0
    have cl : IsClosed {y : Space d | y ⬝ᵥ z = 0} := isClosed_eq
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const) continuous_const
    exact closure_minimal (convexHull_min (fun y hy => hz y hy) cv) cl hy
  have small : ∃ e : ℝ, 0 < e ∧ e • z ∈ dual K o := by
    have ev : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ x ∈ vertices K, (e • z) ⬝ᵥ (x - o) ≤ 1 := by
      rw [h.finite.eventually_all]
      intro x _
      have c : Tendsto (fun e : ℝ => (e • z) ⬝ᵥ (x - o)) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun e : ℝ => e * (z ⬝ᵥ (x - o)) := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simp only [zero_mul] at this
        simpa only [smul_dotProduct, smul_eq_mul] using this
      exact (c.eventually (gt_mem_nhds one_pos)).mono fun _ => le_of_lt
    obtain ⟨e, he, pos⟩ := (ev.and self_mem_nhdsWithin).exists
    exact ⟨e, pos, h.mem_dual.2 he⟩
  obtain ⟨e, pos, he⟩ := small
  have := flat _ he
  rw [smul_dotProduct, smul_eq_mul, mul_eq_zero] at this
  exact dotProduct_self_eq_zero.1 (this.resolve_left pos.ne')

/-- The vertices on which a normal takes the value one, seen from `o`. -/
def tight (K : Set (Space d)) (o y : Space d) : Set (Space d) :=
  {z | ∃ x ∈ vertices K, y ⬝ᵥ (x - o) = 1 ∧ z = x - o}

theorem Body.tight_span (h : Body K) (hy : y ∈ normals K o) :
    Submodule.span ℝ (tight K o y) = ⊤ := by
  refine span_top fun z hz => ?_
  have mem := h.mem_dual.1 hy.1
  have ev : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ x ∈ vertices K,
      (y + e • z) ⬝ᵥ (x - o) ≤ 1 ∧ (y - e • z) ⬝ᵥ (x - o) ≤ 1 := by
    rw [h.finite.eventually_all]
    intro x hx
    rcases (mem x hx).eq_or_lt with one | lt
    · have : z ⬝ᵥ (x - o) = 0 := by rw [dotProduct_comm]; exact hz _ ⟨x, hx, one, rfl⟩
      refine Eventually.of_forall fun e => ?_
      rw [add_dotProduct, sub_dotProduct, smul_dotProduct, this, one, smul_zero, add_zero, sub_zero]
      exact ⟨le_rfl, le_rfl⟩
    · have c1 : Tendsto (fun e : ℝ => (y + e • z) ⬝ᵥ (x - o)) (𝓝[>] 0) (𝓝 (y ⬝ᵥ (x - o))) := by
        have : Continuous fun e : ℝ => y ⬝ᵥ (x - o) + e * (z ⬝ᵥ (x - o)) := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simp only [zero_mul, add_zero] at this
        simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul] using this
      have c2 : Tendsto (fun e : ℝ => (y - e • z) ⬝ᵥ (x - o)) (𝓝[>] 0) (𝓝 (y ⬝ᵥ (x - o))) := by
        have : Continuous fun e : ℝ => y ⬝ᵥ (x - o) - e * (z ⬝ᵥ (x - o)) := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simp only [zero_mul, sub_zero] at this
        simpa only [sub_dotProduct, smul_dotProduct, smul_eq_mul] using this
      exact ((c1.eventually (gt_mem_nhds lt)).and (c2.eventually (gt_mem_nhds lt))).mono
        fun _ h => ⟨h.1.le, h.2.le⟩
  obtain ⟨e, he, pos⟩ := (ev.and self_mem_nhdsWithin).exists
  have zero := (dual_convex.mem_extremePoints_iff_forall_add_sub.1 hy).2 (e • z)
    (h.mem_dual.2 fun x hx => (he x hx).1) (h.mem_dual.2 fun x hx => (he x hx).2)
  exact (smul_eq_zero.1 zero).resolve_left (ne_of_gt pos)

theorem eq_of_tight (hs : Submodule.span ℝ (tight K o y) = ⊤)
    (h : ∀ x ∈ vertices K, y ⬝ᵥ (x - o) = 1 → z ⬝ᵥ (x - o) = 1) : z = y := by
  refine sub_eq_zero.1 (zero_of_span hs ?_)
  rintro _ ⟨x, hx, one, rfl⟩
  rw [dotProduct_sub, dotProduct_comm _ z, dotProduct_comm _ y, h x hx one, one, sub_self]

theorem Body.normals_finite (h : Body K) : (normals K o).Finite := by
  refine Finite.of_finite_image (f := fun y => {x ∈ vertices K | y ⬝ᵥ (x - o) = 1})
    (h.finite.finite_subsets.subset ?_) ?_
  · rintro _ ⟨y, _, rfl⟩; exact sep_subset _ _
  · intro y hy z _ eq
    refine (eq_of_tight (h.tight_span hy) fun x hx one => ?_).symm
    have : x ∈ {x ∈ vertices K | y ⬝ᵥ (x - o) = 1} := ⟨hx, one⟩
    rw [show {x ∈ vertices K | y ⬝ᵥ (x - o) = 1} = _ from eq] at this
    exact this.2

/-! ## Facets -/

def face (K : Set (Space d)) (o y : Space d) : Set (Space d) := {x ∈ K | y ⬝ᵥ (x - o) = 1}

def level (y : Space d) : Submodule ℝ (Space d) where
  carrier := {z | y ⬝ᵥ z = 0}
  zero_mem' := dotProduct_zero y
  add_mem' := fun {a b} ha hb => by
    change y ⬝ᵥ (a + b) = 0
    rw [dotProduct_add, show y ⬝ᵥ a = 0 from ha, show y ⬝ᵥ b = 0 from hb, add_zero]
  smul_mem' := fun c x hx => by
    change y ⬝ᵥ (c • x) = 0
    rw [dotProduct_smul, show y ⬝ᵥ x = 0 from hx, smul_zero]

theorem mem_level : z ∈ level y ↔ y ⬝ᵥ z = 0 := Iff.rfl

theorem level_rank (hy : y ≠ 0) : finrank ℝ (level y) + 1 = d := by
  let f : Space d →ₗ[ℝ] ℝ :=
    { toFun := fun z => y ⬝ᵥ z, map_add' := dotProduct_add y, map_smul' := fun c x => dotProduct_smul c y x }
  have ker : LinearMap.ker f = level y := by ext; rfl
  have surj : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun c => by
    have ne : y ⬝ᵥ y ≠ 0 := fun h => hy (dotProduct_self_eq_zero.1 h)
    exact ⟨(c / (y ⬝ᵥ y)) • y, by
      change y ⬝ᵥ _ = c
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ ne]⟩
  have := f.finrank_range_add_finrank_ker
  rw [ker, surj, finrank_top, finrank_self, finrank_fin_fun] at this
  omega

theorem vectorSpan_face (hs : Submodule.span ℝ (tight K o y) = ⊤) :
    vectorSpan ℝ (face K o y) = level y := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change y ⬝ᵥ (a - b) = 0
    rw [show a - b = (a - o) - (b - o) by abel, dotProduct_sub, ha.2, hb.2, sub_self]
  · intro z hz
    have key : ∀ w : Space d, ∀ x ∈ face K o y,
        w - (y ⬝ᵥ w) • (x - o) ∈ vectorSpan ℝ (face K o y) := by
      intro w x hx
      have hw : w ∈ Submodule.span ℝ (tight K o y) := by rw [hs]; trivial
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨v, hv, one, rfl⟩ := hw
        rw [one, one_smul, sub_sub_sub_cancel_right]
        exact vsub_mem_vectorSpan ℝ ⟨extremePoints_subset hv, one⟩ hx
      | zero => simp
      | add a b _ _ ha hb =>
        convert add_mem ha hb using 1
        rw [dotProduct_add, add_smul]; abel
      | smul c a _ ha =>
        convert Submodule.smul_mem _ c ha using 1
        rw [dotProduct_smul, smul_eq_mul, mul_smul, ← smul_sub]
    by_cases ne : (tight K o y).Nonempty
    · obtain ⟨_, x, hx, one, _⟩ := ne
      simpa [mem_level.1 hz] using key z x ⟨extremePoints_subset hx, one⟩
    · rw [not_nonempty_iff_eq_empty.1 ne, Submodule.span_empty] at hs
      have : z ∈ (⊤ : Submodule ℝ (Space d)) := trivial
      rw [← hs, Submodule.mem_bot] at this
      rw [this]; exact zero_mem _

theorem tight_nonempty (dp : 1 ≤ d) (hs : Submodule.span ℝ (tight K o y) = ⊤) :
    ∃ x ∈ vertices K, y ⬝ᵥ (x - o) = 1 := by
  by_contra none
  push Not at none
  have empty : tight K o y = ∅ := by
    ext z; constructor
    · rintro ⟨x, hx, one, _⟩; exact none x hx one
    · exact False.elim
  have fr : finrank ℝ (⊤ : Submodule ℝ (Space d)) = 0 := by
    rw [← hs, empty, Submodule.span_empty, finrank_bot]
  rw [finrank_top, finrank_fin_fun] at fr
  omega

theorem face_ext {a : Space d} {b : ℝ} : {x ∈ K | a ⬝ᵥ x = b + a ⬝ᵥ o} =
    {x ∈ K | a ⬝ᵥ (x - o) = b} := by
  ext x; simp only [mem_ofPred_eq, dotProduct_sub, sub_eq_iff_eq_add]

theorem Body.facet (h : Body K) (dp : 1 ≤ d) (hy : y ∈ normals K o) : Facet K (face K o y) := by
  have hs := h.tight_span hy
  obtain ⟨x, hx, one⟩ := tight_nonempty dp hs
  have ne : y ≠ 0 := by rintro rfl; simp at one
  refine ⟨⟨x, extremePoints_subset hx, one⟩, ⟨y, 1 + y ⬝ᵥ o, fun x hx => ?_, face_ext.symm⟩, ?_⟩
  · have := hy.1 x hx
    rw [dotProduct_sub] at this; linarith
  · rw [vectorSpan_face hs]; exact level_rank ne

/-- A functional that cuts out a facet is a positive multiple of a normal. -/
theorem Body.support (h : Body K) (ho : o ∈ interior K) {a : Space d} {b : ℝ}
    (le : ∀ x ∈ K, a ⬝ᵥ x ≤ b) (hF : Facet K {x ∈ K | a ⬝ᵥ x = b}) :
    0 < b - a ⬝ᵥ o ∧ (b - a ⬝ᵥ o)⁻¹ • a ∈ normals K o ∧
      face K o ((b - a ⬝ᵥ o)⁻¹ • a) = {x ∈ K | a ⬝ᵥ x = b} := by
  obtain ⟨⟨x₀, hx₀⟩, -, dim⟩ := hF
  obtain ⟨r, hr, hb⟩ := ball ho
  have ha : a ≠ 0 := by
    rintro rfl
    have b0 : b = 0 := by have := hx₀.2; simpa using this.symm
    have all : {x ∈ K | (0 : Space d) ⬝ᵥ x = b} = K := by ext; simp [b0]
    rw [all, ← direction_affineSpan, h.2, AffineSubspace.direction_top, finrank_top,
      finrank_fin_fun] at dim
    omega
  have oK : a ⬝ᵥ o < b := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    have hi : a i ≠ 0 := hi
    by_cases pos : 0 < a i
    · have := le _ (hb (Pi.single i r) (by rw [Pi.norm_single, Real.norm_of_nonneg hr.le]))
      rw [dotProduct_add, dotProduct_single] at this
      nlinarith [mul_pos pos hr]
    · have neg : a i < 0 := lt_of_le_of_ne (not_lt.1 pos) hi
      have := le _ (hb (Pi.single i (-r)) (by rw [Pi.norm_single, norm_neg, Real.norm_of_nonneg hr.le]))
      rw [dotProduct_add, dotProduct_single] at this
      nlinarith [mul_pos (neg_pos.2 neg) hr]
  set c := b - a ⬝ᵥ o with hc
  have cp : 0 < c := sub_pos.2 oK
  have val : ∀ x : Space d, (c⁻¹ • a) ⬝ᵥ (x - o) = c⁻¹ * (a ⬝ᵥ x - a ⬝ᵥ o) := fun x => by
    rw [smul_dotProduct, dotProduct_sub, smul_eq_mul]
  have one : ∀ x : Space d, (c⁻¹ • a) ⬝ᵥ (x - o) = 1 ↔ a ⬝ᵥ x = b := fun x => by
    rw [val, inv_mul_eq_one₀ cp.ne', hc, sub_left_inj, eq_comm]
  have eqF : face K o (c⁻¹ • a) = {x ∈ K | a ⬝ᵥ x = b} := by
    ext x; exact and_congr_right fun _ => one x
  have ne : c⁻¹ • a ≠ 0 := smul_ne_zero (inv_ne_zero cp.ne') ha
  have dirs : vectorSpan ℝ {x ∈ K | a ⬝ᵥ x = b} = level (c⁻¹ • a) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨p, hp, q, hq, rfl⟩
      change (c⁻¹ • a) ⬝ᵥ (p - q) = 0
      rw [smul_dotProduct, dotProduct_sub, hp.2, hq.2, sub_self, smul_zero]
    · exact Nat.add_right_cancel (dim.trans (level_rank ne).symm)
  refine ⟨cp, ⟨fun x hx => ?_, ?_⟩, eqF⟩
  · rw [val, inv_mul_le_one₀ cp]; linarith [le x hx]
  · intro p hp q hq seg
    obtain ⟨s, t, sp, tp, st, comb⟩ := seg
    have on : ∀ x ∈ {x ∈ K | a ⬝ᵥ x = b}, p ⬝ᵥ (x - o) = 1 := by
      intro x hx
      have e := (one x).2 hx.2
      rw [← comb, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at e
      nlinarith [hp x hx.1, hq x hx.1]
    have sub : p - c⁻¹ • a = 0 := by
      refine dotProduct_self_eq_zero.1 ?_
      have all : ∀ w : Space d, (p - c⁻¹ • a) ⬝ᵥ w = 0 := by
        intro w
        have mem : w - ((c⁻¹ • a) ⬝ᵥ w) • (x₀ - o) ∈ level (c⁻¹ • a) := by
          rw [mem_level, dotProduct_sub, dotProduct_smul, (one x₀).2 hx₀.2, smul_eq_mul, mul_one,
            sub_self]
        have flat : ∀ v ∈ vectorSpan ℝ {x ∈ K | a ⬝ᵥ x = b}, (p - c⁻¹ • a) ⬝ᵥ v = 0 := by
          intro v hv
          rw [vectorSpan_def] at hv
          induction hv using Submodule.span_induction with
          | mem v hv =>
            obtain ⟨u, hu, w, hw, rfl⟩ := hv
            change (p - c⁻¹ • a) ⬝ᵥ (u - w) = 0
            rw [show u - w = (u - o) - (w - o) by abel, dotProduct_sub, sub_dotProduct,
              sub_dotProduct, on u hu, on w hw, (one u).2 hu.2, (one w).2 hw.2]; ring
          | zero => exact dotProduct_zero _
          | add u w _ _ hu hw => rw [dotProduct_add, hu, hw, add_zero]
          | smul c u _ hu => rw [dotProduct_smul, hu, smul_zero]
        have z := flat _ (dirs ▸ mem)
        rw [dotProduct_sub, dotProduct_smul, sub_dotProduct p _ (x₀ - o), on x₀ hx₀,
          (one x₀).2 hx₀.2, sub_self, smul_zero, sub_zero] at z
        exact z
      exact all _
    exact sub_eq_zero.1 sub

theorem Body.exists_normal (h : Body K) (ho : o ∈ interior K) (hF : Facet K F) :
    ∃ y ∈ normals K o, face K o y = F := by
  obtain ⟨-, ⟨a, b, le, rfl⟩, -⟩ := id hF
  exact ⟨_, (h.support ho le hF).2⟩

theorem Body.face_injective (h : Body K) : InjOn (face K o) (normals K o) := by
  intro y hy z _ eq
  refine (eq_of_tight (h.tight_span hy) fun x hx one => ?_).symm
  have : x ∈ face K o y := ⟨extremePoints_subset hx, one⟩
  rw [eq] at this
  exact this.2

theorem Body.bij (h : Body K) (dp : 1 ≤ d) (ho : o ∈ interior K) :
    BijOn (face K o) (normals K o) (facets K) :=
  ⟨fun _ hy => h.facet dp hy, h.face_injective, fun _ hF => by
    obtain ⟨y, hy, e⟩ := h.exists_normal ho hF
    exact ⟨y, hy, e⟩⟩

end SignProjection.Polytope
