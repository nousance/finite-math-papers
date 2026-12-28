module

public import Review.BinaryProductProof.PolytopeTable
public import Review.BinaryProductProof.FrontChain
public import Review.BinaryProductProof.FrontConfig

@[expose] public section

/-! # The functions of the facets of a two-level polytope

For each facet take the function on the vertices that is zero on the facet and one at the other
vertices. The nonnegative combinations of these functions are all nonnegative affine functions,
so they contain a triangle. The bounds on sets of zero-one functions with a triangle give the
bounds on the numbers of vertices and facets. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open SignProjection.Polytope
open scoped Classical NNReal

/-! ## Closing a set of functions -/

section Close
variable {m : ℕ} {X : Type}

/-- The functions, zero, and the differences from one. -/
def close (Ψ : Set (X → ℝ)) : Set (X → ℝ) := insert 0 Ψ ∪ (fun g => 1 - g) '' insert 0 Ψ

theorem subset_close (Ψ : Set (X → ℝ)) : Ψ ⊆ close Ψ := fun _ h => .inl (.inr h)

theorem close_config {Ψ : Set (X → ℝ)} [Finite X] (bin : ∀ g ∈ Ψ, ∀ x, g x = 0 ∨ g x = 1)
    (sep : ∀ x x', (∀ g ∈ Ψ, g x = g x') → x = x') (one : 1 ∈ Submodule.span ℝ Ψ)
    (rank : finrank ℝ (Submodule.span ℝ Ψ) = m+1) : Config m (close Ψ) where
  bin := by
    have bin' : ∀ g ∈ insert 0 Ψ, ∀ x, g x = 0 ∨ g x = 1 := by
      rintro g (rfl | h) x
      · exact .inl rfl
      · exact bin g h x
    rintro _ (h | ⟨g, h, rfl⟩) x
    · exact bin' _ h x
    · rcases bin' g h x with e | e <;> simp [e]
  compl := by
    rintro _ (h | ⟨g, h, rfl⟩)
    · exact .inr ⟨_, h, rfl⟩
    · exact .inl (by simpa using h)
  zero := .inl (.inl rfl)
  sep x x' h := sep x x' fun g hg => h g (subset_close Ψ hg)
  rank := by
    refine le_of_le_of_eq (Submodule.finrank_mono (Submodule.span_le.2 ?_)) rank
    have mem : insert 0 Ψ ⊆ (Submodule.span ℝ Ψ : Set (X → ℝ)) :=
      insert_subset (zero_mem _) Submodule.subset_span
    rintro _ (h | ⟨g, h, rfl⟩)
    · exact mem h
    · exact Submodule.sub_mem _ one (mem h)

theorem Flag.mono {Φ Ψ : Set (X → ℝ)} {φ : Fin m → X → ℝ} (f : Flag Φ φ) (h : Φ ⊆ Ψ) :
    Flag Ψ φ := ⟨fun i => h (f.1 i), f.2⟩
end Close

/-! ## The functions of the facets -/

variable {d : ℕ} {K : Set (Space d)}

/-- The properties of the functions of the facets. -/
structure Slack (K : Set (Space d)) (s : facets K → vertices K → ℝ) : Prop where
  bin : ∀ F x, s F x = 0 ∨ s F x = 1
  zero : ∀ F x, s F x = 0 ↔ x.val ∈ F.val
  low : ∀ F, ∃ x, s F x = 0
  high : ∀ F, ∃ x, s F x = 1
  inj : Function.Injective s
  conic : Conic (range s)
  one : 1 ∈ Submodule.span ℝ (range s)
  sep : ∀ x x', (∀ F, s F x = s F x') → x = x'
  rank : finrank ℝ (Submodule.span ℝ (range s)) = d+1
  parallel : ∀ F G, Parallel F.val G.val ↔ s F + s G = 1
  only : ∀ F, ∀ g ∈ Submodule.span ℝ (range s), (∀ x, s F x = 0 → g x = 0) → ∃ t : ℝ, g = t • s F

/-- The affine function with value `t` at `o` and direction `u`, on the vertices. -/
def affine (K : Set (Space d)) (o : Space d) : (ℝ × Space d) →ₗ[ℝ] (vertices K → ℝ) where
  toFun w x := w.1 + w.2 ⬝ᵥ (x.val - o)
  map_add' a b := funext fun x => by
    change a.1 + b.1 + (a.2 + b.2) ⬝ᵥ _ = (a.1 + _) + (b.1 + _)
    rw [add_dotProduct]; ring
  map_smul' r a := funext fun x => by
    change r * a.1 + (r • a.2) ⬝ᵥ _ = r * (a.1 + _)
    rw [smul_dotProduct, smul_eq_mul]; ring

theorem affine_apply (o : Space d) (t : ℝ) (u : Space d) (x : vertices K) :
    affine K o (t, u) x = t + u ⬝ᵥ (x.val - o) := rfl

theorem affine_injective (h : Body K) {o : Space d} (ho : o ∈ interior K) :
    Function.Injective (affine K o) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  obtain ⟨a, b⟩ := h.vanish ho (u := w.2) (t := w.1) fun x hx => congrFun hw ⟨x, hx⟩
  exact Prod.ext a b

/-- The function that is zero on the facet and one at the other vertices. -/
def slackOf (K : Set (Space d)) (F : facets K) (x : vertices K) : ℝ :=
  if x.val ∈ F.val then 0 else 1

theorem slack_all (h : TwoLevel K) (pos : 1 ≤ d) : Slack K (slackOf K) := by
  have : Finite (vertices K) := h.1.finite
  obtain ⟨o, ho⟩ := h.1.interior_nonempty
  have pick : ∀ F : facets K, ∃ y ∈ normals K o, Polytope.face K o y = F.val ∧ ∃ c < 1,
      (∀ x ∈ vertices K, y ⬝ᵥ (x - o) = 1 ∨ y ⬝ᵥ (x - o) = c) ∧
      ∃ x ∈ vertices K, y ⬝ᵥ (x - o) = c := fun F => by
    obtain ⟨y, hy, e⟩ := h.1.exists_normal ho F.property
    exact ⟨y, hy, e, h.level pos ho hy⟩
  choose y normal face c lt two att using pick
  have mem : ∀ F (x : vertices K), x.val ∈ F.val ↔ y F ⬝ᵥ (x.val - o) = 1 := fun F x => by
    rw [← face F]
    exact ⟨fun h => h.2, fun h => ⟨extremePoints_subset x.property, h⟩⟩
  have ne : ∀ F, 1 - c F ≠ 0 := fun F => (sub_pos.2 (lt F)).ne'
  have form : ∀ F, slackOf K F = (1 - c F)⁻¹ • affine K o (1, -y F) := fun F => by
    funext x
    rw [Pi.smul_apply, affine_apply, neg_dotProduct, smul_eq_mul, slackOf]
    split_ifs with hx
    · rw [(mem F x).1 hx]; ring
    · rw [(two F x x.property).resolve_left fun e => hx ((mem F x).2 e), ← sub_eq_add_neg,
        inv_mul_cancel₀ (ne F)]
  have form' : ∀ F, affine K o (1, -y F) = (1 - c F) • slackOf K F := fun F => by
    rw [form, smul_smul, mul_inv_cancel₀ (ne F), one_smul]
  have bin : ∀ F x, slackOf K F x = 0 ∨ slackOf K F x = 1 := fun F x => by
    unfold slackOf; split_ifs <;> simp
  have zero : ∀ F x, slackOf K F x = 0 ↔ x.val ∈ F.val := fun F x => by
    unfold slackOf; split_ifs with h <;> simp [h]
  have all : ∀ z ∈ normals K o, ∃ F, z = y F := fun z hz => by
    exact ⟨⟨_, h.1.facet pos hz⟩,
      h.1.face_injective hz (normal _) (face ⟨_, h.1.facet pos hz⟩).symm⟩
  -- points of the dual body give nonnegative combinations
  have dual : ∀ z ∈ Polytope.dual K o, affine K o (1, -z) ∈ cone (range (slackOf K)) := by
    have hull : convexHull ℝ (normals K o) = Polytope.dual K o := by
      have closed : IsClosed (convexHull ℝ (normals K o)) :=
        h.1.normals_finite.isClosed_convexHull ℝ
      rw [← closed.closure_eq]
      exact closure_convexHull_extremePoints (dual_compact ho) dual_convex
    rw [← hull]
    refine convexHull_min (t := {z | affine K o (1, -z) ∈ cone (range (slackOf K))}) ?_ ?_
    · intro z hz
      obtain ⟨F, rfl⟩ := all z hz
      change affine K o (1, -y F) ∈ cone (range (slackOf K))
      rw [form']
      have mF : slackOf K F ∈ cone (range (slackOf K)) := Submodule.subset_span (mem_range_self F)
      exact cone_smul mF (sub_pos.2 (lt F)).le
    · intro z hz w hw a b ha hb ab
      have : affine K o (1, -(a • z + b • w)) =
          a • affine K o (1, -z) + b • affine K o (1, -w) := by
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        refine Prod.ext ?_ ?_
        · simp [ab]
        · change -(a • z + b • w) = a • -z + b • -w
          rw [smul_neg, smul_neg, neg_add]
      change affine K o (1, -(a • z + b • w)) ∈ cone (range (slackOf K))
      rw [this]
      exact add_mem (cone_smul hz ha) (cone_smul hw hb)
  have one_eq : (1 : vertices K → ℝ) = affine K o (1, 0) := by
    funext x; rw [affine_apply, zero_dotProduct, add_zero]; rfl
  have oneC : (1 : vertices K → ℝ) ∈ cone (range (slackOf K)) := by
    have := dual 0 fun x _ => by simp
    rwa [neg_zero, ← one_eq] at this
  have one := cone_le_span oneC
  have span : Submodule.span ℝ (range (slackOf K)) = LinearMap.range (affine K o) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨F, rfl⟩
      rw [form]
      exact Submodule.smul_mem _ _ ⟨_, rfl⟩
    · have dir : ∀ u : Space d, affine K o (0, u) ∈ Submodule.span ℝ (range (slackOf K)) := by
        have : Submodule.span ℝ (normals K o) ≤ (Submodule.span ℝ (range (slackOf K))).comap
            ((affine K o).comp (LinearMap.inr ℝ ℝ (Space d))) := by
          refine Submodule.span_le.2 fun z hz => ?_
          obtain ⟨F, rfl⟩ := all z hz
          have e : affine K o (0, y F) = 1 - affine K o (1, -y F) := by
            rw [one_eq, ← map_sub]; congr 1; simp
          change affine K o (0, y F) ∈ Submodule.span ℝ (range (slackOf K))
          rw [e, form']
          exact Submodule.sub_mem _ one
            (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self F)))
        rw [h.1.normals_span ho] at this
        exact fun u => this (trivial : u ∈ (⊤ : Submodule ℝ (Space d)))
      rintro _ ⟨⟨t, u⟩, rfl⟩
      have : affine K o (t, u) = t • 1 + affine K o (0, u) := by
        rw [one_eq, ← map_smul, ← map_add]; congr 1; simp
      rw [this]
      exact add_mem (Submodule.smul_mem _ _ one) (dir u)
  refine ⟨bin, zero, fun F => ?_, fun F => ?_, ?_, ?_, one, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := tight_nonempty pos (h.1.tight_span (normal F))
    exact ⟨⟨x, hx⟩, (zero _ _).2 ((mem _ _).2 e)⟩
  · obtain ⟨x, hx, e⟩ := att F
    refine ⟨⟨x, hx⟩, (bin _ _).resolve_left fun h0 => ?_⟩
    have := (mem F ⟨x, hx⟩).1 ((zero _ _).1 h0)
    exact (lt F).ne (e.symm.trans this)
  · intro F G e
    have : y G = y F := eq_of_tight (h.1.tight_span (normal F)) fun x hx one => by
      have h0 := (zero F ⟨x, hx⟩).2 ((mem _ _).2 one)
      rw [e] at h0
      exact (mem _ _).1 ((zero _ _).1 h0)
    exact Subtype.ext (by rw [← face F, ← face G, this])
  · rw [conic_iff]
    intro f hf nonneg
    rw [span] at hf
    obtain ⟨⟨t, u⟩, rfl⟩ := hf
    have inside : ∀ x ∈ K, 0 ≤ t + u ⬝ᵥ (x - o) := by
      intro x hx
      have := (h.1.le_iff (-u) (t - u ⬝ᵥ o)).2 (fun x hx => by
        have := nonneg ⟨x, hx⟩
        rw [affine_apply, dotProduct_sub] at this
        rw [neg_dotProduct]; linarith) x hx
      rw [neg_dotProduct] at this
      rw [dotProduct_sub]; linarith
    have t0 : 0 ≤ t := by simpa using inside o (interior_subset ho)
    rcases t0.eq_or_lt with e | tp
    · -- a nonnegative function that vanishes at an interior point is zero
      have u0 : u = 0 := by
        obtain ⟨r, hr, hb⟩ := ball ho
        have np : 0 < ‖u‖ + 1 := by positivity
        have small : ‖(-(r / (‖u‖ + 1))) • u‖ ≤ r := by
          rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
            div_le_iff₀ np]
          nlinarith [norm_nonneg u]
        have := inside _ (hb _ small)
        rw [← e, zero_add, add_sub_cancel_left, dotProduct_smul, smul_eq_mul] at this
        have q : 0 < r / (‖u‖ + 1) := by positivity
        have sq : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
        exact dotProduct_self_eq_zero.1 (by nlinarith)
      rw [← e, u0, show ((0 : ℝ), (0 : Space d)) = 0 from rfl, map_zero]
      exact zero_mem _
    · have : affine K o (t, u) = t • affine K o (1, -(-(t⁻¹ • u))) := by
        rw [← map_smul]; congr 1
        refine Prod.ext ?_ ?_
        · simp
        · simp [smul_smul, mul_inv_cancel₀ tp.ne']
      rw [this]
      refine cone_smul (dual _ fun x hx => ?_) tp.le
      have := inside x hx
      rw [neg_dotProduct, smul_dotProduct, smul_eq_mul, neg_le_iff_add_nonneg, ← inv_mul_cancel₀ tp.ne',
        ← mul_add]
      exact mul_nonneg (inv_pos.2 tp).le this
  · intro x x' e
    refine Subtype.ext (sub_eq_zero.1 (zero_of_span (h.1.normals_span ho) ?_))
    intro z hz
    obtain ⟨F, rfl⟩ := all z hz
    have := e F
    rw [form, Pi.smul_apply, Pi.smul_apply, affine_apply, affine_apply, smul_eq_mul, smul_eq_mul,
      mul_right_inj' (inv_ne_zero (ne F)), neg_dotProduct, neg_dotProduct] at this
    rw [show x.val - x'.val = (x.val - o) - (x'.val - o) by abel, dotProduct_sub]
    linarith
  · rw [span, LinearMap.finrank_range_of_inj (affine_injective h.1 ho), finrank_prod, finrank_self,
      finrank_fin_fun, add_comm]
  · intro F G
    rw [← face F, ← face G, h.1.parallel_iff pos (normal F) (normal G)]
    constructor
    · intro m
      funext x
      have := h.mate_value pos ho (normal F) (normal G) m x.property
      rw [← mem G x, ne_eq, ← mem F x] at this
      simp only [Pi.add_apply, slackOf, this, Pi.one_apply]
      split_ifs <;> simp
    · intro e
      rw [form, form, ← map_smul, ← map_smul, ← map_add, one_eq] at e
      have e := congrArg Prod.snd (affine_injective h.1 ho e)
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_neg] at e
      refine ⟨-((1 - c G) * (1 - c F)⁻¹), ?_, ?_⟩
      · exact neg_lt_zero.2 (mul_pos (sub_pos.2 (lt G)) (inv_pos.2 (sub_pos.2 (lt F))))
      · have e' : (1 - c G)⁻¹ • y G = -((1 - c F)⁻¹ • y F) := by
          rw [← neg_eq_iff_eq_neg]; exact eq_of_sub_eq_zero (by rw [← e]; abel)
        rw [neg_smul, mul_smul, ← smul_neg, ← e', smul_smul, mul_inv_cancel₀ (ne G), one_smul]
  · intro F g hg vanish
    rw [span] at hg
    obtain ⟨⟨t, u⟩, rfl⟩ := hg
    have : u + t • y F = 0 := by
      refine zero_of_span (h.1.tight_span (normal F)) ?_
      rintro _ ⟨x, hx, e, rfl⟩
      have := vanish ⟨x, hx⟩ ((zero _ _).2 ((mem _ _).2 e))
      rw [affine_apply] at this
      rw [dotProduct_comm, add_dotProduct, smul_dotProduct, e, smul_eq_mul]
      linarith
    refine ⟨t * (1 - c F), ?_⟩
    rw [mul_smul, ← form', ← map_smul]
    congr 1
    refine Prod.ext ?_ ?_
    · simp
    · simpa using eq_neg_of_add_eq_zero_left this

/-- For each facet the function that is zero on it and one at the other vertices. -/
theorem slack (h : TwoLevel K) (pos : 1 ≤ d) [Fintype (vertices K)] :
    ∃ s : facets K → vertices K → ℝ, Function.Injective s ∧ (∀ F x, s F x = 0 ∨ s F x = 1) ∧
      (∀ F x, s F x = 0 ↔ x.val ∈ F.val) ∧ Conic (range s) ∧ 1 ∈ Submodule.span ℝ (range s) ∧
      (∀ x x', (∀ F, s F x = s F x') → x = x') ∧
      finrank ℝ (Submodule.span ℝ (range s)) = d+1 ∧
      (∀ F G, Parallel F.val G.val ↔ s F + s G = 1) ∧
      ∀ F, ∀ g ∈ Submodule.span ℝ (range s), (∀ x, s F x = 0 → g x = 0) → ∃ t : ℝ, g = t • s F :=
  have s := slack_all h pos
  ⟨_, s.inj, s.bin, s.zero, s.conic, s.one, s.sep, s.rank, s.parallel, s.only⟩

/-! ## The bounds -/

section Bounds
variable {s : facets K → vertices K → ℝ}

theorem Slack.bins (h : Slack K s) : ∀ g ∈ range s, ∀ x, g x = 0 ∨ g x = 1 := by
  rintro _ ⟨F, rfl⟩ x; exact h.bin F x

theorem Slack.seps (h : Slack K s) : ∀ x x', (∀ g ∈ range s, g x = g x') → x = x' :=
  fun x x' e => h.sep x x' fun F => e _ ⟨F, rfl⟩

theorem Slack.ne_zero (h : Slack K s) (F : facets K) : s F ≠ 0 := fun e => by
  obtain ⟨x, hx⟩ := h.high F
  simp [e] at hx

/-- The functions of the facets, on the vertices of one facet, have one dimension less. -/
theorem Slack.side [Fintype (vertices K)] (h : Slack K s) (pos : 1 ≤ d) (F : facets K) :
    Config (d-1) (close (trace (range s) {x | s F x = 0})) ∧
      ∃ φ : Fin (d-1) → {x | s F x = 0} → ℝ,
        Flag (close (trace (range s) {x | s F x = 0})) φ := by
  have bin : ∀ g ∈ trace (range s) {x | s F x = 0}, ∀ x, g x = 0 ∨ g x = 1 := by
    rintro _ ⟨g, hg, rfl⟩ x; exact h.bins g hg _
  have sep : ∀ x x', (∀ g ∈ trace (range s) {x | s F x = 0}, g x = g x') → x = x' :=
    fun x x' e => Subtype.ext (h.seps _ _ fun g hg => e _ ⟨g, hg, rfl⟩)
  have one : 1 ∈ Submodule.span ℝ (trace (range s) {x | s F x = 0}) := by
    rw [trace_span]; exact ⟨1, h.one, rfl⟩
  have rank : finrank ℝ (Submodule.span ℝ (trace (range s) {x | s F x = 0})) = d-1+1 := by
    have := trace_rank_eq (Submodule.subset_span (mem_range_self F)) (h.ne_zero F) (S := {x | s F x = 0})
      (fun x hx => hx) (h.only F)
    rw [h.rank] at this
    omega
  refine ⟨close_config bin sep one rank, ?_⟩
  obtain ⟨φ, f⟩ := (h.conic.restrict h.bins (mem_range_self F)).flag bin sep one rank
  exact ⟨φ, f.mono (subset_close _)⟩

/-- No two facets have the same vertices in common with `F`. -/
theorem Slack.side_injective (h : Slack K s) (F : facets K) :
    Function.Injective fun G => fun x : {x | s F x = 0} => s G x.val := by
  -- a difference of two functions that vanishes on `F` is a multiple of the function of `F`
  have key : ∀ G H : facets K, (∀ x, s F x = 0 → s G x = s H x) → s G ≠ s H →
      ∃ x, s G x = 0 ∧ s H x = 1 := by
    intro G H e ne
    by_contra no
    push Not at no
    have le : ∀ x, s G x = 0 → s H x = 0 := fun x hx => (h.bin H x).resolve_right (no x hx)
    obtain ⟨t, ht⟩ := h.only G _ (Submodule.subset_span (mem_range_self H)) le
    obtain ⟨x, hx⟩ := h.high H
    have a := congrFun ht x
    rw [hx, Pi.smul_apply, smul_eq_mul] at a
    rcases h.bin G x with b | b
    · rw [b, mul_zero] at a; exact one_ne_zero a
    · rw [b, mul_one] at a
      exact ne (by rw [ht, ← a, one_smul])
  intro G H e
  by_contra ne
  have ne : s G ≠ s H := fun h' => ne (h.inj h')
  have e : ∀ x, s F x = 0 → s G x = s H x := fun x hx => congrFun e ⟨x, hx⟩
  obtain ⟨x, x0, x1⟩ := key G H e ne
  obtain ⟨y, y0, y1⟩ := key H G (fun x hx => (e x hx).symm) ne.symm
  obtain ⟨t, ht⟩ := h.only F (s G - s H) (Submodule.sub_mem _ (Submodule.subset_span (mem_range_self G))
    (Submodule.subset_span (mem_range_self H))) fun x hx => sub_eq_zero.2 (e x hx)
  have a := congrFun ht x
  have b := congrFun ht y
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, x0, x1, y0, y1] at a b
  rcases h.bin F x with c | c <;> rcases h.bin F y with c' | c' <;> rw [c] at a <;> rw [c'] at b <;>
    linarith

/-- The number of vertices of a facet and half the number of facets lie below `F_(d-1)`. -/
theorem Slack.side_below [Fintype (vertices K)] (h : Slack K s) (pos : 1 ≤ d) (F : facets K) :
    ∃ b, (facets K).ncard ≤ 2*b ∧ Below (d-1) (Fintype.card {x | s F x = 0}, b) := by
  obtain ⟨c, φ, f⟩ := h.side pos F
  obtain ⟨b, hb, below⟩ := c.below f
  refine ⟨b, ?_, below⟩
  rw [← hb, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  have := c.finite.to_subtype
  refine Nat.card_le_card_of_injective (fun G => ⟨fun x => s G x.val,
    subset_close _ ⟨s G, ⟨G, rfl⟩, rfl⟩⟩) fun G H e => ?_
  exact h.side_injective F (congrArg Subtype.val e)

theorem Slack.finite [Finite (vertices K)] (h : Slack K s) : Finite (facets K) := by
  have fin : (range s).Finite := by
    refine (Set.Finite.pi (t := fun _ : vertices K => ({0, 1} : Set ℝ)) fun _ => toFinite _).subset ?_
    rintro _ ⟨F, rfl⟩ x _
    exact h.bin F x
  exact Set.finite_range_iff h.inj |>.1 fin

/-- Two parallel facets share out the vertices. -/
theorem Slack.parallel_card [Fintype (vertices K)] (h : Slack K s) {F G : facets K}
    (p : Parallel F.val G.val) : Fintype.card (vertices K) =
      Fintype.card {x | s F x = 0} + Fintype.card {x | s G x = 0} := by
  have e := (h.parallel F G).1 p
  have : Fintype.card {x | s G x = 0} = Fintype.card {x // ¬ s F x = 0} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    have := congrFun e x
    simp only [Pi.add_apply, Pi.one_apply] at this
    rcases h.bin F x with a | a <;> rcases h.bin G x with b | b <;> rw [a, b] at this <;>
      simp [a, b] <;> linarith
  rw [this]
  have := Fintype.card_subtype_compl fun x => s F x = 0
  have := Fintype.card_subtype_le fun x => s F x = 0
  change _ = Fintype.card {x // s F x = 0} + _
  omega

/-- If no two facets are parallel, there are twice as many functions as facets, and four more. -/
theorem Slack.whole_below [Fintype (vertices K)] (h : Slack K s)
    (none : ∀ F G : facets K, ¬ Parallel F.val G.val) :
    Below d (Fintype.card (vertices K), (facets K).ncard + 1) := by
  have c := close_config h.bins h.seps h.one h.rank
  obtain ⟨φ, f⟩ := h.conic.flag h.bins h.seps h.one h.rank
  obtain ⟨b, hb, below⟩ := c.below (f.mono (subset_close _))
  have : Finite (facets K) := h.finite
  have fin : (range s).Finite := finite_range s
  have z : (0 : vertices K → ℝ) ∉ range s := by
    rintro ⟨F, e⟩; exact h.ne_zero F e
  have card : (insert 0 (range s)).ncard = (facets K).ncard + 1 := by
    rw [ncard_insert_of_notMem z fin, ← image_univ, ncard_image_of_injective _ h.inj, ncard_univ,
      Nat.card_coe_set_eq]
  have disj : Disjoint (insert 0 (range s)) ((fun g => 1 - g) '' insert 0 (range s)) := by
    have one : ∀ F, s F ≠ 1 := fun F e => by
      obtain ⟨x, hx⟩ := h.low F
      simp [e] at hx
    rw [Set.disjoint_left]
    rintro g hg ⟨k, hk, e⟩
    have e : g + k = 1 := by rw [← e]; simp
    rcases hg with rfl | ⟨F, rfl⟩ <;> rcases hk with rfl | ⟨G, rfl⟩
    · obtain ⟨p, -⟩ := f.2
      have := congrFun e p
      simp at this
    · rw [zero_add] at e; exact one G e
    · rw [add_zero] at e; exact one F e
    · exact none F G ((h.parallel F G).2 e)
  have twice : (close (range s)).ncard = 2 * ((facets K).ncard + 1) := by
    have fin' := fin.insert 0
    rw [close, ncard_union_eq disj fin' (fin'.image _),
      ncard_image_of_injective _ sub_right_injective, card]
    ring
  have : b = (facets K).ncard + 1 := by omega
  rwa [this] at below
end Bounds

/-- The first sentence of Theorem D. -/
theorem polytope_below (h : TwoLevel K) (pos : 1 ≤ d) :
    ∃ a b, (a, b) ∈ front (d-1) ∧ (vertices K).ncard ≤ 2*a ∧ (facets K).ncard ≤ 2*b := by
  let _ : Fintype (vertices K) := h.1.finite.fintype
  have s := slack_all h pos
  have card : (vertices K).ncard = Fintype.card (vertices K) := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [card]
  by_cases par : ∃ F G : facets K, Parallel F.val G.val
  · -- one of two parallel facets has half of the vertices
    obtain ⟨F, G, p⟩ := par
    have sum := s.parallel_card p
    obtain ⟨H, hH⟩ : ∃ H : facets K,
        Fintype.card (vertices K) ≤ 2 * Fintype.card {x | slackOf K H x = 0} := by
      rcases le_total (Fintype.card {x | slackOf K F x = 0})
        (Fintype.card {x | slackOf K G x = 0}) with g | g
      · exact ⟨G, by omega⟩
      · exact ⟨F, by omega⟩
    obtain ⟨b, hb, ⟨a', b'⟩, mem, le⟩ := s.side_below pos H
    have l1 := le.1
    have l2 := le.2
    simp only at l1 l2
    exact ⟨a', b', mem, by omega, by omega⟩
  · push Not at par
    have below := s.whole_below par
    obtain ⟨d, rfl⟩ : ∃ e, d = e+1 := ⟨d-1, by omega⟩
    obtain ⟨a, b, mem, le⟩ := below.cases
    have a1 := (front_reach mem).swap.lower
    have b1 := (front_reach mem).lower
    refine ⟨a, b, mem, ?_, ?_⟩ <;> omega

end SignProjection.Front
