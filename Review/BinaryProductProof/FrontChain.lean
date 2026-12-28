module

public import Review.BinaryProductProof.FrontDefsLater
public import Review.BinaryProductProof.FrontConfigBasis

@[expose] public section

/-! # A triangle from the functions of the facets

Let every nonnegative function in the span of a set of zero-one functions be a combination of
these functions with nonnegative coefficients. This passes to the points where one of the
functions vanishes. If the zero set of this function is as large as possible, the dimension
drops by exactly one. So there is a triangle. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical NNReal

variable {m : ℕ} {X : Type}

/-! ## Combinations with nonnegative coefficients -/

/-- The combinations with nonnegative coefficients. -/
def cone (Ψ : Set (X → ℝ)) : Submodule ℝ≥0 (X → ℝ) := Submodule.span ℝ≥0 Ψ

theorem mem_cone {Ψ : Set (X → ℝ)} {f : X → ℝ} : f ∈ cone Ψ ↔
    ∃ c : (X → ℝ) →₀ ℝ, (∀ g, 0 ≤ c g) ∧ ↑c.support ⊆ Ψ ∧ f = c.sum fun g t => t • g := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_span_set.1 h
    refine ⟨c.mapRange (fun t : ℝ≥0 => (t : ℝ)) NNReal.coe_zero, fun g => ?_, ?_, ?_⟩
    · rw [Finsupp.mapRange_apply]; exact NNReal.coe_nonneg _
    · exact fun g hg => hc (Finsupp.support_mapRange hg)
    · exact (Finsupp.sum_mapRange_index (h := fun (g : X → ℝ) (t : ℝ) => t • g)
        fun g => zero_smul ℝ g).symm
  · rintro ⟨c, pos, hc, rfl⟩
    refine Submodule.sum_mem _ fun g hg => ?_
    exact Submodule.smul_mem _ (⟨c g, pos g⟩ : ℝ≥0) (Submodule.subset_span (hc hg))

theorem conic_iff {Ψ : Set (X → ℝ)} :
    Conic Ψ ↔ ∀ f ∈ Submodule.span ℝ Ψ, (∀ x, 0 ≤ f x) → f ∈ cone Ψ :=
  forall₃_congr fun _ _ _ => mem_cone.symm

theorem cone_smul {Ψ : Set (X → ℝ)} {f : X → ℝ} (h : f ∈ cone Ψ) {t : ℝ} (ht : 0 ≤ t) :
    t • f ∈ cone Ψ := Submodule.smul_mem _ (⟨t, ht⟩ : ℝ≥0) h

theorem cone_le_span {Ψ : Set (X → ℝ)} {f : X → ℝ} (h : f ∈ cone Ψ) :
    f ∈ Submodule.span ℝ Ψ := by
  induction h using Submodule.span_induction with
  | mem f h => exact Submodule.subset_span h
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul t f _ hf => exact Submodule.smul_mem _ (t : ℝ) hf

/-- A large multiple of `g` makes `f` nonnegative where `g` is one. -/
theorem dominate [Fintype X] {f g : X → ℝ} (bin : ∀ x, g x = 0 ∨ g x = 1)
    (h : ∀ x, g x = 0 → 0 ≤ f x) : ∃ M : ℝ, ∀ x, 0 ≤ (f + M • g) x := by
  refine ⟨∑ x, |f x|, fun x => ?_⟩
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases bin x with e | e
  · rw [e, mul_zero, add_zero]; exact h x e
  · have := Finset.single_le_sum (f := fun x => |f x|) (fun x _ => abs_nonneg _)
      (Finset.mem_univ x)
    have := neg_abs_le (f x)
    rw [e, mul_one]; linarith

section
variable [Fintype X]

theorem Conic.restrict {Ψ : Set (X → ℝ)} (h : Conic Ψ) (bin : ∀ g ∈ Ψ, ∀ x, g x = 0 ∨ g x = 1)
    {g : X → ℝ} (hg : g ∈ Ψ) : Conic (trace Ψ {x | g x = 0}) := by
  rw [conic_iff] at h ⊢
  intro f' hf' pos
  rw [trace_span] at hf'
  obtain ⟨f, hf, rfl⟩ := hf'
  obtain ⟨M, hM⟩ := dominate (f := f) (bin g hg) fun x hx => pos ⟨x, hx⟩
  have mem := h _ (add_mem hf (Submodule.smul_mem _ M (Submodule.subset_span hg))) hM
  let R : (X → ℝ) →ₗ[ℝ≥0] ({x | g x = 0} → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Subtype.val : {x | g x = 0} → X)).restrictScalars ℝ≥0
  have mem' : R (f + M • g) ∈ (Submodule.span ℝ≥0 Ψ).map R := Submodule.mem_map_of_mem mem
  rw [Submodule.map_span] at mem'
  have eq : R (f + M • g) = LinearMap.funLeft ℝ ℝ Subtype.val f := by
    funext x
    change f x.val + M * g x.val = f x.val
    rw [show g x.val = 0 from x.property, mul_zero, add_zero]
  rw [eq] at mem'
  exact mem'

/-- If only the multiples of `φ` vanish on a set, the rank drops by exactly one. -/
theorem trace_rank_eq {Φ : Set (X → ℝ)} {φ : X → ℝ} (h : φ ∈ Submodule.span ℝ Φ) (ne : φ ≠ 0)
    {S : Set X} (zero : ∀ x ∈ S, φ x = 0)
    (only : ∀ g ∈ Submodule.span ℝ Φ, (∀ x ∈ S, g x = 0) → ∃ t : ℝ, g = t • φ) :
    finrank ℝ (Submodule.span ℝ (trace Φ S)) + 1 = finrank ℝ (Submodule.span ℝ Φ) := by
  let V := Submodule.span ℝ Φ
  let R : V →ₗ[ℝ] (S → ℝ) := (LinearMap.funLeft ℝ ℝ (Subtype.val : S → X)).domRestrict V
  have range : LinearMap.range R = Submodule.span ℝ (trace Φ S) := by
    rw [trace_span, LinearMap.range_domRestrict]
  let v : V := ⟨φ, h⟩
  have v0 : v ≠ 0 := fun e => ne (congrArg Subtype.val e)
  have ker : LinearMap.ker R = Submodule.span ℝ {v} := by
    ext g
    rw [Submodule.mem_span_singleton, LinearMap.mem_ker]
    constructor
    · intro hg
      obtain ⟨t, e⟩ := only g.val g.property fun x hx => congrFun hg ⟨x, hx⟩
      exact ⟨t, Subtype.ext e.symm⟩
    · rintro ⟨t, rfl⟩
      funext x
      change t * φ x.val = 0
      rw [zero x.val x.property, mul_zero]
  have sum := LinearMap.finrank_range_add_finrank_ker R
  rw [range, ker, finrank_span_singleton v0] at sum
  exact sum

/-- If the zero set of `g` is as large as possible, only the multiples of `g` vanish on it. -/
theorem Conic.only {Ψ : Set (X → ℝ)} (h : Conic Ψ) (bin : ∀ g ∈ Ψ, ∀ x, g x = 0 ∨ g x = 1)
    {g : X → ℝ} (hg : g ∈ Ψ)
    (max : ∀ k ∈ Ψ, k ≠ 0 → {x | g x = 0} ⊆ {x | k x = 0} → {x | k x = 0} ⊆ {x | g x = 0})
    {f : X → ℝ} (hf : f ∈ Submodule.span ℝ Ψ) (zero : ∀ x, g x = 0 → f x = 0) :
    ∃ t : ℝ, f = t • g := by
  obtain ⟨M, hM⟩ := dominate (f := f) (bin g hg) fun x hx => (zero x hx).ge
  obtain ⟨c, pos, sub, eq⟩ :=
    h _ (add_mem hf (Submodule.smul_mem _ M (Submodule.subset_span hg))) hM
  have value : ∀ x, f x + M * g x = ∑ k ∈ c.support, c k * k x := fun x => by
    have := congrFun eq x
    simpa [Finsupp.sum, Finset.sum_apply] using this
  -- every function that occurs is zero or `g`
  have each : ∀ k ∈ c.support, k = 0 ∨ k = g := by
    intro k hk
    by_cases k0 : k = 0
    · exact .inl k0
    refine .inr ?_
    have sub1 : {x | g x = 0} ⊆ {x | k x = 0} := by
      intro x hx
      have hx : g x = 0 := hx
      have sum := value x
      rw [zero x hx, hx, mul_zero, add_zero] at sum
      have nonneg : ∀ k ∈ c.support, 0 ≤ c k * k x := fun k hk => by
        rcases bin k (sub hk) x with e | e <;> simp [e, pos k]
      have := (Finset.sum_eq_zero_iff_of_nonneg nonneg).1 sum.symm k hk
      exact (mul_eq_zero.1 this).resolve_left (Finsupp.mem_support_iff.1 hk)
    have sub2 := max k (sub hk) k0 sub1
    funext x
    rcases bin g hg x with e | e
    · rw [e]; exact sub1 e
    · rcases bin k (sub hk) x with e' | e'
      · exact absurd ((sub2 e' : g x = 0).symm.trans e) zero_ne_one
      · rw [e, e']
  have mem : f + M • g ∈ Submodule.span ℝ {g} := by
    rw [eq]
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
    rcases each k hk with rfl | rfl
    · exact zero_mem _
    · exact Submodule.mem_span_singleton_self _
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 mem
  refine ⟨t - M, ?_⟩
  rw [sub_smul, ht, add_sub_cancel_right]
end

/-- A triangle, one function for each dimension. -/
theorem Conic.flag [Fintype X] {Ψ : Set (X → ℝ)} (h : Conic Ψ)
    (bin : ∀ g ∈ Ψ, ∀ x, g x = 0 ∨ g x = 1)
    (sep : ∀ x x', (∀ g ∈ Ψ, g x = g x') → x = x') (one : 1 ∈ Submodule.span ℝ Ψ)
    (rank : finrank ℝ (Submodule.span ℝ Ψ) = m+1) : ∃ φ : Fin m → X → ℝ, Flag Ψ φ := by
  induction m generalizing X with
  | zero =>
    obtain ⟨p⟩ : Nonempty X := by
      by_contra no
      rw [not_nonempty_iff] at no
      have := Submodule.finrank_le (Submodule.span ℝ Ψ)
      rw [finrank_fintype_fun_eq_card, Fintype.card_eq_zero, rank] at this
      omega
    exact ⟨fun i => i.elim0, fun i => i.elim0, p, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    -- the function with the largest zero set
    have fin : Ψ.Finite := by
      refine (Set.Finite.pi (t := fun _ : X => ({0, 1} : Set ℝ)) fun _ => toFinite _).subset ?_
      intro g h x _
      exact bin g h x
    have some : (Ψ \ {0}).Nonempty := by
      by_contra no
      have sub : Ψ ⊆ {0} := by
        intro g hg
        by_contra g0
        exact no ⟨g, hg, g0⟩
      have : Submodule.span ℝ Ψ = ⊥ := Submodule.span_eq_bot.2 sub
      rw [this, finrank_bot] at rank
      omega
    obtain ⟨g, ⟨hg, g0⟩, max⟩ := (fin.subset (sdiff_subset (t := {0}))).exists_maximalFor
      (fun g : X → ℝ => {x | g x = 0}.ncard) _ some
    have only := fun f hf zero => h.only bin hg (fun k hk k0 sub => by
      have le := max ⟨hk, k0⟩ (ncard_le_ncard sub (toFinite _))
      exact (eq_of_subset_of_ncard_le sub le (toFinite _)).ge) (f := f) hf zero
    have g0 : g ≠ 0 := g0
    obtain ⟨q, hq⟩ : ∃ q, g q = 1 := by
      by_contra no
      push Not at no
      exact g0 (funext fun x => (bin g hg x).resolve_right (no x))
    have rank' := trace_rank_eq (Submodule.subset_span hg) g0 (S := {x | g x = 0})
      (fun x hx => hx) only
    obtain ⟨ψ, f⟩ := ih (h.restrict bin hg)
      (by rintro _ ⟨k, hk, rfl⟩ x; exact bin k hk _)
      (fun x x' e => Subtype.ext (sep _ _ fun k hk => e _ ⟨k, hk, rfl⟩))
      (by
        rw [trace_span]
        exact ⟨1, one, rfl⟩)
      (by omega)
    obtain ⟨φ, f', -⟩ := Flag.lift hg hq f
    exact ⟨_, f'⟩

end SignProjection.Front
