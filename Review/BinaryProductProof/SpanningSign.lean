module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! # The sign of an alternating count of spanning sets

For finitely many vectors in a real space, count the subsets with full span, each with the
sign of its size. The result has the sign of the dimension. Deletion and contraction of one
vector give the proof. -/

noncomputable section
namespace SignProjection.Spanning

open Finset Module
open scoped Classical

variable {ι : Type} {W : Type} [AddCommGroup W] [Module ℝ W]

def spanOf (v : ι → W) (s : Finset ι) : Submodule ℝ W := Submodule.span ℝ (v '' s)

def alternating (v : ι → W) (s : Finset ι) : ℤ :=
  ∑ t ∈ s.powerset with spanOf v t = spanOf v s, (-1)^#t

theorem spanOf_mono (v : ι → W) {s t : Finset ι} (h : s ⊆ t) : spanOf v s ≤ spanOf v t :=
  Submodule.span_mono (Set.image_mono (coe_subset.mpr h))

theorem spanOf_insert (v : ι → W) (e : ι) (s : Finset ι) :
    spanOf v (insert e s) = Submodule.span ℝ {v e} ⊔ spanOf v s := by
  rw [spanOf, coe_insert, Set.image_insert_eq, Submodule.span_insert]; rfl

/-- The vectors modulo one of them. -/
def modulo (v : ι → W) (e : ι) : ι → W ⧸ Submodule.span ℝ {v e} :=
  fun i => Submodule.Quotient.mk (v i)

theorem spanOf_modulo (v : ι → W) (e : ι) (s : Finset ι) :
    spanOf (modulo v e) s = (spanOf v s).map (Submodule.span ℝ {v e}).mkQ := by
  rw [spanOf, spanOf, Submodule.map_span, ← Set.image_comp]; rfl

theorem spanOf_modulo_iff (v : ι → W) (e : ι) (s t : Finset ι) :
    spanOf (modulo v e) s = spanOf (modulo v e) t ↔
      spanOf v (insert e s) = spanOf v (insert e t) := by
  rw [spanOf_modulo, spanOf_modulo, spanOf_insert, spanOf_insert]
  constructor
  · intro h
    have := congrArg (Submodule.comap (Submodule.span ℝ {v e}).mkQ) h
    rwa [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ] at this
  · intro h
    have := congrArg (Submodule.map (Submodule.span ℝ {v e}).mkQ) h
    rwa [Submodule.map_sup, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, bot_sup_eq] at this

theorem sum_insert_powerset {e : ι} {s : Finset ι} (he : e ∉ s) (p : Finset ι → Prop)
    [DecidablePred p] :
    ∑ t ∈ (insert e s).powerset with p t, (-1 : ℤ)^#t =
      ∑ t ∈ s.powerset with p t, (-1 : ℤ)^#t - ∑ t ∈ s.powerset with p (insert e t), (-1 : ℤ)^#t := by
  have disj : Disjoint s.powerset (s.powerset.image (insert e)) := by
    refine disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨u, -, rfl⟩ := mem_image.mp ht'
    exact he (mem_powerset.mp ht (mem_insert_self e u))
  have inj : Set.InjOn (insert e) (s.powerset : Set (Finset ι)) := by
    intro t ht u hu h
    have nt : e ∉ t := fun h => he (mem_powerset.mp (mem_coe.mp ht) h)
    have nu : e ∉ u := fun h => he (mem_powerset.mp (mem_coe.mp hu) h)
    rw [← erase_insert nt, h, erase_insert nu]
  rw [sum_filter, powerset_insert, sum_union disj, sum_image inj, sum_filter, sum_filter, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have : e ∉ t := fun h => he (mem_powerset.mp ht h)
  rw [card_insert_of_notMem this, pow_succ]
  split <;> ring

theorem alternating_insert (v : ι → W) {e : ι} {s : Finset ι} (he : e ∉ s) :
    alternating v (insert e s) =
      (if spanOf v s = spanOf v (insert e s) then alternating v s else 0) -
        alternating (modulo v e) s := by
  rw [alternating, sum_insert_powerset he]
  congr 1
  · split
    · rename_i h
      rw [← h]; rfl
    · rename_i h
      rw [filter_eq_empty_iff.mpr, sum_empty]
      intro t ht e'
      exact h (le_antisymm (spanOf_mono v (subset_insert e s))
        (e' ▸ spanOf_mono v (mem_powerset.mp ht)))
  · rw [alternating]
    refine sum_congr (filter_congr fun t _ => ?_) fun _ _ => rfl
    exact (spanOf_modulo_iff v e t s).symm

/-- The sign theorem. -/
theorem alternating_sign (s : Finset ι) : ∀ {W : Type} [AddCommGroup W] [Module ℝ W] (v : ι → W),
    0 ≤ (-1 : ℤ)^finrank ℝ (spanOf v s) * alternating v s := by
  induction s using Finset.induction_on with
  | empty =>
    intro W _ _ v
    have e : spanOf v ∅ = ⊥ := by simp [spanOf]
    rw [alternating, e]
    simp [filter_singleton, e]
  | insert e s he ih =>
    intro W _ _ v
    have fin : ∀ t : Finset ι, FiniteDimensional ℝ (spanOf v t) := fun t =>
      FiniteDimensional.span_of_finite ℝ (t.finite_toSet.image v)
    by_cases zero : v e = 0
    · -- a zero vector pairs the subsets
      have same : ∀ t, spanOf v (insert e t) = spanOf v t := by
        intro t
        rw [spanOf_insert, zero, Submodule.span_zero_singleton, bot_sup_eq]
      have : alternating v (insert e s) = 0 := by
        rw [alternating, sum_insert_powerset he]
        simp only [same, sub_self]
      rw [this, mul_zero]
    · rw [alternating_insert v he]
      have quotient : finrank ℝ (spanOf (modulo v e) s) + 1 = finrank ℝ (spanOf v (insert e s)) := by
        let L := (Submodule.span ℝ {v e}).mkQ
        have im : spanOf (modulo v e) s = (spanOf v (insert e s)).map L := by
          rw [spanOf_modulo, spanOf_insert, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
        have sub : Submodule.span ℝ {v e} ≤ spanOf v (insert e s) := by
          rw [spanOf_insert]; exact le_sup_left
        have h := (L.domRestrict (spanOf v (insert e s))).finrank_range_add_finrank_ker
        rw [LinearMap.range_domRestrict, ← im] at h
        rw [← h]
        congr 1
        have k : LinearMap.ker (L.domRestrict (spanOf v (insert e s))) =
            (Submodule.span ℝ {v e}).comap (spanOf v (insert e s)).subtype := by
          rw [LinearMap.ker_domRestrict, Submodule.ker_mkQ]
        rw [k, (Submodule.comapSubtypeEquivOfLe sub).finrank_eq, finrank_span_singleton zero]
      have second := ih (modulo v e)
      rw [← quotient, pow_succ]
      split
      · rename_i h
        have first := ih v
        rw [h, ← quotient, pow_succ] at first
        linarith
      · linarith

end SignProjection.Spanning
