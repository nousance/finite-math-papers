module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
# Sections of a binary cube by affine tests

Represent a binary vector by the subset of its nonzero positions.
Fixing the bits in a set of coordinates only changes the constant terms.
-/

noncomputable section
namespace CubeSections
open Finset
open scoped Classical

variable {ι J : Type*}

def bit (z : ℝ) : Prop := z = 0 ∨ z = 1

def accepts (a : J → ι → ℝ) (b : J → ℝ) (x : Finset ι) : Prop :=
  ∀ j, bit (b j + ∑ i ∈ x, a j i)

def solutions (s : Finset ι) (a : J → ι → ℝ) (b : J → ℝ) : Finset (Finset ι) :=
  s.powerset.filter (accepts a b)

def shift (a : J → ι → ℝ) (b : J → ℝ) (x : Finset ι) (j : J) : ℝ :=
  b j + ∑ i ∈ x, a j i

@[simp] theorem mem_solutions {s x : Finset ι} {a : J → ι → ℝ} {b : J → ℝ} :
    x ∈ solutions s a b ↔ x ⊆ s ∧ accepts a b x := by
  simp [solutions]

lemma accepts_union [DecidableEq ι] (a : J → ι → ℝ) (b : J → ℝ) {x y : Finset ι} (h : Disjoint x y) :
    accepts a b (x ∪ y) ↔ accepts a (shift a b x) y := by
  simp only [accepts, shift, sum_union h, add_assoc]

lemma solutions_le (s : Finset ι) (a : J → ι → ℝ) (b : J → ℝ) :
    #(solutions s a b) ≤ 2 ^ #s := by
  rw [← card_powerset]
  exact card_le_card (filter_subset _ _)

theorem split_count [DecidableEq ι] {s u : Finset ι} (hu : u ⊆ s) (a : J → ι → ℝ) (b : J → ℝ) :
    #(solutions s a b) =
      ∑ x ∈ u.powerset, #(solutions (s \ u) a (shift a b x)) := by
  rw [card_eq_sum_card_fiberwise (f := fun t => t ∩ u) (t := u.powerset)
    (s := solutions s a b) (by
      intro t _
      exact mem_powerset.mpr inter_subset_right)]
  refine sum_congr rfl fun x hx => ?_
  replace hx := mem_powerset.mp hx
  symm
  apply card_bij (fun y _ => x ∪ y)
  · intro y hy
    obtain ⟨hs, hp⟩ := mem_solutions.mp hy
    have hd : Disjoint x y := by
      exact disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hs hi')).2 (hx hi)
    apply mem_filter.mpr
    refine ⟨mem_solutions.mpr ⟨union_subset (hx.trans hu) (hs.trans sdiff_subset),
      (accepts_union a b hd).mpr hp⟩, ?_⟩
    ext i
    simp only [mem_inter, mem_union]
    exact ⟨fun h => h.1.resolve_right fun hi => (mem_sdiff.mp (hs hi)).2 h.2,
      fun hi => ⟨Or.inl hi, hx hi⟩⟩
  · intro y hy z hz heq
    have clean : ∀ w ∈ solutions (s \ u) a (shift a b x), (x ∪ w) \ u = w := by
      intro w hw
      have hs := (mem_solutions.mp hw).1
      ext i
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left (mt (@hx i) h.2),
        fun hi => ⟨Or.inr hi, (mem_sdiff.mp (hs hi)).2⟩⟩
    rw [← clean y hy, ← clean z hz, heq]
  · intro t ht
    obtain ⟨h, rfl⟩ := mem_filter.mp ht
    obtain ⟨hs, hp⟩ := mem_solutions.mp h
    have eq : t ∩ u ∪ t \ u = t := by
      ext i
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    refine ⟨t \ u, mem_solutions.mpr ⟨sdiff_subset_sdiff hs (Subset.refl _), ?_⟩, eq⟩
    have hd : Disjoint (t ∩ u) (t \ u) := by
      exact disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp hi').2 (mem_inter.mp hi).2
    rw [← accepts_union a b hd, eq]
    exact hp

end CubeSections
