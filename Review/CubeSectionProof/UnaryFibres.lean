module

public import Review.CubeSectionProof.FibrePowers

@[expose] public section
/-!
# Decomposing a nonempty unary fibre as a cube of free bits

A test involving a single residual bit either permits both choices or
forces it. Count by projecting the solutions onto the free positions.
-/
noncomputable section
namespace CubeSections.Unary
open Finset
open scoped Classical

variable {ι J : Type*} [DecidableEq ι] {s : Finset ι} {a : J → ι → ℝ} {b : J → ℝ}
  {x y : Finset ι} {i : ι} {j : J}

def Single (s : Finset ι) (a : J → ι → ℝ) :=
  ∀ j, #(support s (a j)) ≤ 1

def Allows (z u : ℝ) := bit z ∧ bit (z+u)

def free (s : Finset ι) (a : J → ι → ℝ) (b : J → ℝ) : Finset ι :=
  s.filter (fun i => ∀ j, a j i ≠ 0 → Allows (b j) (a j i))

def forced (s : Finset ι) (a : J → ι → ℝ) (b : J → ℝ) := s \ free s a b

omit [DecidableEq ι] in
lemma free_sub (s : Finset ι) (a : J → ι → ℝ) (b : J → ℝ) : free s a b ⊆ s :=
  filter_subset _ _

lemma forced_sub (s : Finset ι) (a : J → ι → ℝ) (b : J → ℝ) : forced s a b ⊆ s :=
  sdiff_subset

lemma forced_iff : i ∈ forced s a b ↔ i ∈ s ∧ ∃ j, a j i ≠ 0 ∧ ¬Allows (b j) (a j i) := by
  by_cases hi : i ∈ s <;> simp [forced,free,hi]

lemma count_free (s : Finset ι) (a : J → ι → ℝ) (b : J → ℝ) :
    #(free s a b) + #(forced s a b) = #s := by
  rw [add_comm]
  exact card_sdiff_add_card_eq_card (free_sub s a b)

variable (hu : Single s a)
include hu

lemma contribution (hi : i ∈ s) (h : a j i ≠ 0) (hx : x ⊆ s) :
    ∑ l ∈ x, a j l = if i ∈ x then a j i else 0 := by
  have hz (l) (hl : l ∈ x) (hne : l ≠ i) : a j l = 0 := by
    by_contra hn
    exact hne (card_le_one.mp (hu j) l (mem_support.mpr ⟨hx hl,hn⟩) i
      (mem_support.mpr ⟨hi,h⟩))
  by_cases him : i ∈ x
  · rw [ite_eq_left him]
    exact sum_eq_single_of_mem _ him hz
  rw [ite_eq_right him]
  exact sum_eq_zero fun l hl => hz l hl (fun e => him (e ▸ hl))

lemma possible (hi : i ∈ s) (h : a j i ≠ 0) (hx : (solutions s a b).Nonempty) :
    bit (b j) ∨ bit (b j + a j i) := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨hx,hb⟩ := mem_solutions.mp hx
  have ht := hb j
  rw [contribution hu hi h hx] at ht
  split at ht
  · exact .inr ht
  · exact .inl (by simpa using ht)

private lemma must_agree (hx : x ∈ solutions s a b) (hy : y ∈ solutions s a b)
    (hi : i ∉ free s a b) (h : i ∈ x) : i ∈ y := by
  obtain ⟨hx,px⟩ := mem_solutions.mp hx
  obtain ⟨hy,py⟩ := mem_solutions.mp hy
  by_contra hn
  apply hi
  refine mem_filter.mpr ⟨hx h,fun j hj => ?_⟩
  have h1 := py j
  have h2 := px j
  rw [contribution hu (hx h) hj hy,ite_eq_right hn,add_zero] at h1
  rw [contribution hu (hx h) hj hx,ite_eq_left h] at h2
  exact ⟨h1,h2⟩

private lemma modify (hy : y ∈ solutions s a b) (hx : x ⊆ s)
    (he : ∀ i ∉ free s a b, i ∈ x ↔ i ∈ y) : x ∈ solutions s a b := by
  obtain ⟨hy,py⟩ := mem_solutions.mp hy
  refine mem_solutions.mpr ⟨hx,fun j => ?_⟩
  have hb := py j
  by_cases hh : ∃ i ∈ s, a j i ≠ 0
  · obtain ⟨i,hi,h⟩ := hh
    rw [contribution hu hi h hx]
    by_cases hf : i ∈ free s a b
    · have hf := (mem_filter.mp hf).2 j h
      split
      · exact hf.2
      · simpa using hf.1
    simpa only [contribution hu hi h hy,he i hf] using hb
  push Not at hh
  rw [sum_eq_zero (fun i hi => hh i (hx hi))]
  rwa [sum_eq_zero (fun i hi => hh i (hy hi))] at hb

theorem size (h : (solutions s a b).Nonempty) :
    #(solutions s a b) = 2^#(free s a b) := by
  rw [← card_powerset]
  apply card_bij (fun x _ => x ∩ free s a b)
  · exact fun _ _ => mem_powerset.mpr inter_subset_right
  · intro x hx y hy he
    ext i
    by_cases hi : i ∈ free s a b
    · have hm : i ∈ x ∩ free s a b ↔ i ∈ y ∩ free s a b := by rw [he]
      simpa [hi] using hm
    exact ⟨must_agree hu hx hy hi,must_agree hu hy hx hi⟩
  · intro t ht
    obtain ⟨y,hy⟩ := h
    replace ht := mem_powerset.mp ht
    refine ⟨t ∪ (y \ free s a b),modify hu hy (union_subset
      (ht.trans (free_sub ..)) (sdiff_subset.trans (mem_solutions.mp hy).1)) ?_,?_⟩
    · intro i hi
      have hn : i ∉ t := fun h => hi (ht h)
      simp [hn,hi]
    · ext i
      by_cases hi : i ∈ free s a b
      · simp [hi]
      · have hn : i ∉ t := fun h => hi (ht h)
        simp [hi,hn]

end CubeSections.Unary
