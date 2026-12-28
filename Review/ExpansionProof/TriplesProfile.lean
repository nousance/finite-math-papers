module

public import Review.ExpansionProof.SixthDefs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth.Triples

open Module Finset Function Core
open scoped Classical

variable {m k : ℕ}

/-! # Block profiles of signed copy systems at defect three

A coordinate is active precisely when its block is not a singleton.
Removing those singleton blocks preserves the defect and contributes
only factors of one to the incidence product.
-/

variable (C : SignedCopy m k)

theorem size_eq (j : Fin k) :
    C.size j = (univ.filter (fun i => C.block i = j)).card :=
  Fintype.card_subtype _

theorem size_pos (j : Fin k) : 0 < C.size j := by
  rw [size_eq]
  exact card_pos.mpr ⟨C.rep j, mem_filter.mpr ⟨mem_univ _, C.block_rep j⟩⟩

theorem active_iff (i : Fin m) :
    i ∈ active C.space ↔ 2 ≤ C.size (C.block i) := by
  rw [mem_active, size_eq, ← Nat.lt_iff_add_one_le, one_lt_card_iff]
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hi
    by_contra! h
    apply hi
    refine ⟨Pi.single (C.block i) (sign (C.orient i)), ?_⟩
    funext j
    by_cases he : C.block j = C.block i
    · have : j = i := h j i he rfl
      subst j
      simp
    · have hn : j ≠ i := ne_of_apply_ne C.block he
      simp [he, hn]
  · rintro ⟨a, b, ha, hb, hn⟩ ⟨x, hx⟩
    have hx' : sign (C.orient i) * x (C.block i) = 1 := by
      simpa only [SignedCopy.lift_apply, Pi.single_eq_same] using congrFun hx i
    have hu (j) (hj : C.block j = C.block i) : j = i := by
      by_contra hne
      have hz : x (C.block i) = 0 := by
        simpa [Pi.single_apply, hj, hne] using congrFun hx j
      simp [hz] at hx'
    exact hn ((hu a ha).trans (hu b hb).symm)

theorem full_iff : active C.space = univ ↔ ∀ j, 2 ≤ C.size j := by
  rw [eq_univ_iff_forall]
  constructor
  · intro h j
    simpa only [C.block_rep] using (active_iff C _).mp (h (C.rep j))
  · exact fun h i => (active_iff C i).mpr (h _)

def nonsingletons : Finset (Fin k) := univ.filter (fun j => 2 ≤ C.size j)

def profile : Multiset ℕ := (nonsingletons C).val.map C.size

theorem mem_nonsingletons (j : Fin k) :
    j ∈ nonsingletons C ↔ 2 ≤ C.size j := by simp [nonsingletons]

theorem size_of_singleton (j : Fin k) (hj : j ∉ nonsingletons C) : C.size j = 1 := by
  have := size_pos C j
  rw [mem_nonsingletons] at hj
  omega

theorem sum_size : ∑ j, C.size j = m := by
  simp only [size_eq, sum_card_fiberwise_eq_card_filter, mem_univ, filter_true,
    card_univ, Fintype.card_fin]

theorem card_active :
    (active C.space).card = ∑ j ∈ nonsingletons C, C.size j := by
  simp only [size_eq, sum_card_fiberwise_eq_card_filter]
  congr 1
  ext i
  simp only [active_iff, mem_filter, mem_univ, true_and, mem_nonsingletons]

theorem defect (hd : k + 3 = m) :
    ∑ j ∈ nonsingletons C, C.size j = (nonsingletons C).card + 3 := by
  have h := sum_add_sum_compl (nonsingletons C) C.size
  have hl := card_le_univ (nonsingletons C)
  rw [Fintype.card_fin] at hl
  have he : ∑ j ∈ (nonsingletons C)ᶜ, C.size j = (nonsingletons C)ᶜ.card * 1 :=
    sum_const_nat (fun j hj => size_of_singleton C j (mem_compl.mp hj))
  rw [he, card_compl, Fintype.card_fin, mul_one, sum_size] at h
  omega

theorem incidence (hd : k + 3 = m) :
    2 * predCount C.space + 1 = ∏ j ∈ nonsingletons C, (2 ^ C.size j - 1) := by
  rw [predCount_formula C hd]
  symm
  refine prod_subset (subset_univ _) (fun j _ hj => ?_)
  norm_num [size_of_singleton C j hj]

/-- The only possible block profiles, with the counts of active labels
and of incident closed planes. Changes of representatives and orientations
do not affect the three alternatives. -/
theorem classify (hd : k + 3 = m) :
    ((active C.space).card = 4 ∧ profile C = {4} ∧ predCount C.space = 7) ∨
    ((active C.space).card = 5 ∧ profile C = {3, 2} ∧ predCount C.space = 10) ∨
    ((active C.space).card = 6 ∧ profile C = {2, 2, 2} ∧ predCount C.space = 13) := by
  rw [card_active, defect C hd]
  let S := nonsingletons C
  have hs : ∑ j ∈ S, C.size j = S.card + 3 := defect C hd
  have hi : 2 * predCount C.space + 1 = ∏ j ∈ S, (2 ^ C.size j - 1) := incidence C hd
  have hl (j) (hj : j ∈ S) : 2 ≤ C.size j := (mem_nonsingletons C j).mp hj
  have hb := card_nsmul_le_sum S C.size 2 hl
  rw [smul_eq_mul, hs] at hb
  have hn : S.card ≠ 0 := by
    intro he
    rw [card_eq_zero.mp he, sum_empty, card_empty] at hs
    contradiction
  have hn' : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  unfold profile
  rw [show nonsingletons C = S from rfl]
  rcases hn' with h|h|h
  · left
    obtain ⟨x, hx⟩ := card_eq_one.mp h
    have hx4 : C.size x = 4 := by simpa [hx] using hs
    simp [hx, hx4] at hi ⊢
    omega
  · right; left
    obtain ⟨x, y, hxy, he⟩ := card_eq_two.mp h
    have hx := hl x (by simp [he])
    have hy := hl y (by simp [he])
    simp [he, hxy] at hs
    have hcases : C.size x = 3 ∧ C.size y = 2 ∨ C.size x = 2 ∧ C.size y = 3 := by omega
    rcases hcases with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · simp [he, hxy, hx', hy'] at hi ⊢
      omega
    · simp [he, hxy, hx', hy'] at hi ⊢
      exact ⟨Multiset.cons_swap _ _ 0, by omega⟩
  · right; right
    obtain ⟨x, y, z, hxy, hxz, hyz, he⟩ := card_eq_three.mp h
    have hx := hl x (by simp [he])
    have hy := hl y (by simp [he])
    have hz := hl z (by simp [he])
    simp [he, hxy, hxz, hyz] at hs
    have hx' : C.size x = 2 := by omega
    have hy' : C.size y = 2 := by omega
    have hz' : C.size z = 2 := by omega
    simp [he, hxy, hxz, hyz, hx', hy', hz'] at hi ⊢
    omega

end FiniteMath.Boundary.Expansion.Sixth.Triples
end
