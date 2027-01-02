module

public import Review.ExpansionProof.LinkRankDefs

@[expose] public section

/-!
# Counting reduced five-row arrays by their column span

Five distinct columns up to sign give ten sign vectors in the span.
Consequently, any four-dimensional space containing such an array is
already its full column span. This makes the count over facets disjoint.
-/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Module Finset Expansion
open scoped Classical Matrix

variable {b : ℕ} {x : SignArray 5 b}

private theorem ten_le_of_distinct (hb : 5 ≤ b) (hx : types (signMatrix x)ᵀ = b) :
    10 ≤ (Core.accepted (Submodule.span ℝ (Set.range (signMatrix x).col))).card := by
  have h : 2 * types (signMatrix x)ᵀ ≤
      (Core.accepted (Submodule.span ℝ (Set.range (signMatrix x).col))).card :=
    twice_classes_le (fun i j => x j i : SignArray b 5) (by decide)
  rw [hx] at h
  omega

/-- Distinctness alone forces the columns to fill their containing facet. -/
theorem fits_facet_iff (hb : 5 ≤ b) (hx : types (signMatrix x)ᵀ = b)
    {V : Core.Space 5} (hv : V ∈ facets) :
    fits V (signMatrix x) ↔ Submodule.span ℝ (Set.range (signMatrix x).col) = V := by
  rw [fits_iff_le]
  refine ⟨fun h => Submodule.eq_of_le_of_finrank_le h ?_,fun he => he.le⟩
  rw [(mem_facets.mp hv).2.1]
  have hc := (ten_le_of_distinct hb hx).trans (Core.card_le _)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_of_lt_of_le (by decide : 2^3 < 10) hc)

/-- At rank four, a five-row array with all row and column types distinct
determines a facet whenever it has at least five columns. -/
theorem span_mem_facets (hb : 5 ≤ b) (hr : (signMatrix x).rank = 4)
    (ht : types (signMatrix x) = 5) (hx : types (signMatrix x)ᵀ = b) :
    Submodule.span ℝ (Set.range (signMatrix x).col) ∈ facets := by
  have hd := (Matrix.finrank_span_range_col (signMatrix x)).trans hr
  have hc := ten_le_of_distinct hb hx
  refine mem_facets.mpr ⟨Core.span_eq_of_strict ?_,hd,ht,hc⟩
  rw [hd]
  omega

/-- Each reduced five-row rank-four array contributes to exactly one facet. -/
theorem five_sum (b : ℕ) (hb : 5 ≤ b) :
    sector 5 b 4 5 b = ∑ V ∈ facets, distinctCount V b := by
  simp only [sector,count,distinctCount,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : (signMatrix x).rank = 4 ∧ types (signMatrix x) = 5 ∧ types (signMatrix x)ᵀ = b
  · rw [ite_eq_left h]
    obtain ⟨hr,ht,hx⟩ := h
    have hv := span_mem_facets hb hr ht hx
    rw [sum_eq_single_of_mem _ hv,ite_eq_left ⟨(fits_facet_iff hb hx hv).mpr rfl,hx⟩]
    intro W hw hne
    exact ite_eq_right fun h' => hne ((fits_facet_iff hb hx hw).mp h'.1).symm
  · rw [ite_eq_right h]
    symm
    refine sum_eq_zero fun V hv => ite_eq_right ?_
    rintro ⟨hf,hx⟩
    have he := (fits_facet_iff hb hx hv).mp hf
    obtain ⟨_,hd,ht,_⟩ := mem_facets.mp hv
    apply h
    rw [← Matrix.finrank_span_range_col,types,he]
    exact ⟨hd,ht,hx⟩

end FiniteMath.Boundary.Links.Fiber
end
