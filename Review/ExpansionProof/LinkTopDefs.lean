module

public import Review.ExpansionProof.PartitionSupport

@[expose] public section

/-! # Equality and its complement among spaces of maximal fair mass -/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset Expansion
open scoped Classical

/-- The fair maximizers whose lazy mass attains the bound of Paper 3. -/
def lazyTop (m k : ℕ) (p : ℝ) : Finset (Core.Space m) :=
  (Partition.family m k).filter (fun V => actual (1-2*p) p p V = (1-4*p+6*p^2)^k)

/-- The remaining fair maximizers, at the same ambient size and defect. -/
def lazyRest (m k : ℕ) (p : ℝ) : Finset (Core.Space m) :=
  (Partition.family m k).filter (fun V => actual (1-2*p) p p V ≠ (1-4*p+6*p^2)^k)

theorem lazyTop_subset (m k : ℕ) (p : ℝ) : lazyTop m k p ⊆ Partition.family m k :=
  filter_subset _ _

theorem lazyRest_subset (m k : ℕ) (p : ℝ) : lazyRest m k p ⊆ Partition.family m k :=
  filter_subset _ _

theorem card_lazyTop_add_lazyRest (m k : ℕ) (p : ℝ) :
    (lazyTop m k p).card + (lazyRest m k p).card = (Partition.family m k).card :=
  card_filter_add_card_filter_not _

end FiniteMath.Boundary.Links
end
