module

public import Review.ExpansionProof.LinkKerFamily
public import Review.ExpansionProof.LinkPair

@[expose] public section

/-!
# Sharp lazy return on the signed partition family

The extremal systems have precisely two active coordinates per defect.
The criterion is independent of the positive parameter in the sharp
comparison interval, and includes the zero-defect system.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Module Finset Expansion
open scoped Classical

variable {m k : ℕ} {V : Core.Space m} {p : ℝ}

/-- Equality is exactly maximal active support, with no reference to
a choice of representatives, orientations, or defining equations. -/
theorem lazy_equality_iff (hV : V ∈ Partition.family m k) (hp : 0 < p) (hp' : p ≤ 1/32) :
    actual (1-2*p) p p V = (1-4*p+6*p^2)^k ↔ (active V).card = 2*k := by
  obtain ⟨A,hA,hr⟩ := matrix_of_space V (Partition.family_iff.mp hV).1
  have h := real_equality_iff_support hp hp' A
    ((kernel_family_iff A).mp (by rw [hA,hr]; exact hV))
  rw [sign_mass_kernel,lazy_mass_kernel,← active_kernel,hA,hr,family_factor hV] at h
  exact eq_comm.trans h

/-- Every smaller active support gives a strict inequality. -/
theorem lazy_strict_iff (hV : V ∈ Partition.family m k) (hp : 0 < p) (hp' : p ≤ 1/32) :
    (1-4*p+6*p^2)^k < actual (1-2*p) p p V ↔ (active V).card < 2*k := by
  have h := lazy_lower hV hp.le hp'
  have hu := Partition.active_bound hV
  rw [lt_iff_le_and_ne,and_iff_right h,Ne,eq_comm,lazy_equality_iff hV hp hp']
  omega

end FiniteMath.Boundary.Links
end
