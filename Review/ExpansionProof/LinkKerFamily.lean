module

public import Review.ExpansionProof.LinkKerMatrix
public import Review.ExpansionProof.PartitionSupport

@[expose] public section

/-!
# Fair sign equality and signed copy systems

A codimension-k space attains the pivot bound exactly when it accepts
a fraction 2^(-k) of the sign cube. This identifies the matrix hypothesis
with membership in the intrinsic partition family for every k.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Module Finset Expansion
open scoped Classical

variable {m k : ℕ} {V : Core.Space m} {p : ℝ} {N : Type*}

theorem fair_max_iff (hd : finrank ℝ V + k = m) :
    fair V = (1/2 : ℝ)^k ↔ (Core.accepted V).card = 2 ^ finrank ℝ V := by
  have h : (1/2 : ℝ)^k * 2^m = 2^finrank ℝ V := by
    rw [← congrArg (fun n : ℕ => (2 : ℝ)^n) hd,pow_add,mul_left_comm,← mul_pow]
    norm_num
  rw [fair,div_eq_iff (by positivity),h]
  norm_cast

theorem family_fair (hV : V ∈ Partition.family m k) : fair V = (1/2 : ℝ)^k := by
  obtain ⟨hd,hc⟩ := Partition.family_iff.mp hV
  exact (fair_max_iff hd).mpr hc

theorem kernel_family_iff (A : Matrix N (Fin m) ℝ) :
    LinearMap.ker A.mulVecLin ∈ Partition.family m A.rank ↔
      Review.LazyWalk.realSignMass A 0 = (1/2 : ℝ)^A.rank := by
  rw [Partition.family_iff,sign_mass_kernel,fair_max_iff (rank_kernel A),
    and_iff_right (rank_kernel A)]

theorem family_factor (hV : V ∈ Partition.family m k) (z : ℝ) :
    (2*z)^k * fair V = z^k := by
  rw [family_fair hV,← mul_pow,show 2*z*(1/2) = z by ring]

/-- The sharp lower bound for the ternary mass of a signed copy system. -/
theorem lazy_lower (hV : V ∈ Partition.family m k) (hp : 0 ≤ p) (hp' : p ≤ 1/32) :
    (1-4*p+6*p^2)^k ≤ actual (1-2*p) p p V := by
  have h := intrinsic_comparison hp hp' V (Partition.family_iff.mp hV).1
  rwa [family_factor hV] at h

end FiniteMath.Boundary.Links
end
