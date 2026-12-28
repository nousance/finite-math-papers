module

public import FiniteMath.FiniteLaw.JSSMultiplicityLabels
public import FiniteMath.FiniteLaw.JSSMultiplicityForcing

@[expose] public section

/-!
# The finite group of scalar symmetries of a finite law

A nonzero support letter determines a multiplier by its image. Thus the
set of law-preserving scalars is finite even when the ambient field is not.
The resulting finset is the alphabet of canonical proportional-block labels.
-/

noncomputable section
namespace JSS.Shannon.Counting
open Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]
    {w : ι → ℝ} {a : ι → F}

omit [Fintype ι] in
theorem multiplier_mul {s t : F} (hs : Multipliers.IsLawMultiplier w a s)
    (ht : Multipliers.IsLawMultiplier w a t) : Multipliers.IsLawMultiplier w a (s*t) := by
  obtain ⟨hs0, σ, hσw, hσa⟩ := hs
  obtain ⟨ht0, τ, hτw, hτa⟩ := ht
  refine ⟨mul_ne_zero hs0 ht0, τ.trans σ, ?_, ?_⟩
  · intro i
    exact (hσw (τ i)).trans (hτw i)
  · intro i
    change a (σ (τ i)) = s*t*a i
    rw [hσa, hτa, mul_assoc]

omit [Fintype ι] in
theorem multiplier_inv {t : F} (ht : Multipliers.IsLawMultiplier w a t) :
    Multipliers.IsLawMultiplier w a t⁻¹ := by
  obtain ⟨ht0, σ, hσw, hσa⟩ := ht
  refine ⟨inv_ne_zero ht0, σ.symm, ?_, ?_⟩
  · intro i
    simpa only [σ.apply_symm_apply] using (hσw (σ.symm i)).symm
  · intro i
    calc
      a (σ.symm i) = t⁻¹ * (t * a (σ.symm i)) := by
        rw [← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
      _ = t⁻¹ * a i := by rw [← hσa, σ.apply_symm_apply]

omit [Fintype ι] in
theorem multiplier_div {s t : F} (hs : Multipliers.IsLawMultiplier w a s)
    (ht : Multipliers.IsLawMultiplier w a t) : Multipliers.IsLawMultiplier w a (s/t) := by
  rw [div_eq_mul_inv]
  exact multiplier_mul hs (multiplier_inv ht)

theorem finite_multipliers (w : ι → ℝ) (a : ι → F) (hnz : ∃ i, a i ≠ 0) :
    {t | Multipliers.IsLawMultiplier w a t}.Finite := by
  obtain ⟨i₀, hi₀⟩ := hnz
  apply (Set.finite_range (fun i => a i / a i₀)).subset
  intro t ht
  obtain ⟨_, σ, _, hσ⟩ := ht
  exact ⟨σ i₀, (div_eq_iff hi₀).mpr (hσ i₀)⟩

/-- Exactly the scalar symmetries, with finite enumeration justified by a
nonzero support point. Its membership does not depend on the chosen witness. -/
def lawScalars (w : ι → ℝ) (a : ι → F) (hnz : ∃ i, a i ≠ 0) : Finset F :=
  (finite_multipliers w a hnz).toFinset

@[simp] theorem mem_lawScalars (hnz : ∃ i, a i ≠ 0) (t : F) :
    t ∈ lawScalars w a hnz ↔ Multipliers.IsLawMultiplier w a t := by
  simp [lawScalars]

theorem one_mem_lawScalars (hnz : ∃ i, a i ≠ 0) : 1 ∈ lawScalars w a hnz :=
  (mem_lawScalars hnz 1).mpr (Multiplicity.one_isLawMultiplier w a)

theorem lawScalar_ne_zero (hnz : ∃ i, a i ≠ 0) {t : F}
    (ht : t ∈ lawScalars w a hnz) : t ≠ 0 := ((mem_lawScalars hnz t).mp ht).1

theorem lawScalars_div_mem (hnz : ∃ i, a i ≠ 0) {s t : F}
    (hs : s ∈ lawScalars w a hnz) (ht : t ∈ lawScalars w a hnz) :
    s/t ∈ lawScalars w a hnz :=
  (mem_lawScalars hnz _).mpr (multiplier_div
    ((mem_lawScalars hnz s).mp hs) ((mem_lawScalars hnz t).mp ht))

end JSS.Shannon.Counting
