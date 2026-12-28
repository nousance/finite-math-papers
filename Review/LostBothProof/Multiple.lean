module

public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Finiteness.Nilpotent
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Tactic

@[expose] public section

/-!
# The trace of a multiplication as a sum over the solutions with multiplicity
-/

noncomputable section
open Finset
open scoped Classical
namespace FiniteMath.LostFold

variable {r : ℕ}

abbrev CP (r : ℕ) := MvPolynomial (Fin r) ℂ

/-- Multiplication by the class of f. -/
def times (I : Ideal (CP r)) (f : CP r) : (CP r ⧸ I) →ₗ[ℂ] (CP r ⧸ I) :=
  LinearMap.mulLeft ℂ (Ideal.Quotient.mk I f)

/-- The part of the quotient ring on which every X i - x i is nilpotent. -/
def localPart (I : Ideal (CP r)) (x : Fin r → ℂ) : Submodule ℂ (CP r ⧸ I) :=
  ⨅ i, Module.End.maxGenEigenspace (LinearMap.mulLeft ℂ (Ideal.Quotient.mk I (MvPolynomial.X i))) (x i)

variable {I : Ideal (CP r)}

theorem scalar (a : ℂ) (q : CP r ⧸ I) : a • q = Ideal.Quotient.mk I (MvPolynomial.C a) * q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_mul, ← MvPolynomial.smul_eq_C_mul]; rfl

theorem times_comm (f g : CP r) : Commute (times I f) (times I g) :=
  LinearMap.ext fun q => by
    change Ideal.Quotient.mk I f * (Ideal.Quotient.mk I g * q) = Ideal.Quotient.mk I g * (Ideal.Quotient.mk I f * q)
    ring

theorem times_maps (f : CP r) (x : Fin r → ℂ) : Set.MapsTo (times I f) (localPart I x) (localPart I x) := by
  intro q hq
  simp only [localPart, SetLike.mem_coe, Submodule.mem_iInf] at hq ⊢
  exact fun i => Module.End.mapsTo_maxGenEigenspace_of_comm (times_comm (MvPolynomial.X i) f) (x i) (hq i)

def part (I : Ideal (CP r)) (x : Fin r → ℂ) (f : CP r) : Module.End ℂ (localPart I x) :=
  (times I f).restrict (times_maps f x)

theorem part_apply (x : Fin r → ℂ) (f : CP r) (q : localPart I x) :
    ((part I x f q : localPart I x) : CP r ⧸ I) = Ideal.Quotient.mk I f * q.1 := rfl

theorem part_comm (x : Fin r → ℂ) (f g : CP r) : Commute (part I x f) (part I x g) :=
  LinearMap.ext fun q => Subtype.ext (by
    change Ideal.Quotient.mk I f * (Ideal.Quotient.mk I g * q.1) = Ideal.Quotient.mk I g * (Ideal.Quotient.mk I f * q.1)
    ring)

theorem part_nilpotent [FiniteDimensional ℂ (CP r ⧸ I)] (x : Fin r → ℂ) (f : CP r) :
    IsNilpotent (part I x (f - MvPolynomial.C (MvPolynomial.eval x f))) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have : part I x (MvPolynomial.C a - MvPolynomial.C (MvPolynomial.eval x (MvPolynomial.C a))) = 0 :=
      LinearMap.ext fun q => Subtype.ext (by rw [part_apply]; simp)
    rw [this]; exact IsNilpotent.zero
  | add p q hp hq =>
    have : part I x (p + q - MvPolynomial.C (MvPolynomial.eval x (p + q))) =
        part I x (p - MvPolynomial.C (MvPolynomial.eval x p)) + part I x (q - MvPolynomial.C (MvPolynomial.eval x q)) :=
      LinearMap.ext fun v => Subtype.ext (by
        rw [LinearMap.add_apply, Submodule.coe_add, part_apply, part_apply, part_apply]
        simp only [map_add, map_sub]; ring)
    rw [this]
    exact (part_comm x _ _).isNilpotent_add hp hq
  | mul_X p i hp =>
    have hX : IsNilpotent (part I x (MvPolynomial.X i - MvPolynomial.C (x i))) := by
      rw [Module.End.isNilpotent_iff_of_finite]
      intro q
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp ((Submodule.mem_iInf _).mp q.2 i)
      refine ⟨k, Subtype.ext ?_⟩
      have e : ∀ k : ℕ, (((part I x (MvPolynomial.X i - MvPolynomial.C (x i)))^k) q : localPart I x).1 =
          ((LinearMap.mulLeft ℂ (Ideal.Quotient.mk I (MvPolynomial.X i)) - x i • (1 : Module.End ℂ (CP r ⧸ I)))^k) q.1 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih, part_apply]
          simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
            sub_mul, scalar]
      rw [e, hk]; rfl
    have : part I x (p * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval x (p * MvPolynomial.X i))) =
        part I x p * part I x (MvPolynomial.X i - MvPolynomial.C (x i)) +
          part I x (MvPolynomial.C (x i)) * part I x (p - MvPolynomial.C (MvPolynomial.eval x p)) :=
      LinearMap.ext fun v => Subtype.ext (by
        rw [LinearMap.add_apply, Submodule.coe_add, Module.End.mul_apply, Module.End.mul_apply, part_apply, part_apply,
          part_apply, part_apply, part_apply]
        simp only [map_mul, map_sub, MvPolynomial.eval_X]; ring)
    rw [this]
    refine Commute.isNilpotent_add ?_ ((part_comm x _ _).isNilpotent_mul_left hX)
      ((part_comm x _ _).isNilpotent_mul_left hp)
    exact ((part_comm x _ _).mul_left (part_comm x _ _)).mul_right ((part_comm x _ _).mul_left (part_comm x _ _))

theorem part_trace [FiniteDimensional ℂ (CP r ⧸ I)] (x : Fin r → ℂ) (f : CP r) :
    LinearMap.trace ℂ _ (part I x f) = (Module.finrank ℂ (localPart I x) : ℂ) * MvPolynomial.eval x f := by
  have : part I x f = part I x (f - MvPolynomial.C (MvPolynomial.eval x f)) +
      MvPolynomial.eval x f • (1 : Module.End ℂ (localPart I x)) := LinearMap.ext fun v => Subtype.ext (by
    rw [LinearMap.add_apply, Submodule.coe_add, part_apply, part_apply, LinearMap.smul_apply, Submodule.coe_smul,
      scalar, map_sub, sub_mul]
    change _ = _ - Ideal.Quotient.mk I (MvPolynomial.C (MvPolynomial.eval x f)) * v.1 +
      Ideal.Quotient.mk I (MvPolynomial.C (MvPolynomial.eval x f)) * v.1
    ring)
  rw [this, map_add, (LinearMap.isNilpotent_trace_of_isNilpotent (part_nilpotent x f)).eq_zero, zero_add,
    map_smul, LinearMap.trace_one, smul_eq_mul, mul_comm]

theorem part_zero [FiniteDimensional ℂ (CP r ⧸ I)] {x : Fin r → ℂ} (hx : localPart I x ≠ ⊥) {g : CP r}
    (hg : g ∈ I) : MvPolynomial.eval x g = 0 := by
  have : Nontrivial (localPart I x) := Submodule.nontrivial_iff_ne_bot.mpr hx
  have z := part_trace (I := I) x g
  have pz : part I x g = 0 := LinearMap.ext fun v => Subtype.ext (by
    rw [part_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hg]; simp)
  rw [pz, map_zero] at z
  exact (mul_eq_zero.mp z.symm).resolve_left (by exact_mod_cast Module.finrank_pos.ne')

theorem trace_solutions [FiniteDimensional ℂ (CP r ⧸ I)] (f : CP r) (S : Set (Fin r → ℂ))
    (hS : ∀ x, (∀ g ∈ I, MvPolynomial.eval x g = 0) → x ∈ S) :
    LinearMap.trace ℂ _ (times I f) =
      ∑ᶠ x ∈ S, (Module.finrank ℂ (localPart I x) : ℂ) * MvPolynomial.eval x f := by
  have comm : Pairwise fun i j : Fin r => Commute (LinearMap.mulLeft ℂ (Ideal.Quotient.mk I (MvPolynomial.X i)))
      (LinearMap.mulLeft ℂ (Ideal.Quotient.mk I (MvPolynomial.X j))) := fun i j _ =>
    times_comm (MvPolynomial.X i) (MvPolynomial.X j)
  have ind : iSupIndep (localPart I) := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo _
    fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (times_comm (MvPolynomial.X j) (MvPolynomial.X i)) φ
  have top : ⨆ x, localPart I x = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute _ comm
      fun i => Module.End.iSup_maxGenEigenspace_eq_top _
  have fin : {x | localPart I x ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep ind
  rw [LinearMap.trace_eq_sum_trace_restrict' (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind top)
    fin fun x => times_maps f x, finsum_mem_def, finsum_eq_sum_of_support_subset (s := fin.toFinset)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hx : localPart I x ≠ ⊥ := by simpa using hx
    rw [Set.indicator_of_mem (hS x fun g hg => part_zero hx hg)]
    exact part_trace x f
  · intro x hx
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro h
    apply hx
    rw [Set.indicator_apply]
    split_ifs
    · rw [h, finrank_bot]; simp
    · rfl

end FiniteMath.LostFold
