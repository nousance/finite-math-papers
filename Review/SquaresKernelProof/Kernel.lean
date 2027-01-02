module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

/-! # The kernel of an integer matrix modulo q -/

noncomputable section
namespace SquaresKr
open Finset
open scoped Classical

theorem index_rows {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (hM : M.det ≠ 0) :
    (Submodule.span ℤ (Set.range fun k => M k)).toAddSubgroup.index = M.det.natAbs := by
  have hli : LinearIndependent ℤ fun k => M k := Matrix.linearIndependent_rows_of_det_ne_zero hM
  set N := (Submodule.span ℤ (Set.range fun k => M k)).toAddSubgroup
  have hb := AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin d)) N (Module.Basis.span hli)
  rw [hb, Pi.basisFun_det_apply]
  congr 2
  ext k i
  exact congrFun (Module.Basis.coe_span_apply hli k) i

/-- The columns of U span a subgroup of index |det U|. -/
theorem index_cols {m : ℕ} (U : Matrix (Fin m) (Fin m) ℤ) (hU : U.det ≠ 0) :
    (U.mulVecLin.range.toAddSubgroup).index = U.det.natAbs := by
  have := index_rows U.transpose (by rwa [Matrix.det_transpose])
  rw [Matrix.det_transpose] at this
  rw [Matrix.range_mulVecLin]
  exact this

/-- The kernel modulo q has at most |det U| elements. -/
theorem kernel_card {m q : ℕ} [NeZero q] (U : Matrix (Fin m) (Fin m) ℤ) (hU : U.det ≠ 0) :
    #{x : Fin m → ZMod q | (U.map (Int.cast : ℤ → ZMod q)).mulVec x = 0} ≤ U.det.natAbs := by
  let H := U.mulVecLin.range.toAddSubgroup
  have hi : H.index = U.det.natAbs := index_cols U hU
  have : H.FiniteIndex := ⟨by rw [hi]; exact Int.natAbs_ne_zero.2 hU⟩
  have : Finite ((Fin m → ℤ) ⧸ H) := AddSubgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite ((Fin m → ℤ) ⧸ H)
  let lift : (Fin m → ZMod q) → Fin m → ℤ := fun x i => (x i).val
  have dv : ∀ x : Fin m → ZMod q, (U.map (Int.cast : ℤ → ZMod q)).mulVec x = 0 → ∃ y : Fin m → ℤ, U.mulVec (lift x) = (q : ℤ) • y := by
    intro x hx
    have : ∀ i, (q : ℤ) ∣ U.mulVec (lift x) i := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine Eq.trans ?_ (congrFun hx i)
      simp [Matrix.mulVec, dotProduct, lift]
    choose y hy using this
    exact ⟨y, funext hy⟩
  choose! y hy using dv
  have q0 : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  calc _ ≤ #(univ : Finset ((Fin m → ℤ) ⧸ H)) := by
        refine card_le_card_of_injOn (fun x => (QuotientAddGroup.mk (y x) : (Fin m → ℤ) ⧸ H)) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
        intro x hx x' hx' e
        have hx := (mem_filter.1 (mem_coe.1 hx)).2
        have hx' := (mem_filter.1 (mem_coe.1 hx')).2
        obtain ⟨w, hw⟩ := QuotientAddGroup.eq.1 e
        have hw : U.mulVec w = -y x + y x' := hw
        have key : U.mulVec (lift x' - lift x - (q : ℤ) • w) = 0 := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, hy x hx, hy x' hx', hw]
          rw [smul_add, smul_neg]; abel
        have z : lift x' - lift x - (q : ℤ) • w = 0 := by
          have : U.adjugate.mulVec (U.mulVec (lift x' - lift x - (q : ℤ) • w)) = 0 := by rw [key, Matrix.mulVec_zero]
          simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at this
          exact (smul_eq_zero.1 this).resolve_left hU
        funext i
        have := congrArg (Int.cast : ℤ → ZMod q) (congrFun z i)
        simp [lift] at this
        exact (sub_eq_zero.1 this).symm
    _ = H.index := by rw [card_univ, AddSubgroup.index, Nat.card_eq_fintype_card]
    _ = _ := hi

/-- The rank deficit modulo a prime. -/
theorem deficit {m P : ℕ} [Fact P.Prime] (U : Matrix (Fin m) (Fin m) ℤ) (hU : U.det ≠ 0) :
    ((m - (U.map (Int.cast : ℤ → ZMod P)).rank : ℕ) : ℝ) ≤ Real.log |(U.det : ℝ)| / Real.log P := by
  have hP : P.Prime := Fact.out
  let A := U.map (Int.cast : ℤ → ZMod P)
  have k := kernel_card (q := P) U hU
  have e := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at e
  have c : #{x : Fin m → ZMod P | A.mulVec x = 0} = P ^ Module.finrank (ZMod P) A.mulVecLin.ker := by
    have h := Module.card_eq_pow_finrank (K := ZMod P) (V := A.mulVecLin.ker)
    rw [ZMod.card] at h
    refine Eq.trans ?_ h
    rw [Fintype.card_subtype]
    congr 1; ext x; simp [LinearMap.mem_ker]
  have kr : (P : ℝ) ^ (m - A.rank) ≤ |(U.det : ℝ)| := by
    have : m - A.rank = Module.finrank (ZMod P) A.mulVecLin.ker := by omega
    rw [this]
    have h2 : P ^ Module.finrank (ZMod P) A.mulVecLin.ker ≤ U.det.natAbs := by rw [← c]; exact k
    have h3 : ((P ^ Module.finrank (ZMod P) A.mulVecLin.ker : ℕ) : ℝ) ≤ (U.det.natAbs : ℕ) := by exact_mod_cast h2
    have h4 : ((U.det.natAbs : ℕ) : ℝ) = |(U.det : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h4, Nat.cast_pow] at h3; exact h3
  have lP : 0 < Real.log P := Real.log_pos (by exact_mod_cast hP.one_lt)
  rw [le_div_iff₀ lP, ← Real.log_pow]
  exact Real.log_le_log (by have := hP.pos; positivity) kr

end SquaresKr
