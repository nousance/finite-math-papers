module

public import Review.SymmGridProof.Pivot
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.FiniteType

@[expose] public section

/-! # Specialization of a finite pool to a number field -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

/-- A common denominator and a bound. -/
theorem common_denominator {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ (D B : ℕ), 0 < D ∧ ∀ i, ∃ z : ℤ, (D:ℚ) * f i = z ∧ |z| ≤ B := by
  have h : ∀ i, ∃ z : ℤ, ((∏ j, (f j).den : ℕ):ℚ) * f i = z := by
    intro i
    obtain ⟨m, hm⟩ := dvd_prod_of_mem (fun j => (f j).den) (mem_univ i)
    refine ⟨m * (f i).num, ?_⟩
    rw [hm]; push_cast
    have := Rat.den_mul_eq_num (f i)
    calc ((f i).den:ℚ) * m * f i = m * ((f i).den * f i) := by ring
      _ = _ := by rw [this]
  choose z hz using h
  refine ⟨∏ j, (f j).den, ∑ i, (z i).natAbs, prod_pos fun j _ => (f j).den_pos, fun i => ⟨z i, hz i, ?_⟩⟩
  have : (z i).natAbs ≤ ∑ i, (z i).natAbs := single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [Int.abs_eq_natAbs]; exact_mod_cast this

theorem specialize_core {F K : Type} [Field F] [Algebra ℚ F] [Field K] [Algebra ℚ K] [Module.Finite ℚ K] (Γ : Pool F)
    (e : ℤ) (hε : Γ.ε = e) (R : Subalgebra ℚ F) (φ : R →ₐ[ℚ] K) (v : Γ.Sym → R) (hv : ∀ x, (v x : F) = Γ.val x)
    (vinj : ∀ x y, φ (v x) = φ (v y) → x = y) :
    ∃ (l : ℕ) (b : Module.Basis (Fin l) ℚ K) (val' : Γ.Sym → K) (B : ℕ),
      Function.Injective val' ∧ val' Γ.zero = 0 ∧ (∀ x, val' (Γ.opp x) = (e:K) * val' x) ∧
      (∀ x, IntB B (reg b (val' x))) ∧
      ∀ (n : ℕ) (X : Fin n → Fin n → Γ.Sym), (∀ i j, X i j = Γ.opp (X j i)) →
        (Matrix.of fun i j => val' (X i j)).rank ≤ (entries Γ X).rank := by
  let b := Module.finBasis ℚ K
  obtain ⟨D, B, D0, hD⟩ := common_denominator (fun q : Γ.Sym × Fin _ × Fin _ => reg b (φ (v q.1)) q.2.1 q.2.2)
  have D0' : (D:ℚ) ≠ 0 := by exact_mod_cast D0.ne'
  let val' : Γ.Sym → K := fun x => (D:ℚ) • φ (v x)
  have hv0 : v Γ.zero = 0 := Subtype.ext ((hv _).trans Γ.val_zero)
  have hvo : ∀ x, val' (Γ.opp x) = (e : K) * val' x := by
    intro x
    have : v (Γ.opp x) = (e:R) * v x := Subtype.ext (by
      change ((v (Γ.opp x) : R) : F) = ((e:R):F) * (v x : F)
      rw [hv, hv, Γ.val_opp, hε]; simp)
    change (D:ℚ) • φ (v (Γ.opp x)) = _
    rw [this, map_mul, map_intCast, mul_smul_comm]
  have hinj : Function.Injective val' := fun x y h => vinj x y (smul_right_injective _ D0' h)
  refine ⟨_, b, val', B, hinj, ?_, hvo, ?_, ?_⟩
  · change (D:ℚ) • φ (v Γ.zero) = 0
    rw [hv0, map_zero, Algebra.smul_def, mul_zero]
  · intro x i j
    obtain ⟨z, h1, h2⟩ := hD (x, i, j)
    refine ⟨z, ?_, h2⟩
    rw [← h1]
    change reg b ((D:ℚ) • φ (v x)) i j = _
    rw [map_smul]; rfl
  · intro n X hX
    by_cases hz : ∀ i j, val' (X i j) = 0
    · have : (Matrix.of fun i j => val' (X i j)) = 0 := by ext i j; exact hz i j
      rw [this, Matrix.rank_zero]; exact Nat.zero_le _
    have ee : (e : K) * e = 1 := by
      push Not at hz
      obtain ⟨i, j, h⟩ := hz
      have h1 : val' (X i j) = (e : K) * ((e : K) * val' (X i j)) := by
        rw [← hvo, ← hvo, Γ.opp_opp]
      have h2 : ((e : K) * e - 1) * val' (X i j) = 0 := by linear_combination -h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right h)
    let Γ' : Pool K := ⟨Γ.Sym, Γ.fin, val', hinj, Γ.zero, by
      change (D:ℚ) • φ (v Γ.zero) = 0
      rw [hv0, map_zero, Algebra.smul_def, mul_zero], Γ.opp, e, ee, hvo⟩
    obtain ⟨I, c, hu, -⟩ := exists_pivot (Γ := Γ') X hX rfl
    set f := I.orderEmbOfFin c
    let A : Matrix (Fin (entries Γ' X).rank) (Fin (entries Γ' X).rank) R := Matrix.of fun i j => v (X (f i) (f j))
    have e1 : (entries Γ' X).submatrix f f = (algebraMap ℚ K D) • A.map φ := by
      ext i j
      change (D:ℚ) • φ (v (X (f i) (f j))) = algebraMap ℚ K D * φ (v (X (f i) (f j)))
      rw [Algebra.smul_def]
    have h1 : A.det ≠ 0 := by
      intro h
      have h2 := ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
      apply h2
      change ((entries Γ' X).submatrix f f).det = 0
      rw [e1, Matrix.det_smul]
      have : (A.map φ).det = φ A.det := (RingHom.map_det (φ : R →+* K) A).symm
      rw [this, h, map_zero, mul_zero]
    have h3 : ((entries Γ X).submatrix f f).det ≠ 0 := by
      have e2 : (entries Γ X).submatrix f f = A.map (R.val : R →+* F) := by
        ext i j; exact (hv _).symm
      have : ((entries Γ X).submatrix f f).det = ((A.det : R) : F) := by
        rw [e2]; exact (RingHom.map_det (R.val : R →+* F) A).symm
      rw [this]
      exact fun h => h1 (Subtype.ext h)
    have h4 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h3))
    rw [Fintype.card_fin] at h4
    change (entries Γ' X).rank ≤ _
    rw [← h4]; exact Matrix.rank_submatrix_le _ _ _

/-- A finite pool in a field of characteristic zero has a copy in a number field, in which the
ranks of all tables are at most the original ones. -/
theorem specialize {F : Type} [Field F] [Algebra ℚ F] (Γ : Pool F) (e : ℤ) (hε : Γ.ε = e) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (l : ℕ) (b : Module.Basis (Fin l) ℚ K) (val' : Γ.Sym → K) (B : ℕ),
      Function.Injective val' ∧ val' Γ.zero = 0 ∧ (∀ x, val' (Γ.opp x) = (e:K) * val' x) ∧
      (∀ x, IntB B (reg b (val' x))) ∧
      ∀ (n : ℕ) (X : Fin n → Fin n → Γ.Sym), (∀ i j, X i j = Γ.opp (X j i)) →
        (Matrix.of fun i j => val' (X i j)).rank ≤ (entries Γ X).rank := by
  let S : Set F := Set.range Γ.val ∪ Set.range fun q : Γ.Sym × Γ.Sym => (Γ.val q.1 - Γ.val q.2)⁻¹
  have fS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  let R : Subalgebra ℚ F := Algebra.adjoin ℚ S
  have fgR : Algebra.FiniteType ℚ R := (Subalgebra.fg_iff_finiteType R).1 (Subalgebra.fg_def.2 ⟨S, fS, rfl⟩)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  letI fK : Field (R ⧸ m) := Ideal.Quotient.field m
  have ftK : Algebra.FiniteType ℚ (R ⧸ m) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ m) (Ideal.Quotient.mkₐ_surjective ℚ m)
  have finK : Module.Finite ℚ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ m)
  let φ : R →ₐ[ℚ] (R ⧸ m) := Ideal.Quotient.mkₐ ℚ m
  let v : Γ.Sym → R := fun x => ⟨Γ.val x, Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)⟩
  have vinj : ∀ x y, φ (v x) = φ (v y) → x = y := by
    intro x y h
    by_contra hne
    have h1 : Γ.val x - Γ.val y ≠ 0 := sub_ne_zero.2 fun h => hne (Γ.inj h)
    let w : R := ⟨(Γ.val x - Γ.val y)⁻¹, Algebra.subset_adjoin (Or.inr ⟨(x, y), rfl⟩)⟩
    have h2 : (v x - v y) * w = 1 := Subtype.ext (mul_inv_cancel₀ h1)
    have h3 := congrArg φ h2
    rw [map_mul, map_sub, h, sub_self, zero_mul, map_one] at h3
    exact zero_ne_one h3
  exact ⟨R ⧸ m, fK, inferInstance, specialize_core Γ e hε R φ v (fun _ => rfl) vinj⟩

end FiniteMath.SymmGrid
