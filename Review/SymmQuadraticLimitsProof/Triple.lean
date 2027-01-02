module

public import Review.SymmQuadraticLimitsProof.Count
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! # The opening triple: reduction modulo seven -/

noncomputable section
namespace FiniteMath.SymmQuadratic
open Module
open scoped Classical

variable {F : Type} [Field F]

theorem exists_rows {n m : ℕ} (A : Matrix (Fin n) (Fin m) F) :
    ∃ r : Fin A.rank → Fin n, (A.submatrix r id).rank = A.rank := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' F A.row
  have : Finite κ := hli.finite
  let := Fintype.ofFinite κ
  have hc : Fintype.card κ = A.rank := by
    rw [← Matrix.finrank_span_range_row, ← hsp, finrank_span_eq_card hli]
  let e : Fin A.rank ≃ κ := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨a ∘ e, ?_⟩
  have h2 : LinearIndependent F (A.submatrix (a ∘ e) id).row := hli.comp e e.injective
  have h3 := finrank_span_eq_card h2
  rw [Matrix.finrank_span_range_row, Fintype.card_fin] at h3
  exact h3

theorem exists_rows' {n m s : ℕ} (A : Matrix (Fin n) (Fin m) F) (h : A.rank = s) :
    ∃ r : Fin s → Fin n, (A.submatrix r id).rank = s := by
  subst h; exact exists_rows A

instance seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem exists_minor {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    ∃ r c : Fin A.rank → Fin n, (A.submatrix r c).det ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_rows A
  obtain ⟨c, hc⟩ := exists_rows' (A.submatrix r id).transpose
    ((Matrix.rank_transpose _).trans hr)
  refine ⟨r, c, fun h => ?_⟩
  have h1 : ((A.submatrix r id).transpose.submatrix c id) = (A.submatrix r c).transpose := rfl
  rw [h1, Matrix.rank_transpose] at hc
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hinj : Function.Injective (A.submatrix r c).mulVecLin := by
    have := LinearMap.finrank_range_add_finrank_ker (A.submatrix r c).mulVecLin
    rw [Matrix.finrank_range_mulVecLin, hc] at this
    simp only [finrank_fin_fun, Nat.add_eq_left] at this
    exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 this)
  exact hv (hinj (by simpa using h0))

/-- Rank does not increase under a ring homomorphism from a domain. -/
theorem rank_hom {R E : Type} [CommRing R] [Field E] (φ : R →+* E) (ψ : R →+* F)
    (hφ : Function.Injective φ) {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    (B.map ψ).rank ≤ (B.map φ).rank := by
  obtain ⟨r, c, h⟩ := exists_minor (B.map ψ)
  have h1 : (B.submatrix r c).det ≠ 0 := by
    intro h0
    apply h
    have := RingHom.map_det ψ (B.submatrix r c)
    rw [h0, map_zero] at this
    exact this.symm
  have h2 : ((B.map φ).submatrix r c).det ≠ 0 := by
    have := RingHom.map_det φ (B.submatrix r c)
    intro h0
    exact h1 (hφ (by rw [this, map_zero]; exact h0))
  have h3 := (B.map φ).rank_submatrix_le r c
  have h4 : ((B.map φ).submatrix r c).rank = (B.map ψ).rank := by
    have := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h2))
    simpa using this
  omega

/-- The third letter of the opening example. -/
def third : ℝ := (1 + 2*Real.sqrt 2)/4

theorem sqrt_eq (x y : ℤ) (h : (x:ℝ) + y * Real.sqrt 2 = 0) : x = 0 ∧ y = 0 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = ((2:ℤ):ℝ) := by
    rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have hinj := Zsqrtd.lift_injective (d := 2) ⟨Real.sqrt 2, hs⟩ (by
    intro n hn
    have h1 : n.natAbs * n.natAbs = 2 := by
      have := congrArg Int.natAbs hn; rw [Int.natAbs_mul] at this; omega
    have h2 : n.natAbs < 2 := by nlinarith
    interval_cases n.natAbs <;> omega)
  have h1 : Zsqrtd.lift ⟨Real.sqrt 2, hs⟩ (⟨x, y⟩ : ℤ√2) = Zsqrtd.lift ⟨Real.sqrt 2, hs⟩ 0 := by
    rw [map_zero, Zsqrtd.lift_apply_apply]; exact h
  have h2 := hinj h1
  exact ⟨congrArg Zsqrtd.re h2, congrArg Zsqrtd.im h2⟩

/-- The only primitive relation on the three letters. -/
theorem triple_relation (z₁ z₂ z₃ : ℤ) :
    (z₁ + z₂ + z₃ = 1 ∧ (z₁:ℝ) * 1 + z₂ * Real.sqrt 2 + z₃ * third = 0) ↔
      z₁ = -1 ∧ z₂ = -2 ∧ z₃ = 4 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ((4*z₁+z₃ : ℤ):ℝ) + ((4*z₂+2*z₃ : ℤ):ℝ) * Real.sqrt 2 = 0 := by
      unfold third at h2; push_cast; linarith
    have := sqrt_eq _ _ h3
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by norm_num, ?_⟩
    unfold third; push_cast; ring

theorem triple_bound {n : ℕ} (skew : Bool) (A : Matrix (Fin n) (Fin n) ℝ)
    (hd : ∀ i, A i i = 0)
    (hu : ∀ i j, i < j → A i j = 1 ∨ A i j = Real.sqrt 2 ∨ A i j = third)
    (hs : ∀ i j, A j i = if skew then -A i j else A i j) :
    n ≤ (A.rank + 2).choose 2 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = ((2:ℤ):ℝ) := by
    rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  let φ : ℤ√2 →+* ℝ := Zsqrtd.lift ⟨Real.sqrt 2, hsq⟩
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun a ha => ?_
    have := sqrt_eq a.re a.im (by simpa [φ, Zsqrtd.lift_apply_apply] using ha)
    exact Zsqrtd.ext this.1 this.2
  let ψ : ℤ√2 →+* ZMod 7 := Zsqrtd.lift ⟨4, by decide⟩
  have hφv : ∀ a : ℤ√2, φ a = a.re + a.im * Real.sqrt 2 := fun a => Zsqrtd.lift_apply_apply _ a
  have hψv : ∀ a : ℤ√2, ψ a = a.re + a.im * 4 := fun a => Zsqrtd.lift_apply_apply _ a
  let u : Fin n → Fin n → ℤ√2 := fun i j =>
    if A i j = 1 then ⟨4, 0⟩ else if A i j = Real.sqrt 2 then ⟨0, 4⟩ else ⟨1, 2⟩
  have hu1 : ∀ i j, i < j → φ (u i j) = 4 * A i j := by
    intro i j h
    simp only [u, hφv]
    split_ifs with h1 h2
    · rw [h1]; push_cast; ring
    · rw [h2]; push_cast; ring
    · rw [((hu i j h).resolve_left h1).resolve_left h2]; unfold third; push_cast; ring
  have hu2 : ∀ i j, ψ (u i j) = 4 ∨ ψ (u i j) = 2 := by
    intro i j
    simp only [u, hψv]
    split_ifs
    · left; decide
    · right; decide
    · right; decide
  let B : Matrix (Fin n) (Fin n) (ℤ√2) := Matrix.of fun i j =>
    if i < j then u i j else if j < i then (if skew then -u j i else u j i) else 0
  have hB : B.map φ = (4:ℝ) • A := by
    ext i j
    simp only [B, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_pos h, hu1 i j h]
    · rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), hd]; simp
    · rw [if_neg h.not_gt, if_pos h, hs j i]
      cases skew
      · simpa using hu1 j i h
      · simpa using hu1 j i h
  have hrank : (B.map φ).rank ≤ A.rank := by
    rw [hB, ← Matrix.one_mul A, ← Matrix.smul_mul]
    exact (Matrix.rank_mul_le_right _ _).trans (by rw [Matrix.one_mul])
  have h1 := letter_bound (K := ZMod 7) {4, 2} (by decide) (B.map ψ)
    (by intro i; simp [B])
    (by
      intro i j h
      simp only [B, Matrix.map_apply, Matrix.of_apply, if_pos h]
      rcases hu2 i j with h | h <;> simp [h])
  have hc : ({4, 2} : Finset (ZMod 7)).card = 2 := by decide
  rw [hc] at h1
  exact h1.trans (Nat.choose_le_choose _ (Nat.add_le_add_right
    ((rank_hom φ ψ hφ B).trans hrank) _))

end FiniteMath.SymmQuadratic
