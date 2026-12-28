module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Linear forms in general position for a finite group
-/

noncomputable section
open Finset
open scoped Classical Matrix
namespace FiniteMath.LostFold

variable {r : ℕ}

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

/-- Some invertible matrix sends x to (1, ..., 1) and has a row that is not zero at v. -/
theorem adapted {x v : Fin r → ℝ} (hx : x ≠ 0) (hv : v ≠ 0) (i : Fin r) :
    ∃ m : Mat r, m.det ≠ 0 ∧ m *ᵥ x = 1 ∧ (m *ᵥ v) i ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  have ha : x a ≠ 0 := ha
  let m₀ : Mat r := Matrix.of fun b c => (if b = c then 1 else 0) + if c = a then (1 - x b) / x a else 0
  have e₀ (y : Fin r → ℝ) (b : Fin r) : (m₀ *ᵥ y) b = y b + (1 - x b) / x a * y a := by
    simp [m₀, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  have i₀ (y : Fin r → ℝ) (h : m₀ *ᵥ y = 0) : y = 0 := by
    have ya : y a = 0 := by
      have := congrFun h a
      rw [e₀] at this
      have e : y a + (1 - x a) / x a * y a = y a / x a := by field_simp; ring
      rw [e] at this
      exact (div_eq_zero_iff.mp this).resolve_right ha
    funext b
    have := congrFun h b
    rw [e₀, ya] at this
    simpa using this
  have d₀ : m₀.det ≠ 0 := fun h => by
    obtain ⟨y, y0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    exact y0 (i₀ y hy)
  have x₀ : m₀ *ᵥ x = 1 := funext fun b => by rw [e₀, div_mul_cancel₀ _ ha]; simp
  by_cases wi : (m₀ *ᵥ v) i = 0
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp fun h => hv (i₀ v h)
    have hk : (m₀ *ᵥ v) k ≠ 0 := hk
    have ki : i ≠ k := fun h => hk (h ▸ wi)
    let T : Mat r := Matrix.of fun b c => (if b = c then 1 else 0) +
      if b = i then (1/2 : ℝ) * ((if c = k then 1 else 0) - if c = i then 1 else 0) else 0
    have eT (y : Fin r → ℝ) (b : Fin r) :
        (T *ᵥ y) b = y b + if b = i then (1/2:ℝ) * (y k - y i) else 0 := by
      by_cases c : b = i
      · simp [T, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, c, mul_assoc,
          ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
      · simp [T, Matrix.mulVec, dotProduct, c]
    have dT : T.det ≠ 0 := fun h => by
      obtain ⟨y, y0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
      refine y0 (funext fun b => ?_)
      have o (b) (c : b ≠ i) : y b = 0 := by
        have := congrFun hy b
        rw [eT, if_neg c] at this
        simpa using this
      by_cases c : b = i
      · subst c
        have := congrFun hy b
        rw [eT, if_pos rfl, o k ki.symm] at this
        simp only [Pi.zero_apply] at this ⊢
        linarith
      · exact o b c
    refine ⟨T * m₀, by rw [Matrix.det_mul]; exact mul_ne_zero dT d₀, ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec, x₀]
      funext b
      rw [eT]; simp
    · rw [← Matrix.mulVec_mulVec, eT, if_pos rfl, wi]
      simpa using hk
  · exact ⟨m₀, d₀, x₀, wi⟩

variable {k : ℕ}

/-- Row i of l times the matrix number σ i. -/
def turn {R : Type*} [CommRing R] (N : Fin k → Matrix (Fin r) (Fin r) R)
    (l : Matrix (Fin r) (Fin r) R) (σ : Fin r → Fin k) : Matrix (Fin r) (Fin r) R :=
  fun i => l i ᵥ* N (σ i)

theorem turn_exists (N : Fin k → Mat r) (inv : ∀ j, IsUnit (N j).det) (σ : Fin r → Fin k)
    (m : Mat r) : turn N (fun i => m i ᵥ* (N (σ i))⁻¹) σ = m := by
  funext i
  simp only [turn]
  rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (inv _), Matrix.vecMul_one]

/-- The turned matrix with indeterminate entries. -/
def turnP (N : Fin k → Mat r) (σ : Fin r → Fin k) :
    Matrix (Fin r) (Fin r) (MvPolynomial (Fin r × Fin r) ℝ) :=
  turn (fun j => (N j).map MvPolynomial.C) (fun i j => MvPolynomial.X (i, j)) σ

theorem turnP_eval (N : Fin k → Mat r) (σ : Fin r → Fin k) (l : Mat r) :
    (turnP N σ).map (MvPolynomial.eval fun x => l x.1 x.2) = turn N l σ := by
  ext i j
  simp [turnP, turn, Matrix.vecMul, dotProduct]

theorem general_forms (N : Fin k → Mat r) (inj : Function.Injective N)
    (inv : ∀ j, IsUnit (N j).det) : ∃ l : Mat r, (∀ σ, (turn N l σ).det ≠ 0) ∧
      ∀ σ τ, σ ≠ τ → ∀ x, turn N l σ *ᵥ x = 1 → turn N l τ *ᵥ x ≠ 1 := by
  let P (σ : Fin r → Fin k) := (turnP N σ).det
  have eP (σ) (l : Mat r) : MvPolynomial.eval (fun x => l x.1 x.2) (P σ) = (turn N l σ).det := by
    rw [RingHom.map_det, ← turnP_eval]; rfl
  have nP (σ) : P σ ≠ 0 := fun h => by
    have := eP σ fun i => (1 : Mat r) i ᵥ* (N (σ i))⁻¹
    rw [turn_exists N inv, h, map_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have Q (σ τ : Fin r → Fin k) : ∃ q : MvPolynomial (Fin r × Fin r) ℝ, q ≠ 0 ∧ ∀ l : Mat r,
      MvPolynomial.eval (fun x => l x.1 x.2) q ≠ 0 → (turn N l σ).det ≠ 0 → σ ≠ τ →
        ∀ x, turn N l σ *ᵥ x = 1 → turn N l τ *ᵥ x ≠ 1 := by
    by_cases st : σ = τ
    · exact ⟨1, one_ne_zero, fun _ _ _ h => absurd st h⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp st
    let q := (turnP N τ *ᵥ ((turnP N σ).adjugate *ᵥ 1)) i - P σ
    have eq (l : Mat r) : MvPolynomial.eval (fun x => l x.1 x.2) q =
        (turn N l τ *ᵥ ((turn N l σ).adjugate *ᵥ 1)) i - (turn N l σ).det := by
      let φ := MvPolynomial.eval (R := ℝ) fun x : Fin r × Fin r => l x.1 x.2
      have a1 : φ.mapMatrix (turnP N σ).adjugate = (turn N l σ).adjugate := by
        rw [RingHom.map_adjugate, RingHom.mapMatrix_apply, turnP_eval]
      have a2 : φ.mapMatrix (turnP N τ) = turn N l τ := turnP_eval N τ l
      simp only [q, map_sub, eP]
      rw [← a1, ← a2]
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, RingHom.mapMatrix_apply,
        Matrix.map_apply, Pi.one_apply, map_one, φ]
    -- the solution times the determinant
    have sol (l : Mat r) (x : Fin r → ℝ) (hx : turn N l σ *ᵥ x = 1) :
        MvPolynomial.eval (fun x => l x.1 x.2) q =
          (turn N l σ).det * ((turn N l τ *ᵥ x) i - 1) := by
      rw [eq, ← hx, Matrix.mulVec_mulVec x, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_sub, mul_one]
    refine ⟨q, fun h => ?_, fun l h _ _ x hx e => h ?_⟩
    · let H : Mat r := (N (σ i))⁻¹ * N (τ i)
      have H1 : H ≠ 1 := fun e => hi (inj (by
        have := congrArg (fun A => N (σ i) * A) e
        simp only [H] at this
        rw [← mul_assoc, Matrix.mul_nonsing_inv _ (inv _), one_mul, mul_one] at this
        exact this.symm))
      obtain ⟨x, hx⟩ : ∃ x, (H - 1) *ᵥ x ≠ 0 := by
        by_contra! c
        exact H1 (sub_eq_zero.mp (Matrix.ext_of_mulVec_single fun j => by
          rw [c, Matrix.zero_mulVec]))
      have x0 : x ≠ 0 := by rintro rfl; exact hx (Matrix.mulVec_zero _)
      obtain ⟨m, dm, m1, m2⟩ := adapted x0 hx i
      let l : Mat r := fun i => m i ᵥ* (N (σ i))⁻¹
      have tl : turn N l σ = m := turn_exists N inv σ m
      have := sol l x (by rw [tl, m1])
      rw [h, map_zero, tl] at this
      have z := (mul_eq_zero.mp this.symm).resolve_left dm
      apply m2
      have e1 : (turn N l τ *ᵥ x) i = (m *ᵥ (H *ᵥ x)) i := by
        change (l i ᵥ* N (τ i)) ⬝ᵥ x = m i ⬝ᵥ (H *ᵥ x)
        rw [Matrix.dotProduct_mulVec]
        simp only [l, H]
        rw [Matrix.vecMul_vecMul]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Pi.sub_apply, ← e1, m1]
      exact z
    · rw [sol l x hx, e]; simp
  choose q nq hq using Q
  have all : (∏ σ, P σ) * ∏ σ, ∏ τ, q σ τ ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun σ _ => nP σ)
      (Finset.prod_ne_zero_iff.mpr fun σ _ => Finset.prod_ne_zero_iff.mpr fun τ _ => nq σ τ)
  obtain ⟨z, hz⟩ : ∃ z, MvPolynomial.eval z ((∏ σ, P σ) * ∏ σ, ∏ τ, q σ τ) ≠ 0 := by
    by_contra! c
    exact all (MvPolynomial.funext fun z => by rw [c, map_zero])
  rw [map_mul, map_prod, map_prod] at hz
  let l : Mat r := fun i j => z (i, j)
  have ez : (fun x : Fin r × Fin r => l x.1 x.2) = z := rfl
  have h1 (σ) : (turn N l σ).det ≠ 0 := by
    rw [← eP, ez]
    exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hz) σ (Finset.mem_univ σ)
  refine ⟨l, h1, fun σ τ st => hq σ τ l ?_ (h1 σ) st⟩
  have := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) σ (Finset.mem_univ σ)
  rw [map_prod] at this
  rw [ez]
  exact Finset.prod_ne_zero_iff.mp this τ (Finset.mem_univ τ)

end FiniteMath.LostFold
