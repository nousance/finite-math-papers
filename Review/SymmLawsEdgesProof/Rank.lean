module

public import Review.SymmetricRepair.Solution
public import Review.SymmLawsEdgesProof.Pick
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Ranks of the two constructions -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open scoped Classical

/-- The real matrix of a table of bits. -/
def real {I J : Type} (X : I → J → Bool) : Matrix I J ℝ := Matrix.of fun i j => if X i j = true then 1 else 0

variable {a b h : ℕ}

/-- Active block `A`, joins `Y`, and complete multipartite edges between the classes of `c`. -/
def core (A : Fin a → Fin a → Bool) (Y : Fin a → Fin b → Bool) (c : Fin b → Fin h) :
    Fin a ⊕ Fin b → Fin a ⊕ Fin b → Bool
  | .inl i, .inl j => A i j
  | .inl i, .inr j => Y i j
  | .inr i, .inl j => Y j i
  | .inr i, .inr j => decide (c i ≠ c j)

theorem card_le_rank {I K : Type} [Fintype I] [Fintype K] (M : Matrix I I ℝ) (g : K → I)
    (hv : ∀ v : K → ℝ, (∀ k, ∑ l, M (g k) (g l) * v l = 0) → v = 0) : Fintype.card K ≤ M.rank := by
  have e : M.submatrix g g = (Matrix.of fun k i => if g k = i then (1:ℝ) else 0) * M *
      (Matrix.of fun i k => if g k = i then (1:ℝ) else 0) := by
    ext k l
    simp [Matrix.mul_apply]
  have h1 : (M.submatrix g g).rank ≤ M.rank := by
    rw [e]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  refine le_trans (le_of_eq ?_) h1
  have hinj : Function.Injective (M.submatrix g g).mulVec := by
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv'
    refine hv v fun k => ?_
    have := congrFun hv' k
    simpa [Matrix.mulVec, dotProduct] using this
  rw [← finrank_range_mulVecLin, LinearMap.finrank_range_of_inj (by rw [Matrix.coe_mulVecLin]; exact hinj)]
  simp

/-- The complete multipartite part in class coordinates. -/
theorem class_sum (hh : 2 ≤ h) (σ : Fin h → ℝ) (P : Fin h → ℝ)
    (e : ∀ q, σ q + (∑ r, P r - P q) = 0) (hσ : ∀ q, σ q = 0) : P = 0 := by
  have e1 : ∀ q, P q = ∑ r, P r := fun q => by linarith [e q, hσ q]
  have e2 : ∑ r, P r = h * ∑ r, P r := by
    conv_lhs => rw [sum_congr rfl fun q _ => e1 q]
    simp
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  have : ∑ r, P r = 0 := by nlinarith [mul_eq_zero.1 (by linarith : ((h:ℝ)-1) * ∑ r, P r = 0)]
  funext q; rw [e1 q, this]; rfl

theorem ne_sum (q : Fin h) (p : Fin h → ℝ) :
    ∑ r, (if q ≠ r then 1 else 0) * p r = ∑ r, p r - p q := by
  have : ∀ r, (if q ≠ r then (1:ℝ) else 0) * p r = p r - if q = r then p r else 0 := by
    intro r; by_cases h : q = r <;> simp [h]
  rw [sum_congr rfl fun r _ => this r, sum_sub_distrib]; simp

/-- First construction: rank `a + h` when the shifted active block is nonsingular. -/
theorem rank_internal (hh : 2 ≤ h) (A : Fin a → Fin a → Bool) (s : Fin a → Bool) {c : Fin b → Fin h}
    (hc : Function.Surjective c)
    (hA : (real A - Matrix.of fun i j => (h/(h-1) : ℝ) * ((if s i = true then 1 else 0) * (if s j = true then 1 else 0))).det ≠ 0) :
    (real (core A (fun i _ => s i) c)).rank = a + h := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  apply le_antisymm
  · have e : real (core A (fun i _ => s i) c) =
        (Matrix.of fun (i : Fin a ⊕ Fin b) (k : Fin a ⊕ Fin h) => if Sum.map id c i = k then (1:ℝ) else 0) *
        (Matrix.of fun (k : Fin a ⊕ Fin h) (j : Fin a ⊕ Fin b) =>
          match k, j with
          | .inl i, .inl j => if A i j = true then (1:ℝ) else 0
          | .inl i, .inr _ => if s i = true then 1 else 0
          | .inr _, .inl j => if s j = true then 1 else 0
          | .inr q, .inr j => if q ≠ c j then 1 else 0) := by
      ext i j
      rw [Matrix.mul_apply]
      rcases i with i | i <;> rcases j with j | j <;>
        first
        | (simp [real, core, -mul_ite]; done)
        | (simp [real, core, -ite_mul]; done)
        | (simp [real, core]; done)
    rw [e]
    refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
    simp
  · obtain ⟨ρ, hρ⟩ := hc.hasRightInverse
    have := card_le_rank (K := Fin a ⊕ Fin h) (real (core A (fun i _ => s i) c)) (Sum.map id ρ) ?_
    · simpa using this
    intro v hv
    have r1 : ∀ i, ∑ j, (if A i j = true then (1:ℝ) else 0) * v (.inl j) +
        (if s i = true then 1 else 0) * ∑ q, v (.inr q) = 0 := by
      intro i
      have := hv (.inl i)
      rw [Fintype.sum_sum_type] at this
      simpa [real, core, mul_sum] using this
    set σ := ∑ j, (if s j = true then (1:ℝ) else 0) * v (.inl j) with hσ
    have r2 : ∀ q, σ + (∑ r, v (.inr r) - v (.inr q)) = 0 := by
      intro q
      have := hv (.inr q)
      rw [Fintype.sum_sum_type] at this
      rw [← ne_sum q fun r => v (.inr r)]
      simpa [real, core, hρ _, hσ] using this
    set S := ∑ q, v (.inr q) with hS
    have r3 : h*σ + (h*S - S) = 0 := by
      have := Finset.sum_eq_zero (s := (univ : Finset (Fin h))) fun q _ => r2 q
      rw [sum_add_distrib, sum_sub_distrib] at this
      simpa using this
    have h1 : (h:ℝ)-1 ≠ 0 := by linarith
    have r4 : S = -(h/(h-1)*σ) := by field_simp; linarith
    have u0 : (fun j => v (.inl j)) = 0 := by
      refine eq_zero_of_mulVec_eq_zero hA ?_
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, sum_sub_distrib, Pi.zero_apply]
      have := r1 i
      have e : ∑ j, (Matrix.of fun i j => (h/(h-1) : ℝ) * ((if s i = true then 1 else 0) * (if s j = true then 1 else 0))) i j * v (.inl j) =
          (if s i = true then 1 else 0) * (h/(h-1)*σ) := by
        rw [hσ, mul_sum, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp only [of_apply]; ring
      rw [e]
      rw [r4] at this
      simp only [real, of_apply]
      linarith
    have σ0 : σ = 0 := by
      rw [hσ]; exact sum_eq_zero fun j _ => by rw [show v (.inl j) = 0 from congrFun u0 j, mul_zero]
    have S0 : S = 0 := by rw [r4, σ0]; simp
    funext k
    rcases k with j | q
    · exact congrFun u0 j
    · have := r2 q; simp only [Pi.zero_apply]; linarith

/-- Second construction: rank `2a + h` when the differences form a nonsingular matrix. -/
theorem rank_incident (hh : 2 ≤ h) (A : Fin a → Fin a → Bool) (Y : Fin a → Fin b → Bool) {c : Fin b → Fin h}
    {ρ : Fin h → Fin b} (hρ : ∀ q, c (ρ q) = q) (e : Fin a → Fin b)
    (hD : (Matrix.of fun i k => real Y i (e k) - real Y i (ρ (c (e k)))).det ≠ 0) :
    (real (core A Y c)).rank = 2*a + h := by
  apply le_antisymm
  · have e : real (core A Y c) =
        (Matrix.of fun (i : Fin a ⊕ Fin b) (k : (Fin a ⊕ Fin a) ⊕ Fin h) =>
          match i, k with
          | .inl i, .inl (.inl k) => if i = k then (1:ℝ) else 0
          | .inr i, .inl (.inr k) => real Y k i
          | .inr i, .inr q => if c i = q then 1 else 0
          | _, _ => 0) *
        (Matrix.of fun (k : (Fin a ⊕ Fin a) ⊕ Fin h) (j : Fin a ⊕ Fin b) =>
          match k, j with
          | .inl (.inl k), j => real (core A Y c) (.inl k) j
          | .inl (.inr k), .inl j => if k = j then 1 else 0
          | .inr q, .inr j => if q ≠ c j then 1 else 0
          | _, _ => 0) := by
      ext i j
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      rcases i with i | i <;> rcases j with j | j <;>
        first
        | (simp [real, core, -mul_ite]; done)
        | (simp [real, core, -ite_mul]; done)
        | (simp [real, core]; done)
    rw [e]
    refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
    simp; omega
  · have := card_le_rank (K := Fin a ⊕ (Fin h ⊕ Fin a)) (real (core A Y c)) (Sum.elim .inl (.inr ∘ Sum.elim ρ e)) ?_
    · simp at this; omega
    intro v hv
    set u : Fin a → ℝ := fun j => v (.inl j)
    set p : Fin h → ℝ := fun q => v (.inr (.inl q))
    set w : Fin a → ℝ := fun k => v (.inr (.inr k))
    have r1 : ∀ i, ∑ j, (if A i j = true then (1:ℝ) else 0) * u j +
        (∑ q, real Y i (ρ q) * p q + ∑ k, real Y i (e k) * w k) = 0 := by
      intro i
      have := hv (.inl i)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
      simpa [real, core] using this
    set P : Fin h → ℝ := fun q => p q + ∑ k, if c (e k) = q then w k else 0 with hP
    have cls : ∀ q, ∑ r, (if q ≠ r then (1:ℝ) else 0) * p r + ∑ k, (if q ≠ c (e k) then (1:ℝ) else 0) * w k = ∑ r, P r - P q := by
      intro q
      rw [← ne_sum]
      simp only [hP, mul_add, sum_add_distrib]
      congr 1
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      simp
    have r2 : ∀ q, ∑ j, real Y j (ρ q) * u j + (∑ r, P r - P q) = 0 := by
      intro q
      have := hv (.inr (.inl q))
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
      rw [← cls]
      simpa [real, core, hρ] using this
    have r3 : ∀ k, ∑ j, real Y j (e k) * u j + (∑ r, P r - P (c (e k))) = 0 := by
      intro k
      have := hv (.inr (.inr k))
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
      rw [← cls]
      simpa [real, core, hρ] using this
    have u0 : u = 0 := by
      refine eq_zero_of_vecMul_eq_zero hD ?_
      funext k
      have h1 := r2 (c (e k)); have h2 := r3 k
      simp only [Matrix.vecMul, dotProduct, of_apply, Pi.zero_apply, mul_sub, sum_sub_distrib]
      have e1 : ∀ x, ∑ j, u j * real Y j x = ∑ j, real Y j x * u j := fun x => sum_congr rfl fun j _ => mul_comm _ _
      rw [e1, e1]; linarith
    have P0 : P = 0 := class_sum hh _ P r2 fun q => sum_eq_zero fun j _ => by rw [u0]; simp
    have pw : ∀ q, p q = -∑ k, if c (e k) = q then w k else 0 := fun q => by
      have := congrFun P0 q; simp only [hP, Pi.zero_apply] at this; linarith
    have w0 : w = 0 := by
      refine eq_zero_of_mulVec_eq_zero hD ?_
      funext i
      have := r1 i
      rw [u0] at this
      simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_add] at this
      have e2 : ∑ q, real Y i (ρ q) * p q = -∑ k, real Y i (ρ (c (e k))) * w k := by
        simp only [pw, mul_neg, sum_neg_distrib, mul_sum]
        rw [sum_comm]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        simp
      rw [e2] at this
      simp only [Matrix.mulVec, dotProduct, of_apply, Pi.zero_apply, sub_mul, sum_sub_distrib]
      linarith
    have p0 : p = 0 := by funext q; rw [pw, w0]; simp
    funext k
    rcases k with j | q | k
    · exact congrFun u0 j
    · exact congrFun p0 q
    · exact congrFun w0 k

/-- Diagonal bits can make any square matrix nonsingular. -/
theorem diagonal_choice {ι : Type} [Fintype ι] : ∀ C : Matrix ι ι ℝ,
    ∃ ε : ι → Bool, (C + diagonal fun i => if ε i = true then (1:ℝ) else 0).det ≠ 0 := by
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ C : Matrix ι ι ℝ,
    ∃ ε : ι → Bool, (C + diagonal fun i => if ε i = true then (1:ℝ) else 0).det ≠ 0) ?_ ?_ ?_ ι
  · intro α β _ e ih C
    letI := Fintype.ofEquiv β e.symm
    obtain ⟨ε, h⟩ := ih (C.submatrix e e)
    refine ⟨ε ∘ e.symm, ?_⟩
    rw [← det_submatrix_equiv_self e]
    convert h using 2
    ext i j
    simp [diagonal_apply]
  · intro C; exact ⟨fun _ => true, by simp⟩
  · intro α _ ih C
    obtain ⟨ε, h⟩ := ih (C.submatrix some some)
    set D := C.submatrix some some + diagonal fun i => if ε i = true then (1:ℝ) else 0 with hD
    have e : ∀ η : Bool, ∃ k : ℝ, (C + diagonal fun i : Option α => if (i.elim η ε : Bool) = true then (1:ℝ) else 0).det =
        D.det * k ∧ k = (if η = true then 1 else 0) + (C none none - (Matrix.of (fun (_:Unit) j => C none (some j)) * D⁻¹ *
          Matrix.of (fun i (_:Unit) => C (some i) none)) () ()) := by
      intro η
      refine ⟨_, ?_, rfl⟩
      haveI := invertibleOfIsUnitDet D (isUnit_iff_ne_zero.2 h)
      rw [← det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} α).symm]
      have : (C + diagonal fun i => if (Option.elim i η ε : Bool) = true then (1:ℝ) else 0).submatrix
          (Equiv.optionEquivSumPUnit.{0} α).symm (Equiv.optionEquivSumPUnit.{0} α).symm =
          fromBlocks D (Matrix.of fun i (_:Unit) => C (some i) none) (Matrix.of fun (_:Unit) j => C none (some j))
            (Matrix.of fun _ _ => C none none + if η = true then 1 else 0) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;> simp [hD, diagonal_apply]
        · congr
        · rfl
      rw [this, det_fromBlocks₁₁, det_unique (n := Unit)]
      congr 1
      simp only [Matrix.sub_apply, of_apply, invOf_eq_nonsing_inv]
      ring
    obtain ⟨k0, h0, e0⟩ := e false
    obtain ⟨k1, h1, e1⟩ := e true
    simp only [Bool.false_eq_true, ite_false, ite_true] at e0 e1
    by_cases hk : k0 = 0
    · refine ⟨fun i => i.elim true ε, ?_⟩
      exact fun hh => mul_ne_zero h (by rw [e1]; intro h; linarith) (h1.symm.trans (by convert hh))
    · exact ⟨fun i => i.elim false ε, fun hh => mul_ne_zero h hk (h0.symm.trans (by convert hh))⟩

end FiniteMath.SymmLaws
