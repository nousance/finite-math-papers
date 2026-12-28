module

public import Review.SymmNamingProof.Lattice
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Gram determinants of integer vectors (Lemma 7.2)

`gram A` is the squared covolume of the lattice spanned by the vectors `A`. Appending `h`
vectors with entries in `{-1,0,1}` multiplies it by at most `s^h`. -/

noncomputable section
namespace FiniteMath.SymmNaming
open Finset Module Matrix
open scoped Classical

variable {s d : ℕ}

/-- The vectors as the rows of a real matrix. -/
def rowsR (A : Fin d → Fin s → ℤ) : Matrix (Fin d) (Fin s) ℝ := Matrix.of fun k i => (A k i : ℝ)

/-- The Gram determinant. -/
def gram (A : Fin d → Fin s → ℤ) : ℝ := (rowsR A * (rowsR A)ᵀ).det

theorem gram_nonneg (A : Fin d → Fin s → ℤ) : 0 ≤ gram A := by
  have := (Matrix.posSemidef_self_mul_conjTranspose (rowsR A)).det_nonneg
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

theorem gram_ne (A : Fin d → Fin s → ℤ) (hA : LinearIndependent ℚ fun k i => (A k i : ℚ)) :
    gram A ≠ 0 := by
  -- over `ℚ`, where independence is known
  let M : Matrix (Fin d) (Fin s) ℚ := Matrix.of fun k i => (A k i : ℚ)
  have h1 : (M * Mᵀ).rank = d := by
    rw [Matrix.rank_self_mul_transpose]
    have := LinearIndependent.rank_matrix (M := M) hA
    simpa using this
  have h2 : IsUnit (M * Mᵀ) := by
    have h3 : LinearIndependent ℚ (M * Mᵀ).row := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Matrix.finrank_span_range_row,
        h1, Fintype.card_fin]
    exact Matrix.linearIndependent_row_iff_isUnit.mp h3
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h2
  have h4 : gram A = (((M * Mᵀ).det : ℚ) : ℝ) := by
    have h5 := (Rat.castHom ℝ).map_det (M * Mᵀ)
    rw [Rat.coe_castHom] at h5
    rw [h5]
    unfold gram
    congr 1
    ext k l
    simp [Matrix.mul_apply, rowsR, M]
  rw [h4]; exact_mod_cast h2

theorem gram_pos (A : Fin d → Fin s → ℤ) (hA : LinearIndependent ℚ fun k i => (A k i : ℚ)) :
    0 < gram A := lt_of_le_of_ne (gram_nonneg A) (gram_ne A hA).symm

theorem gram_zero (A : Fin 0 → Fin s → ℤ) : gram A = 1 := by simp [gram]

/-- A change of coordinates multiplies the Gram determinant by a square. -/
theorem gram_mul (A B : Fin d → Fin s → ℤ) (M : Matrix (Fin d) (Fin d) ℤ)
    (h : ∀ k i, B k i = ∑ j, M k j * A j i) : gram B = (M.det : ℝ)^2 * gram A := by
  have e : rowsR B = M.map (Int.cast : ℤ → ℝ) * rowsR A := by
    ext k i; simp [rowsR, Matrix.mul_apply, h]
  have hd : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) := by
    have := (Int.castRingHom ℝ).map_det M
    simpa using this.symm
  have e2 : M.map (Int.cast : ℤ → ℝ) * rowsR A * (M.map (Int.cast : ℤ → ℝ) * rowsR A)ᵀ =
      M.map (Int.cast : ℤ → ℝ) * (rowsR A * (rowsR A)ᵀ) * (M.map (Int.cast : ℤ → ℝ))ᵀ := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  unfold gram
  rw [e, e2, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd]; ring

/-- One more vector. -/
theorem gram_snoc (A : Fin (d+1) → Fin s → ℤ) (h1 : ∀ i, |A (Fin.last d) i| ≤ 1)
    (h0 : gram (fun k : Fin d => A k.castSucc) ≠ 0) :
    gram A ≤ s * gram (fun k : Fin d => A k.castSucc) := by
  set A₀ := fun k : Fin d => A k.castSucc
  let b : Matrix (Fin 1) (Fin s) ℝ := Matrix.of fun _ i => (A (Fin.last d) i : ℝ)
  set R := rowsR A₀
  set G := R * Rᵀ
  have hG : IsUnit G.det := isUnit_iff_ne_zero.mpr h0
  let _ : Invertible G := Matrix.invertibleOfIsUnitDet G hG
  have e1 : gram A = (Matrix.fromBlocks G (R * bᵀ) (b * Rᵀ) (b * bᵀ)).det := by
    unfold gram
    rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := d) (n := 1))]
    congr 1
    ext i j
    have hl : Fin.natAdd d (0 : Fin 1) = Fin.last d := rfl
    rcases i with i | i <;> rcases j with j | j <;>
      first
      | (obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
         simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, hl]; rfl)
      | (obtain rfl := Subsingleton.elim i 0
         simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, hl]; rfl)
      | (obtain rfl := Subsingleton.elim j 0
         simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, hl]; rfl)
      | (simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left]; rfl)
  set w := ⅟G * (R * bᵀ)
  have hw : G * w = R * bᵀ := by
    change G * (⅟G * (R * bᵀ)) = _; rw [← Matrix.mul_assoc, mul_invOf_self, Matrix.one_mul]
  have e2 : b * Rᵀ * ⅟G * (R * bᵀ) = (Rᵀ * w)ᵀ * (Rᵀ * w) := by
    have h3 : (b * Rᵀ) = wᵀ * G := by
      have := congrArg Matrix.transpose hw
      rw [Matrix.transpose_mul G w, Matrix.transpose_mul R bᵀ, Matrix.transpose_transpose] at this
      have hGt : Gᵀ = G := by
        change (R * Rᵀ)ᵀ = R * Rᵀ; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [hGt] at this; exact this.symm
    rw [Matrix.mul_assoc]
    change b * Rᵀ * w = _
    rw [h3, Matrix.transpose_mul Rᵀ w, Matrix.transpose_transpose]
    simp only [G, Matrix.mul_assoc]
  rw [e1, Matrix.det_fromBlocks₁₁, e2]
  have hg : 0 ≤ G.det := gram_nonneg A₀
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hg
  rw [Matrix.det_fin_one, Matrix.sub_apply]
  have h4 : 0 ≤ ((Rᵀ * w)ᵀ * (Rᵀ * w)) 0 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun i _ => by rw [Matrix.transpose_apply]; exact mul_self_nonneg _
  have h5 : (b * bᵀ) 0 0 ≤ s := by
    rw [Matrix.mul_apply]
    calc _ ≤ ∑ _i : Fin s, (1:ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h6 : |(A (Fin.last d) i : ℝ)| ≤ 1 := by exact_mod_cast h1 i
          have h7 := abs_le.mp h6
          change (A (Fin.last d) i : ℝ) * A (Fin.last d) i ≤ 1
          nlinarith
      _ = s := by simp
  linarith

/-- `h` more vectors with entries in `{-1,0,1}`. -/
theorem gram_append (n h : ℕ) (hn : s ≤ n) (A : Fin (d+h) → Fin s → ℤ)
    (hA : LinearIndependent ℚ fun k i => (A k i : ℚ))
    (h1 : ∀ k i, |A (Fin.natAdd d k) i| ≤ 1) :
    gram A ≤ (n:ℝ) ^ h * gram (fun k : Fin d => A (Fin.castAdd h k)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hA' : LinearIndependent ℚ fun (k : Fin (d+h)) i => (A k.castSucc i : ℚ) :=
      hA.comp Fin.castSucc (Fin.castSucc_injective _)
    have e1 := gram_snoc (d := d+h) A (fun i => h1 (Fin.last h) i) (gram_ne _ hA')
    have e2 := ih (fun k => A k.castSucc) hA' (fun k i => h1 k.castSucc i)
    have hn' : (s:ℝ) ≤ n := by exact_mod_cast hn
    calc gram A ≤ s * gram (fun k : Fin (d+h) => A k.castSucc) := e1
      _ ≤ n * ((n:ℝ)^h * gram (fun k : Fin d => A (Fin.castAdd (h+1) k))) :=
          mul_le_mul hn' e2 (gram_nonneg _) (by positivity)
      _ = _ := by ring

/-- One peeling step with the Gram determinant:
`[ℤ^d:H]² G(A) ≤ (p² n)^(d-d') G(A')` for `n ≥ s`. -/
theorem gram_step {L : Submodule ℤ (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] L) (p : ℕ) (hp : 0 < p)
    (W : Set (Fin d → ℤ)) (hW : Submodule.span ℚ ((fun v k => (v k : ℚ)) '' W) = ⊤)
    (hW1 : ∀ w ∈ W, ∀ i, |(e w).1 i| ≤ 1) (H : AddSubgroup (Fin d → ℤ)) (hH : ∀ x, p • x ∈ H)
    {d' : ℕ} (c : Fin d' → Fin d → ℤ) (hc : LinearIndependent ℚ fun k i => (c k i : ℚ))
    (hcH : ∀ k, c k ∈ H) (n : ℕ) (hn : s ≤ n) :
    d' ≤ d ∧ (H.index : ℝ)^2 * gram (vecs e) ≤
      ((p:ℝ)^2 * n) ^ (d - d') * gram (fun k => (e (c k)).1) := by
  have hle : d' ≤ d := card_le_of_li c hc
  refine ⟨hle, ?_⟩
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_sub_cancel_left]
  obtain ⟨C, hCli, hC1, hC2, M, hMC, hM, hidx⟩ := complete_index W hW H p hp hH c hc hcH
  have hli : LinearIndependent ℚ fun k i => ((e (C k)).1 i : ℚ) := by
    refine cast_li _ ?_
    have h2 : LinearIndependent ℤ C := by
      have : LinearIndependent ℤ fun k => M k := Matrix.linearIndependent_rows_of_det_ne_zero hM
      convert this using 1; funext k; exact (hMC k).symm
    have h3 := h2.map' e.toLinearMap (LinearEquiv.ker e)
    exact h3.map' L.subtype (Submodule.ker_subtype _)
  have h1 := gram_append n h hn (fun k => (e (C k)).1) hli (fun k i => hW1 _ (hC2 k) i)
  have h2 := gram_mul (vecs e) (fun k => (e (C k)).1) M (fun k i => by
    rw [frame_coord]; exact Finset.sum_congr rfl fun j _ => by rw [hMC])
  rw [h2] at h1
  simp only [hC1] at h1
  have h3 : (H.index : ℝ) ≤ p^h * |(M.det : ℝ)| := by
    have : (H.index : ℝ) ≤ ((p^h * M.det.natAbs : ℕ) : ℝ) := by exact_mod_cast hidx
    rwa [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow] at this
  calc (H.index : ℝ)^2 * gram (vecs e) ≤ (p^h * |(M.det : ℝ)|)^2 * gram (vecs e) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 2) (gram_nonneg _)
    _ = ((p:ℝ)^2)^h * ((M.det : ℝ)^2 * gram (vecs e)) := by rw [mul_pow, sq_abs]; ring
    _ ≤ ((p:ℝ)^2)^h * ((n:ℝ)^h * gram (fun k => (e (c k)).1)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by rw [mul_pow]; ring

end FiniteMath.SymmNaming
