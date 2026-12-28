module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-! # Factorisation of a bounded matrix of rank `r` by a maximal determinant -/

noncomputable section
namespace FiniteMath.SymmForms
open Finset Matrix Module
open scoped MatrixOrder ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

theorem rank_factor (M : Matrix I J ℝ) : ∃ (U : Matrix I (Fin M.rank) ℝ) (V : Matrix (Fin M.rank) J ℝ),
    M = U * V ∧ Function.Injective U.mulVec := by
  classical
  let E := LinearMap.range M.mulVecLin
  let b : Basis (Fin M.rank) ℝ E := finBasisOfFinrankEq ℝ E (finrank_range_mulVecLin M)
  let c : J → E := fun j => ⟨M.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
  refine ⟨Matrix.of fun i k => (b k : I → ℝ) i, Matrix.of fun k j => b.repr (c j) k, ?_, ?_⟩
  · ext i j
    have h1 := congrArg (fun z : E => (z : I → ℝ) i) (b.sum_repr (c j))
    simp only [c, mulVec_single_one] at h1
    rw [Submodule.coe_sum, Finset.sum_apply] at h1
    rw [Matrix.mul_apply]
    refine Eq.trans h1.symm (sum_congr rfl fun k _ => ?_)
    simp [mul_comm, c]
  · have h : LinearIndependent ℝ (Matrix.of fun i k => (b k : I → ℝ) i).col :=
      b.linearIndependent.map' E.subtype (Submodule.ker_subtype _)
    exact mulVec_injective_iff.2 h

/-- The weighted Gram matrix of the rows of `U`. -/
def gram {r : ℕ} (U : Matrix I (Fin r) ℝ) (p : I → ℝ) : Matrix (Fin r) (Fin r) ℝ := Uᵀ * diagonal p * U

theorem gram_psd {r : ℕ} (U : Matrix I (Fin r) ℝ) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) : (gram U p).PosSemidef := by
  have h := (PosSemidef.diagonal (n := I) (d := p) hp).conjTranspose_mul_mul_same U
  simpa [gram] using h

theorem gram_quad {r : ℕ} (U : Matrix I (Fin r) ℝ) (p : I → ℝ) (v : Fin r → ℝ) :
    v ⬝ᵥ (gram U p).mulVec v = ∑ i, p i * ((U.mulVec v) i)^2 := by
  unfold gram
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  unfold dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]; ring

theorem arith {r q : ℝ} (hr : 1 ≤ r) (h : ∀ a, 0 < a → a < 1 → (1 - (r-1)*a) * (1 - a + a*q) ≤ 1) : q ≤ r := by
  by_contra hlt
  push Not at hlt
  have hq : 0 < q := by linarith
  have hd : 0 < 2*r*q := by positivity
  set a := (q-r)/(2*r*q) with ha
  have ha0 : 0 < a := div_pos (by linarith) hd
  have h1 : a * (2*r*q) = q - r := div_mul_cancel₀ _ hd.ne'
  have ha1 : a < 1 := by rw [ha, div_lt_one hd]; nlinarith
  have h2 := h a ha0 ha1
  have h3 : a * ((q - r) - (r-1)*(q-1)*a) ≤ 0 := by nlinarith
  have h4 : (r-1)*(q-1)*a ≤ (q-r)/2 := by
    have : (r-1)*(q-1) ≤ r*q := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this ha0.le]
  have h5 : 0 < a * ((q - r) - (r-1)*(q-1)*a) := mul_pos ha0 (by linarith)
  linarith

/-- Entries of modulus at most one and rank `r`: inner products of vectors in the unit ball times `√r`. -/
theorem john [Nonempty I] (M : Matrix I J ℝ) (hM : ∀ i j, |M i j| ≤ 1) (hr : 0 < M.rank) :
    ∃ (x : I → Fin M.rank → ℝ) (y : J → Fin M.rank → ℝ), (∀ i, x i ⬝ᵥ x i ≤ 1) ∧ (∀ j, y j ⬝ᵥ y j ≤ 1) ∧
      ∀ i j, M i j = Real.sqrt M.rank * (x i ⬝ᵥ y j) := by
  obtain ⟨U, V, hUV, hU⟩ := rank_factor M
  revert U V hUV hU hr
  generalize M.rank = r
  intro hr U V hUV hU
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hcont : Continuous fun p : I → ℝ => (gram U p).det := by
    unfold gram; fun_prop
  obtain ⟨p, hp, hmax⟩ := (isCompact_stdSimplex ℝ I).exists_isMaxOn
    (⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary I)⟩ : (stdSimplex ℝ I).Nonempty) hcont.continuousOn
  have hpos : 0 < (gram U p).det := by
    let n : ℝ := Fintype.card I
    have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos
    have hu : (fun _ : I => n⁻¹) ∈ stdSimplex ℝ I :=
      ⟨fun _ => by positivity, by simp [n]⟩
    refine lt_of_lt_of_le ?_ (hmax hu)
    have h1 : gram U (fun _ => n⁻¹) = n⁻¹ • (Uᵀ * U) := by
      unfold gram
      rw [show diagonal (fun _ : I => n⁻¹) = n⁻¹ • (1 : Matrix I I ℝ) from (smul_one_eq_diagonal _).symm]
      simp
    have h2 : (Uᵀ * U).PosDef := by simpa using PosDef.conjTranspose_mul_self U hU
    change 0 < (gram U fun _ => n⁻¹).det
    rw [h1, det_smul]
    exact mul_pos (by positivity) h2.det_pos
  set G := gram U p with hG
  have hunit : IsUnit G.det := hpos.ne'.isUnit
  -- the leverage scores
  have hlev : ∀ i, U i ⬝ᵥ G⁻¹.mulVec (U i) ≤ r := by
    intro i
    refine arith hr1 fun a ha0 ha1 => ?_
    set q := U i ⬝ᵥ G⁻¹.mulVec (U i) with hq
    have hq0 : 0 ≤ q := by
      have := (gram_psd U hp.1).inv
      rw [← hG] at this
      simpa using this.dotProduct_mulVec_nonneg (U i)
    have hb : 0 < 1 - a := by linarith
    have hmem : (fun k => (1-a) * p k + a * (Pi.single i 1 : I → ℝ) k) ∈ stdSimplex ℝ I := by
      refine ⟨fun k => ?_, ?_⟩
      · have h1 : (0:ℝ) ≤ (Pi.single i 1 : I → ℝ) k := by
          rw [Pi.single_apply]; split_ifs <;> norm_num
        have := hp.1 k
        positivity
      · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2]; simp
    have h1 := hmax hmem
    change (gram U fun k => (1-a) * p k + a * (Pi.single i 1 : I → ℝ) k).det ≤ G.det at h1
    have h2 : gram U (fun k => (1-a) * p k + a * (Pi.single i 1 : I → ℝ) k) =
        (1-a) • (G + replicateCol Unit ((a/(1-a)) • U i) * replicateRow Unit (U i)) := by
      rw [hG]; unfold gram
      ext k l
      rw [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [mul_diagonal, transpose_apply, replicateCol_apply, replicateRow_apply, Pi.smul_apply, smul_eq_mul,
        Finset.univ_unique, sum_singleton]
      have e : ∀ m, U m k * ((1-a) * p m + a * (Pi.single i 1 : I → ℝ) m) * U m l =
          (1-a) * (U m k * p m * U m l) + (if m = i then a * U m k * U m l else 0) := by
        intro m; rw [Pi.single_apply]; split_ifs <;> ring
      simp_rw [e]
      rw [sum_add_distrib, ← mul_sum, sum_ite_eq' univ i, ite_eq_left (mem_univ i)]
      field_simp
    have h3 : (1 + replicateRow Unit (U i) * G⁻¹ * replicateCol Unit ((a/(1-a)) • U i)).det =
        1 + a/(1-a) * q := by
      rw [det_unique, Matrix.add_apply, one_apply_eq, Matrix.mul_assoc]
      congr 1
      rw [hq, dotProduct_mulVec, ← dotProduct_mulVec, ← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul]
      rfl
    rw [h2, det_smul, det_add_replicateCol_mul_replicateRow hunit, h3, Fintype.card_fin] at h1
    have h4 : (1-a)^r * (1 + a/(1-a)*q) ≤ 1 := by
      have : (1-a)^r * (1 + a/(1-a)*q) * G.det ≤ 1 * G.det := by rw [one_mul]; linarith
      exact le_of_mul_le_mul_right this hpos
    have h5 : (1-a)^r * (1 + a/(1-a)*q) = (1-a)^(r-1) * (1 - a + a*q) := by
      conv_lhs => rw [show r = (r-1)+1 by omega, pow_succ]
      field_simp
    rw [h5] at h4
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h4
    have h6 := one_add_mul_le_pow (a := -a) (by linarith) (r-1)
    have h7 : ((r-1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
    rw [h7] at h6
    calc 1 - ((r:ℝ)-1)*a = 1 + ((r:ℝ)-1) * -a := by ring
      _ ≤ (1 + -a)^(r-1) := h6
      _ = _ := by ring
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin r) (Fin r) ℝ, G = Bᵀ * B := by
    have h1 := gram_psd U hp.1
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h1.nonneg
    exact ⟨B, by rw [hG, hB]; simp [star_eq_conjTranspose]⟩
  have hBu : IsUnit B.det := by
    rw [hB, det_mul, det_transpose] at hunit
    exact isUnit_of_mul_isUnit_left hunit
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 (by linarith)
  have hss : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (by linarith)
  refine ⟨fun i => (Real.sqrt r)⁻¹ • vecMul (U i) B⁻¹, fun j => B.mulVec (V.col j), fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · have h1 : vecMul (U i) B⁻¹ ⬝ᵥ vecMul (U i) B⁻¹ = U i ⬝ᵥ G⁻¹.mulVec (U i) := by
      rw [hB, Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← mulVec_mulVec, ← dotProduct_mulVec, mulVec_transpose]
    rw [smul_dotProduct, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, hss,
      inv_mul_le_iff₀ (by linarith), mul_one]
    exact hlev i
  · have h1 : B.mulVec (V.col j) ⬝ᵥ B.mulVec (V.col j) = V.col j ⬝ᵥ G.mulVec (V.col j) := by
      rw [hB, ← mulVec_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_transpose, ← dotProduct_mulVec]
    rw [h1, gram_quad, ← hp.2]
    refine sum_le_sum fun i _ => ?_
    have h2 : (U.mulVec (V.col j)) i = M i j := by rw [hUV]; rfl
    have h3 : (M i j)^2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hM i j)
    rw [h2]
    exact mul_le_of_le_one_right (hp.1 i) h3
  · rw [smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, ← dotProduct_mulVec,
      mulVec_mulVec, nonsing_inv_mul _ hBu, one_mulVec, hUV]
    rfl

end FiniteMath.SymmForms
