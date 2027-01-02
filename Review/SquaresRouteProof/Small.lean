module

public import Review.SquaresPatternsProof.Rows
public import Review.SquaresAtomsProof.Column
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Many nonzero residues spread a sum; nonzero minors -/

noncomputable section
namespace SquaresRt
open Finset SquaresAt Module
open scoped Classical

/-- A sum of many independent bits with nonzero coefficients modulo an odd prime. -/
theorem atom_small {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h → ∀ p, η ≤ p → p ≤ 1 - η → ∀ P : ℕ, P.Prime → 3 ≤ P →
    ∀ w : Fin h → ZMod P, (∀ l, w l ≠ 0) → ∀ t, atom p w t ≤ 5 / 12 := by
  refine ⟨⌈2304 / η⌉₊ + 1, by omega, fun h hh p p1 p2 P hP P3 w hw t => ?_⟩
  have : Fact P.Prime := ⟨hP⟩
  have h0 : 0 < h := by omega
  have hr : (0 : ℝ) < h := by exact_mod_cast h0
  have hb : 2304 ≤ h * η := by
    have : (2304 / η : ℝ) ≤ h := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2304 / η⌉₊ ≤ h))
    rwa [div_le_iff₀ hη] at this
  have P0 : (0 : ℝ) < P := by exact_mod_cast hP.pos
  have P3' : (3 : ℝ) ≤ P := by exact_mod_cast P3
  obtain ⟨b, hb'⟩ : ∃ b, b = 8 * (p * (1 - p)) * h := ⟨_, rfl⟩
  have b1 : 4 * 2304 ≤ b := by
    have : η * (1 / 2) ≤ p * (1 - p) := by nlinarith
    rw [hb']
    calc (4 : ℝ) * 2304 ≤ 4 * (h * η) := by linarith
      _ = 8 * (η * (1 / 2)) * h := by ring
      _ ≤ _ := by gcongr
  refine (atom_fourier (by linarith) (by linarith) w t).trans ?_
  have step : ∑ z : ZMod P, Real.exp (-(8 * (p * (1 - p))) * energy z w) ≤ ∑ z : ZMod P, Real.exp (-b * dist z ^ 2) := by
    calc _ ≤ ∑ z : ZMod P, (1 / h : ℝ) * ∑ l, Real.exp (-b * dist (z * w l) ^ 2) := by
          refine sum_le_sum fun z _ => ?_
          refine le_trans (le_of_eq ?_) (exp_mean h0 _)
          congr 1
          rw [← mul_sum, hb']; unfold energy; field_simp
      _ = (1 / h : ℝ) * ∑ l : Fin h, ∑ z : ZMod P, Real.exp (-b * dist (z * w l) ^ 2) := by rw [← mul_sum, sum_comm]
      _ = (1 / h : ℝ) * ∑ _l : Fin h, ∑ z : ZMod P, Real.exp (-b * dist z ^ 2) := by
          congr 1
          refine sum_congr rfl fun l _ => ?_
          exact Equiv.sum_comp (Equiv.mulRight₀ (w l) (hw l)) fun z : ZMod P => Real.exp (-b * dist z ^ 2)
      _ = _ := by simp; field_simp
  have e24 : Real.exp (-4) ≤ 1 / 24 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have := Real.exp_one_gt_d9
    calc (24 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr; linarith
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊(P : ℝ) / 48⌋₊ := ⟨_, rfl⟩
  have K1 : (K : ℝ) ≤ P / 48 := hK ▸ Nat.floor_le (by positivity)
  let A : Finset (ZMod P) := univ.filter fun z => z.valMinAbs.natAbs ≤ K
  have cA : (#A : ℝ) ≤ 2 * K + 1 := by
    have : #A ≤ #(Icc (-(K : ℤ)) K) := by
      apply card_le_card_of_injOn (fun z => z.valMinAbs)
      · intro z hz
        have := (mem_filter.1 (mem_coe.1 hz)).2
        rw [mem_coe, mem_Icc]; dsimp only; omega
      · intro z _ z' _ e
        exact ZMod.injective_valMinAbs e
    rw [Int.card_Icc] at this
    have : #A ≤ 2 * K + 1 := by omega
    exact_mod_cast this
  have pt : ∀ z : ZMod P, Real.exp (-b * dist z ^ 2) ≤ (if z ∈ A then 1 else 0) + 1 / 24 := by
    intro z
    split_ifs with hz
    · have : Real.exp (-b * dist z ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (dist z)]
      linarith
    · rw [zero_add]
      refine le_trans (Real.exp_le_exp.2 ?_) e24
      have h1 : K < z.valMinAbs.natAbs := by
        by_contra hc; exact hz (mem_filter.2 ⟨mem_univ _, by omega⟩)
      have h2 : (P : ℝ) / 48 ≤ |(z.valMinAbs : ℝ)| := by
        have h3 := Nat.lt_floor_add_one ((P : ℝ) / 48)
        rw [← hK] at h3
        have h4 : ((K + 1 : ℕ) : ℝ) ≤ (z.valMinAbs.natAbs : ℕ) := by exact_mod_cast h1
        rw [Nat.cast_natAbs] at h4; push_cast at h4; linarith
      have h5 : 1 / 48 ≤ dist z := by
        unfold SquaresAt.dist; rw [le_div_iff₀ P0]; linarith
      have h6 : (1 / 48 : ℝ) ^ 2 ≤ dist z ^ 2 := by gcongr
      nlinarith
  calc _ ≤ 1 / P * ∑ z : ZMod P, ((if z ∈ A then 1 else 0) + 1 / 24 : ℝ) := by
        exact mul_le_mul_of_nonneg_left (step.trans (sum_le_sum fun z _ => pt z)) (by positivity)
    _ = 1 / P * (#A + P / 24) := by
        congr 1
        rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ, ZMod.card]; simp; ring
    _ ≤ 1 / P * ((2 * (P / 48) + P / 3) + P / 24) := by gcongr; linarith
    _ = _ := by field_simp; norm_num

/-- Independent rows have a nonzero minor. -/
theorem minor {h : ℕ} {κ : Type} [Fintype κ] (A : Matrix (Fin h) κ ℤ) (li : LinearIndependent ℚ fun l k => (A l k : ℚ)) :
    ∃ f : Fin h → κ, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  let B : Matrix (Fin h) κ ℚ := A.map (Int.cast : ℤ → ℚ)
  have rk : B.rank = h := by
    have : LinearIndependent ℚ B.row := li
    rw [this.rank_matrix, Fintype.card_fin]
  have fr : finrank ℚ (Submodule.span ℚ (Set.range B.col)) = h := (Matrix.rank_eq_finrank_span_cols B).symm.trans rk
  obtain ⟨g, g1, -, g3⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range B.col)
  choose f hf using g1
  let e := finCongr fr.symm
  have ge : ∀ i, B.col (f (e i)) = g (e i) := fun i => hf (e i)
  have li' : LinearIndependent ℚ (B.submatrix id (fun i => f (e i))).col := by
    have : (B.submatrix id (fun i => f (e i))).col = g ∘ e := by
      funext i; rw [Function.comp, ← ge]; rfl
    rw [this]; exact g3.comp e e.injective
  refine ⟨fun i => f (e i), ?_, fun h0 => ?_⟩
  · intro i j hij
    apply e.injective
    apply g3.injective
    rw [← ge, ← ge]; exact congrArg _ hij
  · have u := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 li')
    apply u.ne_zero
    have := (Int.castRingHom ℚ).map_det (A.submatrix id fun i => f (e i))
    rw [h0, map_zero] at this
    exact this.symm

lemma det_small {h B : ℕ} (M : Matrix (Fin h) (Fin h) ℤ) (hM : ∀ i j, |M i j| ≤ B) : |M.det| ≤ h.factorial * (B : ℤ) ^ h := by
  have := Matrix.det_le (A := M) (abv := AbsoluteValue.abs) (x := (B : ℤ)) hM
  simpa using this

/-- A nonzero vector in the kernel modulo a prime. -/
lemma prime_dvd {h P : ℕ} (hP : P.Prime) (M : Matrix (Fin h) (Fin h) ℤ) {w : Fin h → ZMod P} (w0 : w ≠ 0)
    (hw : ∀ k, ∑ l, w l * (M l k : ZMod P) = 0) : (P : ℤ) ∣ M.det := by
  have : Fact P.Prime := ⟨hP⟩
  have d : (M.map (Int.cast : ℤ → ZMod P)).det = 0 := by
    apply Matrix.exists_vecMul_eq_zero_iff.1
    exact ⟨w, w0, funext fun k => hw k⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] 
  rw [← d]
  exact (Int.castRingHom (ZMod P)).map_det M

end SquaresRt
