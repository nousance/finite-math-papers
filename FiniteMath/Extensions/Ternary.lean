module

public import FiniteMath.Extensions.TernaryEnergy
public import FiniteMath.Extensions.TernaryRank
public import FiniteMath.Extensions.TernaryWaves
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
The product theorem for distinct ternary rows and columns. The two ranks
are the rank of the integer matrix over the reals and the rank modulo three.
-/

namespace TernaryProduct

open Matrix Module Finset
open scoped Classical

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem inequalities (A : Matrix I J (ZMod 3))
    (hI : Function.Injective A.row) (hJ : Function.Injective A.col) :
    let E := ∑ i, (A.map sin3).row i ⬝ᵥ (A.map sin3).row i
    let p := (Fintype.card I : ℝ) * Fintype.card J
    3 * E ≤ 4 * ((A.map sin3).rank : ℝ) * (3 : ℝ)^A.rank ∧
      (2 * p - 3 * E)^2 ≤ 4 * (3 : ℝ)^A.rank * p := by
  let W := Submodule.span (ZMod 3) (Set.range A.row)
  let _ : Fintype W := Fintype.ofFinite _
  have size : (Fintype.card W : ℝ) = (3 : ℝ)^A.rank := by
    have h : Fintype.card W = 3 ^ A.rank := by
      rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
      exact congrArg (fun n : ℕ => 3 ^ n) A.finrank_span_range_row
    exact_mod_cast h
  let u : I → W := fun i => ⟨A.row i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hu : Function.Injective u := fun _ _ he => hI (congrArg Subtype.val he)
  let f : J → W →+ ZMod 3 := fun j =>
    ((LinearMap.proj j).comp W.subtype).toAddMonoidHom
  have hf : Function.Injective f := by
    intro i j he
    apply hJ
    ext k
    exact DFunLike.congr_fun he (u k)
  have hsin (x : J → ℝ) :
      ∑ i, ((A.map sin3).row i ⬝ᵥ x)^2 ≤
        4 * (Fintype.card W : ℝ) / 3 * (x ⬝ᵥ x) := by
    exact (restrict_sum hu (fun v => ((fun j => sin3 (f j v)) ⬝ᵥ x)^2)
      (fun _ => sq_nonneg _)).trans (sin_test f hf x)
  have e := energy (A.map sin3).row (4 * (Fintype.card W : ℝ) / 3) (by positivity) hsin
  rw [Matrix.finrank_span_range_row, size] at e
  constructor
  · linarith only [e]
  · let z := fun i => ∑ j, cos3 (A i j)
    let one : J → ℝ := fun _ => 1
    have hc : (∑ i, (z i)^2) ≤ 4 * (Fintype.card W : ℝ) * Fintype.card J := by
      have hc0 := (restrict_sum hu (fun v => ((fun j => cos3 (f j v)) ⬝ᵥ one)^2)
        (fun _ => sq_nonneg _)).trans (cos_test f hf one)
      have he (i : I) (j : J) : f j (u i) = A i j := rfl
      simpa only [z, dotProduct, one, he, mul_one, sum_const, card_univ,
        nsmul_eq_mul] using hc0
    rw [size] at hc
    have cs : (∑ i, z i)^2 ≤ (Fintype.card I : ℝ) * ∑ i, (z i)^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) z
    have id : (∑ i, z i) = 2 * ((Fintype.card I : ℝ) * Fintype.card J)
        - 3 * ∑ i, (A.map sin3).row i ⬝ᵥ (A.map sin3).row i := by
      simp only [z, relate, dotProduct, row_apply, map_apply, sq, Finset.sum_sub_distrib,
        Finset.sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [← id]
    apply cs.trans
    apply (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (Fintype.card I))).trans
    exact le_of_eq (by ring)

private theorem combine (p e r n : ℝ) (hr : 0 ≤ r) (hn : 0 < n)
    (h : 3 * e ≤ 4 * r * n) (g : (2 * p - 3 * e)^2 ≤ 4 * n * p) :
    p ≤ (2 * r + (1 + Real.sqrt (1 + 8*r)) / 2) * n := by
  let t := Real.sqrt (1 + 8*r)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = 1 + 8*r := Real.sq_sqrt (by positivity)
  apply le_of_not_gt
  intro hbad
  have gap : (4*r + 1 + t) * n < 2 * p := by
    change (2*r + (1+t)/2)*n < p at hbad
    linarith only [hbad]
  have pos : 0 < 2*p - 4*r*n := by nlinarith only [gap, hn, mul_nonneg ht hn.le]
  have bad : (2*p - 4*r*n)^2 ≤ 4*n*p := by
    apply le_trans _ g
    exact pow_le_pow_left₀ pos.le (by linarith only [h]) 2
  have hp : t*n < 2*p - (4*r + 1)*n := by linarith only [gap]
  have strict := mul_pos (sub_pos.mpr hp)
    (show 0 < 2*p - (4*r + 1)*n + t*n by linarith only [hp, mul_nonneg ht hn.le])
  linarith only [show (2*p - (4*r + 1)*n - t*n) * (2*p - (4*r + 1)*n + t*n)
      ≤ 0 by
        linear_combination bad - n^2 * ht2, strict]

/-- Ternary product inequality with the sharper exponent given by the rank modulo three. -/
theorem product_mod (A : Matrix I J (ZMod 3))
    (hI : Function.Injective A.row) (hJ : Function.Injective A.col) :
    (Fintype.card I : ℝ) * Fintype.card J ≤
      (2 * ((A.map sin3).rank : ℝ) + (1 + Real.sqrt (1 + 8 * ((A.map sin3).rank : ℝ))) / 2) *
        (3 : ℝ)^A.rank := by
  have h := inequalities A hI hJ
  exact combine _ _ _ _ (by positivity) (by positivity) h.1 h.2

/-- Real product bound for every reduced table on the three integer levels. -/
theorem product (A : Matrix I J ℤ) (hI : Function.Injective A.row) (hJ : Function.Injective A.col)
    (ternary : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) :
    let r := (A.map (Int.castRingHom ℝ)).rank
    (Fintype.card I : ℝ) * Fintype.card J ≤
      (2 * (r : ℝ) + (1 + Real.sqrt (1 + 8 * (r : ℝ))) / 2) * (3 : ℝ)^r := by
  let B := A.map (Int.castRingHom (ZMod 3))
  have cast (i : I) (j : J) : sin3 (B i j) = (A i j : ℝ) := by
    have h : B i j = (A i j : ZMod 3) := rfl
    rw [h]
    rcases ternary i j with hm | hm | hm
    · rw [hm, Int.cast_neg, Int.cast_one, Int.cast_neg, Int.cast_one]
      exact sin_neg_one
    · rw [hm, Int.cast_zero, Int.cast_zero]
      exact sin_zero
    · rw [hm, Int.cast_one, Int.cast_one]
      exact sin_one
  have rows : Function.Injective B.row := by
    intro i j h
    apply hI
    ext k
    apply Int.cast_injective (α := ℝ)
    rw [row_apply, row_apply, ← cast, ← cast]
    exact congrArg sin3 (congrFun h k)
  have cols : Function.Injective B.col := by
    intro i j h
    apply hJ
    ext k
    apply Int.cast_injective (α := ℝ)
    rw [col_apply, col_apply, ← cast, ← cast]
    exact congrArg sin3 (congrFun h k)
  have he : B.map sin3 = A.map (Int.castRingHom ℝ) := by
    ext i j
    exact cast i j
  have bound := product_mod B rows cols
  rw [he] at bound
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (reduce_le A)

end
end TernaryProduct
