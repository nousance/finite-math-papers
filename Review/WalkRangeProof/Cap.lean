module

public import Review.WalkRangeProof.Flow

@[expose] public section

/-!
# Bounding a diagonal entry of the projection

Weight the torus by the product of the factors at the upper end of the path. Suppose
that deleting one factor increases the integral by little. The angle of that column is
then concentrated near zero. Two integrations by parts, as in the proof of the
Cramér–Rao inequality, bound the diagonal entry of the projection for that column.
-/

noncomputable section
namespace LazyWalk.Range

open MeasureTheory Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {c : ι → Fin n → ℤ} {P : Matrix ι ι ℝ}
  {U : ι → Fin n → ℝ} {k : ℕ}

/-- The quotient rule behind the derivative of the logarithmic slope. -/
private lemma bend_calc {p t y : ℝ} (hH : top t ≠ 0) (hy : y ^ 2 = t * (1 - t)) :
    ((p * (1 - 2 * t) * (1 + t / 2) + y * (2 * p * y / 2)) * top t -
      y * (1 + t / 2) * -(p * (top t * (y * (1 + t / 2) / top t)))) / top t ^ 2 = p * bend t := by
  unfold bend
  rw [mul_div_cancel₀ _ hH, div_eq_iff (pow_ne_zero 2 hH)]
  have he : p * (((1 - 2 * t) * (1 + t / 2) + t * (1 - t)) / top t +
      t * (1 - t) * (1 + t / 2) ^ 2 / top t ^ 2) * top t ^ 2 =
      p * (((1 - 2 * t) * (1 + t / 2) + t * (1 - t)) * top t + t * (1 - t) * (1 + t / 2) ^ 2) := by
    field_simp
  rw [he]
  linear_combination (p * top t + p * (1 + t / 2) ^ 2) * hy

theorem diagonal_cap (hP : RowSpace c P U k) (i₀ : ι) {a L m : ℝ} {g : Fin 4 → ℝ} (ha : 0 < a)
    (ha' : a < 4) (hL : 0 < L) (hm : 0 ≤ m) (cert : CapCert a L m g)
    (hdel : ∫ θ : T n, ∏ j ∈ univ.erase i₀, top (tt (c j) θ) ≤
      4 / (4 - a) * ∫ θ : T n, ∏ j, top (tt (c j) θ)) :
    P i₀ i₀ ≤ L * a := by
  rcases le_or_gt (P i₀ i₀) 0 with h | hl
  · exact h.trans (by positivity)
  set l := P i₀ i₀
  let u := U i₀
  let h := fun j θ => top (tt (c j) θ)
  let w := fun θ : T n => ∏ j, h j θ
  let Z := fun θ : T n => g 0 + g 1 * tt (c i₀) θ + g 2 * tt (c i₀) θ ^ 2 + g 3 * tt (c i₀) θ ^ 3
  let Z' := fun θ : T n => g 1 + 2 * g 2 * tt (c i₀) θ + 3 * g 3 * tt (c i₀) θ ^ 2
  let ζ := fun θ => yy (c i₀) θ * Z θ / a
  let ζp := fun θ => ((1 - 2 * tt (c i₀) θ) * Z θ +
    2 * tt (c i₀) θ * (1 - tt (c i₀) θ) * Z' θ) / a
  let d := fun j θ => yy (c j) θ * (1 + tt (c j) θ / 2) / h j θ
  let A := fun θ => ∑ j, P j i₀ * d j θ
  let B := fun θ => ∑ j, P j i₀ ^ 2 * bend (tt (c j) θ)
  have hp (j θ) : 0 < h j θ := top_pos (tt_nonneg _ _) (tt_le_one _ _)
  have cT : Continuous top := by unfold top fac; fun_prop
  have ch (j) : Continuous (h j) := cT.comp (continuous_tt (c j))
  have cw : Continuous w := continuous_finsetProd _ fun j _ => ch j
  have cζ : Continuous ζ := by unfold ζ Z; fun_prop
  have cζp : Continuous ζp := by unfold ζp Z Z'; fun_prop
  have cd (j) : Continuous (d j) := Continuous.div (by fun_prop) (ch j) fun θ => (hp j θ).ne'
  have cA : Continuous A := continuous_finsetSum _ fun j _ => continuous_const.mul (cd j)
  have cbend (j) : Continuous fun θ => bend (tt (c j) θ) := by
    unfold bend
    exact (Continuous.div (by fun_prop) (ch j) fun θ => (hp j θ).ne').add
      (Continuous.div (by fun_prop) ((ch j).pow 2) fun θ => (pow_pos (hp j θ) 2).ne')
  have cB : Continuous B := continuous_finsetSum _ fun j _ => continuous_const.mul (cbend j)
  have h0 (θ : T n) : θ + sh u 0 = θ := by rw [sh_zero, add_zero]
  have dh (θ : T n) (j) : HasDerivAt (fun z => h j (θ + sh u z)) (-(P j i₀ * (h j θ * d j θ))) 0 := by
    refine (fac_deriv 1 (1 / 8) (c j) θ u).congr_deriv ?_
    rw [hP.entry j i₀]
    unfold d
    field_simp [(hp j θ).ne']
    ring
  have dw (θ : T n) : HasDerivAt (fun z => w (θ + sh u z)) (-(w θ * A θ)) 0 := by
    refine (prod_hasDerivAt (dh θ) (fun j => (hp j _).ne')).congr_deriv ?_
    simp only [h0]
    rw [← mul_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    field_simp [(hp j θ).ne']
  have dζ (θ : T n) : HasDerivAt (fun z => ζ (θ + sh u z)) (l * ζp θ) 0 := by
    have dt := tt_deriv (c i₀) θ u
    have dZ := (((dt.const_mul (g 1)).const_add (g 0)).add ((dt.pow 2).const_mul (g 2))).add
      ((dt.pow 3).const_mul (g 3))
    refine (((yy_deriv (c i₀) θ u).mul dZ).div_const a).congr_deriv ?_
    simp only [h0, ← hP.entry i₀ i₀, Pi.add_apply, Pi.pow_apply, u]
    push_cast
    unfold ζp Z Z'
    linear_combination (2 * l * (g 1 + 2 * g 2 * tt (c i₀) θ + 3 * g 3 * tt (c i₀) θ ^ 2) / a) *
      yy_sq (c i₀) θ
  have dd (θ : T n) (j) : HasDerivAt (fun z => d j (θ + sh u z)) (P j i₀ * bend (tt (c j) θ)) 0 := by
    have h₁ := ((yy_deriv (c j) θ u).mul (((tt_deriv (c j) θ u).div_const 2).const_add 1)).div
      (dh θ j) (by simp only [h0]; exact (hp j θ).ne')
    refine h₁.congr_deriv ?_
    simp only [h0, ← hP.entry j i₀, Pi.mul_apply, u]
    exact bend_calc (hp j θ).ne' (yy_sq (c j) θ)
  have dA (θ : T n) : HasDerivAt (fun z => A (θ + sh u z)) (B θ) 0 := by
    have hs := HasDerivAt.fun_sum (u := univ) (fun j _ => (dd θ j).const_mul (P j i₀))
    refine hs.congr_deriv (sum_congr rfl fun j _ => ?_)
    ring
  have i₁ : ∫ θ, w θ * (l * ζp θ - ζ θ * A θ) = 0 := by
    refine ibp (G := fun θ => ζ θ * w θ) (cζ.mul cw)
      (cw.mul ((continuous_const.mul cζp).sub (cζ.mul cA))) u fun θ => ?_
    refine ((dζ θ).mul (dw θ)).congr_deriv ?_
    simp only [h0]
    ring
  have i₂ : ∫ θ, w θ * (B θ - A θ ^ 2) = 0 := by
    refine ibp (G := fun θ => A θ * w θ) (cA.mul cw) (cw.mul (cB.sub (cA.pow 2))) u fun θ => ?_
    refine ((dA θ).mul (dw θ)).congr_deriv ?_
    simp only [h0]
    ring
  have hrow : ∑ j, P j i₀ ^ 2 = l := by
    have h₁ := congrFun (congrFun hP.idem i₀) i₀
    rw [Matrix.mul_apply] at h₁
    refine Eq.trans ?_ h₁
    refine sum_congr rfl fun j _ => ?_
    rw [show P i₀ j = P j i₀ from congrFun (congrFun hP.symm j) i₀, sq]
  have hB (θ) : B θ ≤ 6 / 5 * l := by
    rw [← hrow, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_comm (6 / 5 : ℝ)]
    exact mul_le_mul_of_nonneg_left (bend_le (tt_nonneg _ _) (tt_le_one _ _)) (sq_nonneg _)
  have hw (θ) : 0 < w θ := prod_pos fun j _ => hp j θ
  have hW : 0 < ∫ θ, w θ := by
    have hlow (θ) : (3 / 8 : ℝ) ^ Fintype.card ι ≤ w θ := by
      rw [← card_univ, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => by norm_num) fun j _ => top_lower (tt_nonneg _ _) (tt_le_one _ _)
    have h₁ := integral_le continuous_const cw hlow
    rw [integral_constant] at h₁
    exact lt_of_lt_of_le (by positivity) h₁
  -- the upper bound from the two integrations by parts
  have up : l ^ 2 * ∫ θ, w θ * (2 * ζp θ - ζ θ ^ 2) ≤ 6 / 5 * l * ∫ θ, w θ := by
    have hpt (θ) : l ^ 2 * (w θ * (2 * ζp θ - ζ θ ^ 2)) ≤
        2 * l * (w θ * (l * ζp θ - ζ θ * A θ)) - w θ * (B θ - A θ ^ 2) + 6 / 5 * l * w θ := by
      have h₁ := mul_nonneg (hw θ).le (sub_nonneg.mpr (hB θ))
      have h₂ := mul_nonneg (hw θ).le (sq_nonneg (l * ζ θ - A θ))
      linarith
    have c₁ : Continuous fun θ => w θ * (l * ζp θ - ζ θ * A θ) :=
      cw.mul ((continuous_const.mul cζp).sub (cζ.mul cA))
    have c₂ : Continuous fun θ => w θ * (B θ - A θ ^ 2) := cw.mul (cB.sub (cA.pow 2))
    have c₃ : Continuous fun θ => w θ * (2 * ζp θ - ζ θ ^ 2) :=
      cw.mul ((continuous_const.mul cζp).sub (cζ.pow 2))
    have c₄ : Continuous fun θ => 2 * l * (w θ * (l * ζp θ - ζ θ * A θ)) := continuous_const.mul c₁
    have c₅ : Continuous fun θ => 6 / 5 * l * w θ := continuous_const.mul cw
    have c₆ : Continuous fun θ => 2 * l * (w θ * (l * ζp θ - ζ θ * A θ)) -
        w θ * (B θ - A θ ^ 2) := c₄.sub c₂
    have hi := integral_le (continuous_const.mul c₃) (c₆.add c₅) hpt
    have hv : ∫ θ, (2 * l * (w θ * (l * ζp θ - ζ θ * A θ)) - w θ * (B θ - A θ ^ 2) +
        6 / 5 * l * w θ) = 6 / 5 * l * ∫ θ, w θ := by
      rw [integral_plus c₆ c₅, integral_minus c₄ c₂, integral_const_mul,
        integral_const_mul, i₁, i₂]
      ring
    have hu : ∫ θ, l ^ 2 * (w θ * (2 * ζp θ - ζ θ ^ 2)) =
        l ^ 2 * ∫ θ, w θ * (2 * ζp θ - ζ θ ^ 2) := integral_const_mul ..
    have hi' : ∫ θ, l ^ 2 * (w θ * (2 * ζp θ - ζ θ ^ 2)) ≤
        ∫ θ, (2 * l * (w θ * (l * ζp θ - ζ θ * A θ)) - w θ * (B θ - A θ ^ 2) +
          6 / 5 * l * w θ) := hi
    rw [hu, hv] at hi'
    exact hi'
  -- the lower bound from the certificate and the deletion estimate
  have low : 6 / 5 / (L * a) * ∫ θ, w θ ≤ ∫ θ, w θ * (2 * ζp θ - ζ θ ^ 2) := by
    let e := fun θ : T n => ∏ j ∈ univ.erase i₀, h j θ
    have ce : Continuous e := continuous_finsetProd _ fun j _ => ch j
    have hpt (θ) : 6 / 5 / (L * a) * w θ + m / a ^ 2 * (4 / (4 - a) * w θ - e θ) ≤
        w θ * (2 * ζp θ - ζ θ ^ 2) := by
      have hwe : w θ = h i₀ θ * e θ := (mul_prod_erase univ (fun j => h j θ) (mem_univ i₀)).symm
      have he : 0 < e θ := prod_pos fun j _ => hp j θ
      have hc := cert (tt (c i₀) θ) (tt_nonneg _ _) (tt_le_one _ _)
      have h4 : 0 < 4 - a := by linarith
      rw [← sub_nonneg]
      have hid : w θ * (2 * ζp θ - ζ θ ^ 2) - (6 / 5 / (L * a) * w θ +
          m / a ^ 2 * (4 / (4 - a) * w θ - e θ)) = e θ / (a ^ 2 * (4 - a)) *
          (((4 - a) * (a * (2 * ((1 - 2 * tt (c i₀) θ) * Z θ + 2 * tt (c i₀) θ *
            (1 - tt (c i₀) θ) * Z' θ) - 6 / 5 / L) - tt (c i₀) θ * (1 - tt (c i₀) θ) * Z θ ^ 2) -
              4 * m) * h i₀ θ + m * (4 - a)) := by
        rw [hwe, ← yy_sq (c i₀) θ]
        unfold ζp ζ
        field_simp
        ring
      rw [hid]
      exact mul_nonneg (by positivity) hc
    have c₁ : Continuous fun θ => 6 / 5 / (L * a) * w θ := continuous_const.mul cw
    have c₂ : Continuous fun θ => 4 / (4 - a) * w θ := continuous_const.mul cw
    have c₃ : Continuous fun θ => m / a ^ 2 * (4 / (4 - a) * w θ - e θ) :=
      continuous_const.mul (c₂.sub ce)
    have hi : ∫ θ, (6 / 5 / (L * a) * w θ + m / a ^ 2 * (4 / (4 - a) * w θ - e θ)) ≤
        ∫ θ, w θ * (2 * ζp θ - ζ θ ^ 2) :=
      integral_le (c₁.add c₃) (cw.mul ((continuous_const.mul cζp).sub (cζ.pow 2))) hpt
    rw [integral_plus c₁ c₃, integral_const_mul, integral_const_mul, integral_minus c₂ ce,
      integral_const_mul] at hi
    have hn : 0 ≤ m / a ^ 2 * (4 / (4 - a) * (∫ θ, w θ) - ∫ θ, e θ) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hdel)
    linarith
  have hfin : l ^ 2 * (6 / 5 / (L * a) * ∫ θ, w θ) ≤ 6 / 5 * l * ∫ θ, w θ :=
    (mul_le_mul_of_nonneg_left low (sq_nonneg l)).trans up
  have h₁ : l * (l * (6 / 5 * (∫ θ, w θ) / (L * a))) ≤ l * (6 / 5 * ∫ θ, w θ) := by
    calc _ = l ^ 2 * (6 / 5 / (L * a) * ∫ θ, w θ) := by ring
      _ ≤ _ := hfin
      _ = _ := by ring
  have h₂ := le_of_mul_le_mul_left h₁ hl
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h₂
  have h₃ : (6 / 5 * ∫ θ, w θ) * l ≤ (6 / 5 * ∫ θ, w θ) * (L * a) := by linarith
  exact le_of_mul_le_mul_left h₃ (by positivity)

end LazyWalk.Range
