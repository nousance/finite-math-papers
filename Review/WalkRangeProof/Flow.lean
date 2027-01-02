module

public import Review.WalkRangeProof.Factor
public import Review.WalkRangeProof.Torus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# A decreasing integral along a path of factors

Each column i carries the factor 1 − a t/2 − b t², where t is the squared sine of its
angle. As a decreases, b may move with a at a rate chosen for that column. If a scalar
inequality holds for every column, a^k times the square of the integral of the product
decreases in a. Here k is the rank and the diagonal entries of the projection onto the
real row space enter the scalar inequality.
-/

noncomputable section
namespace LazyWalk.Range

open MeasureTheory Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ}

lemma prod_hasDerivAt {f : ι → ℝ → ℝ} {f' : ι → ℝ} {z : ℝ}
    (h : ∀ i, HasDerivAt (f i) (f' i) z) (hf : ∀ i, f i z ≠ 0) :
    HasDerivAt (fun x => ∏ i, f i x) ((∏ i, f i z) * ∑ i, f' i / f i z) z := by
  have hd := HasDerivAt.fun_finsetProd (u := univ) (fun i _ => h i)
  refine hd.congr_deriv ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, ← mul_prod_erase univ (fun j => f j z) (mem_univ i)]
  field_simp [hf i]

/-- A symmetric idempotent matrix satisfies 4⟨v, P d⟩ ≤ ‖v + d‖². -/
lemma projection_bound {P : Matrix ι ι ℝ} (hs : Pᵀ = P) (hi : P * P = P) (v d : ι → ℝ) :
    4 * ∑ j, v j * ∑ i, P i j * d i ≤ ∑ i, (v i + d i) ^ 2 := by
  have hq (w : ι → ℝ) : w ⬝ᵥ P *ᵥ w = (P *ᵥ w) ⬝ᵥ (P *ᵥ w) := by
    rw [dotProduct_mulVec (P *ᵥ w) P w, ← mulVec_transpose, hs, mulVec_mulVec, hi,
      dotProduct_comm]
  have hpos (w : ι → ℝ) : 0 ≤ (P *ᵥ w) ⬝ᵥ (P *ᵥ w) :=
    sum_nonneg fun i _ => mul_self_nonneg _
  have hle (w : ι → ℝ) : (P *ᵥ w) ⬝ᵥ (P *ᵥ w) ≤ w ⬝ᵥ w := by
    have h : 0 ≤ (w - P *ᵥ w) ⬝ᵥ (w - P *ᵥ w) := sum_nonneg fun i _ => mul_self_nonneg _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (P *ᵥ w) w, hq w] at h
    linarith
  have hsym (x y : ι → ℝ) : x ⬝ᵥ P *ᵥ y = y ⬝ᵥ P *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  have he : ∑ j, v j * ∑ i, P i j * d i = v ⬝ᵥ P *ᵥ d := by
    refine sum_congr rfl fun j _ => ?_
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show P i j = P j i from congrFun (congrFun hs j) i]
  have h₁ : (v + d) ⬝ᵥ P *ᵥ (v + d) = v ⬝ᵥ P *ᵥ v + 2 * (v ⬝ᵥ P *ᵥ d) + d ⬝ᵥ P *ᵥ d := by
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym d v]
    ring
  have h₂ : (v - d) ⬝ᵥ P *ᵥ (v - d) = v ⬝ᵥ P *ᵥ v - 2 * (v ⬝ᵥ P *ᵥ d) + d ⬝ᵥ P *ᵥ d := by
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym d v]
    ring
  have h₃ := hle (v + d)
  have h₄ := hpos (v - d)
  rw [← hq] at h₃ h₄
  rw [he]
  have h₅ : (v + d) ⬝ᵥ (v + d) = ∑ i, (v i + d i) ^ 2 :=
    sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  linarith

/-- The matrix P projects onto the real row space of the columns c, and its j-th
column is the pairing of the columns with the direction U j. -/
structure RowSpace (c : ι → Fin n → ℤ) (P : Matrix ι ι ℝ) (U : ι → Fin n → ℝ) (k : ℕ) : Prop where
  symm : Pᵀ = P
  idem : P * P = P
  trace : ∑ i, P i i = k
  entry : ∀ i j, P i j = pair (c i) (U j)

variable {c : ι → Fin n → ℤ} {P : Matrix ι ι ℝ} {U : ι → Fin n → ℝ} {k : ℕ}

lemma fac_deriv (a b : ℝ) (e : Fin n → ℤ) (θ : T n) (u : Fin n → ℝ) :
    HasDerivAt (fun z => fac a b (tt e (θ + sh u z)))
      (-(pair e u * yy e θ * (a + 4 * b * tt e θ))) 0 := by
  have h := tt_deriv e θ u
  have h₀ : tt e (θ + sh u 0) = tt e θ := by rw [sh_zero, add_zero]
  have hd := (((h.const_mul a).div_const 2).const_sub 1).sub ((h.pow 2).const_mul b)
  refine hd.congr_deriv ?_
  simp only [h₀]
  push_cast
  ring

/-- Value of the flow term of one column. -/
private lemma slack_div {a l b b' κ t y : ℝ} (h : Slack a l b b' κ) (ha : 0 < a) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hy : y ^ 2 = t * (1 - t)) (hF : 0 < fac a b t) :
    l * (1 - ((1 - 2 * t) * num a κ t * fac a b t + 2 * t * (1 - t) *
        ((2 * a / 3 - a ^ 2 / 2 + 2 * κ * t) * fac a b t + num a κ t * (a / 2 + 2 * b * t))) /
        (a * fac a b t ^ 2)) +
      (a * (y * num a κ t / (a * fac a b t)) + y * (a + 4 * b * t) / fac a b t) ^ 2 / (4 * a) ≤
      (a * t + 2 * a * b' * t ^ 2) / fac a b t := by
  have hs := h t ht ht'
  set F := fac a b t
  set Q := num a κ t
  have e₁ : (a * (y * Q / (a * F)) + y * (a + 4 * b * t) / F) ^ 2 / (4 * a) =
      t * (1 - t) * (Q + a + 4 * b * t) ^ 2 / (4 * a * F ^ 2) := by
    rw [← hy]
    field_simp
    ring
  rw [e₁, ← sub_nonneg]
  have e₂ : (a * t + 2 * a * b' * t ^ 2) / F - (l * (1 - ((1 - 2 * t) * Q * F +
      2 * t * (1 - t) * ((2 * a / 3 - a ^ 2 / 2 + 2 * κ * t) * F + Q * (a / 2 + 2 * b * t))) /
        (a * F ^ 2)) + t * (1 - t) * (Q + a + 4 * b * t) ^ 2 / (4 * a * F ^ 2)) =
      (4 * a * (a * t + 2 * a * b' * t ^ 2) * F -
        (4 * l * (a * F ^ 2 - (1 - 2 * t) * Q * F - 2 * t * (1 - t) *
          ((2 * a / 3 - a ^ 2 / 2 + 2 * κ * t) * F + Q * (a / 2 + 2 * b * t))) +
          t * (1 - t) * (Q + a + 4 * b * t) ^ 2)) / (4 * a * F ^ 2) := by
    field_simp
    ring
  rw [e₂]
  exact div_nonneg (sub_nonneg.mpr hs) (by positivity)

/-- The weighted mean of the flow terms is at least the rank. -/
theorem mean_flow (hP : RowSpace c P U k) {a : ℝ} (ha : 0 < a) (b b' κ : ι → ℝ)
    (hF : ∀ i t, 0 ≤ t → t ≤ 1 → 0 < fac a (b i) t)
    (hs : ∀ i, Slack a (P i i) (b i) (b' i) (κ i)) :
    (k : ℝ) * ∫ θ, ∏ i, fac a (b i) (tt (c i) θ) ≤
      ∫ θ, (∏ i, fac a (b i) (tt (c i) θ)) *
        ∑ i, (a * tt (c i) θ + 2 * a * b' i * tt (c i) θ ^ 2) / fac a (b i) (tt (c i) θ) := by
  let F := fun i θ => fac a (b i) (tt (c i) θ)
  let Q := fun i θ => num a (κ i) (tt (c i) θ)
  let w := fun θ => ∏ i, F i θ
  let v := fun i θ => yy (c i) θ * Q i θ / (a * F i θ)
  let d := fun i θ => yy (c i) θ * (a + 4 * b i * tt (c i) θ) / F i θ
  let vp := fun i θ => ((1 - 2 * tt (c i) θ) * Q i θ * F i θ + 2 * tt (c i) θ * (1 - tt (c i) θ) *
    ((2 * a / 3 - a ^ 2 / 2 + 2 * κ i * tt (c i) θ) * F i θ +
      Q i θ * (a / 2 + 2 * b i * tt (c i) θ))) / (a * F i θ ^ 2)
  have hFp (i θ) : 0 < F i θ := hF i _ (tt_nonneg _ _) (tt_le_one _ _)
  have cF (i) : Continuous (F i) := by unfold F fac; fun_prop
  have cQ (i) : Continuous (Q i) := by unfold Q num; fun_prop
  have cw : Continuous w := continuous_finsetProd _ fun i _ => cF i
  have cv (i) : Continuous (v i) :=
    ((continuous_yy _).mul (cQ i)).div (continuous_const.mul (cF i))
      fun θ => (mul_pos ha (hFp i θ)).ne'
  have cd (i) : Continuous (d i) :=
    Continuous.div (by fun_prop) (cF i) fun θ => (hFp i θ).ne'
  have cvp (i) : Continuous (vp i) := by
    refine Continuous.div ?_ (continuous_const.mul ((cF i).pow 2))
      fun θ => (mul_pos ha (pow_pos (hFp i θ) 2)).ne'
    have := cF i
    have := cQ i
    fun_prop
  have hj (j : ι) : ∫ θ, w θ * (P j j * vp j θ - v j θ * ∑ i, P i j * d i θ) = 0 := by
    refine ibp (G := fun θ => v j θ * w θ) ((cv j).mul cw) ?_ (U j) ?_
    · exact cw.mul ((continuous_const.mul (cvp j)).sub ((cv j).mul
        (continuous_finsetSum _ fun i _ => continuous_const.mul (cd i))))
    intro θ
    have h0 : θ + sh (U j) 0 = θ := by rw [sh_zero, add_zero]
    have dF (i) : HasDerivAt (fun z => F i (θ + sh (U j) z)) (-(P i j * (F i θ * d i θ))) 0 := by
      refine (fac_deriv a (b i) (c i) θ (U j)).congr_deriv ?_
      rw [hP.entry i j]
      unfold d
      field_simp [(hFp i θ).ne']
    have dw : HasDerivAt (fun z => w (θ + sh (U j) z)) (-(w θ * ∑ i, P i j * d i θ)) 0 := by
      have h := prod_hasDerivAt dF (fun i => (hFp i _).ne')
      refine h.congr_deriv ?_
      simp only [h0]
      rw [← mul_neg, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      field_simp [(hFp i θ).ne']
    have dt := tt_deriv (c j) θ (U j)
    have dQ : HasDerivAt (fun z => Q j (θ + sh (U j) z))
        (2 * P j j * yy (c j) θ * (2 * a / 3 - a ^ 2 / 2 + 2 * κ j * tt (c j) θ)) 0 := by
      have h := ((dt.const_mul (2 * a / 3 - a ^ 2 / 2)).const_add a).add ((dt.pow 2).const_mul (κ j))
      refine h.congr_deriv ?_
      simp only [h0, ← hP.entry j j]
      push_cast
      ring
    have dv : HasDerivAt (fun z => v j (θ + sh (U j) z)) (P j j * vp j θ) 0 := by
      have h := ((yy_deriv (c j) θ (U j)).mul dQ).div ((dF j).const_mul a)
        (by simp only [h0]; exact (mul_pos ha (hFp j θ)).ne')
      refine h.congr_deriv ?_
      simp only [h0, ← hP.entry j j, Pi.mul_apply]
      have hy := yy_sq (c j) θ
      have hn := (hFp j θ).ne'
      unfold vp d
      field_simp
      linear_combination P j j * (6 * (2 * a / 3 - a ^ 2 / 2 + 2 * κ j * tt (c j) θ) * F j θ +
        6 * Q j θ * (a / 2 + 2 * b j * tt (c j) θ)) * hy
    refine (dv.mul dw).congr_deriv ?_
    simp only [h0]
    ring
  have hsum : ∫ θ, w θ * ∑ j, (P j j * vp j θ - v j θ * ∑ i, P i j * d i θ) = 0 := by
    have he (θ) : w θ * ∑ j, (P j j * vp j θ - v j θ * ∑ i, P i j * d i θ) =
        ∑ j, w θ * (P j j * vp j θ - v j θ * ∑ i, P i j * d i θ) := mul_sum ..
    simp only [he]
    rw [integral_finsetSum]
    · exact sum_eq_zero fun j _ => hj j
    · intro j _
      exact integrable_cont (cw.mul ((continuous_const.mul (cvp j)).sub ((cv j).mul
        (continuous_finsetSum _ fun i _ => continuous_const.mul (cd i)))))
  have hpoint (θ) : w θ * (k : ℝ) + w θ * -∑ j, (P j j * vp j θ - v j θ * ∑ i, P i j * d i θ) ≤
      w θ * ∑ i, (a * tt (c i) θ + 2 * a * b' i * tt (c i) θ ^ 2) / F i θ := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => (hFp i θ).le)
    have h₁ := sum_le_sum fun i (_ : i ∈ univ) => slack_div (hs i) ha (tt_nonneg (c i) θ)
      (tt_le_one (c i) θ) (yy_sq (c i) θ) (hFp i θ)
    have h₂ := projection_bound hP.symm hP.idem (fun i => a * v i θ) (fun i => d i θ)
    have h₃ : 4 * ∑ j, a * v j θ * ∑ i, P i j * d i θ =
        4 * a * ∑ j, v j θ * ∑ i, P i j * d i θ := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [h₃] at h₂
    have h₄ : ∑ j, v j θ * ∑ i, P i j * d i θ ≤ ∑ i, (a * v i θ + d i θ) ^ 2 / (4 * a) := by
      rw [← sum_div, le_div_iff₀ (by positivity)]
      linarith
    rw [sum_add_distrib] at h₁
    have h₅ : ∑ i, P i i * (1 - vp i θ) = k - ∑ i, P i i * vp i θ := by
      rw [← hP.trace, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [sum_sub_distrib]
    have h₆ : ∑ i, P i i * (1 - vp i θ) + ∑ i, (a * v i θ + d i θ) ^ 2 / (4 * a) ≤
      ∑ i, (a * tt (c i) θ + 2 * a * b' i * tt (c i) θ ^ 2) / F i θ := h₁
    linarith
  have cS : Continuous fun θ => ∑ i, (a * tt (c i) θ + 2 * a * b' i * tt (c i) θ ^ 2) / F i θ :=
    continuous_finsetSum _ fun i _ => Continuous.div (by fun_prop) (cF i) fun θ => (hFp i θ).ne'
  have cB : Continuous fun θ => ∑ j, (P j j * vp j θ - v j θ * ∑ i, P i j * d i θ) :=
    continuous_finsetSum _ fun j _ => (continuous_const.mul (cvp j)).sub ((cv j).mul
      (continuous_finsetSum _ fun i _ => continuous_const.mul (cd i)))
  have cwB : Continuous fun θ => w θ * -∑ j, (P j j * vp j θ - v j θ * ∑ i, P i j * d i θ) :=
    cw.mul cB.neg
  have hm := integral_le (f := fun θ => w θ * (k : ℝ) + w θ * -∑ j, (P j j * vp j θ -
    v j θ * ∑ i, P i j * d i θ)) ((cw.mul continuous_const).add cwB) (cw.mul cS) hpoint
  rw [integral_plus (f := fun θ => w θ * (k : ℝ)) (cw.mul continuous_const) cwB,
    integral_mul_const] at hm
  have hneg : ∫ θ, w θ * -∑ j, (P j j * vp j θ - v j θ * ∑ i, P i j * d i θ) = 0 := by
    simp only [mul_neg, integral_neg, hsum, neg_zero]
  rw [hneg, add_zero, mul_comm] at hm
  exact hm

end LazyWalk.Range
