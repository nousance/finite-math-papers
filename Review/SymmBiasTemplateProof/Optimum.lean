module

public import Review.SymmBiasTemplateProof.Costs

@[expose] public section

/-! # The optimised costs and their difference -/

noncomputable section
namespace FiniteMath.SymmBias

/-- `I` is the least cost over `1 ≤ h ≤ t`. -/
def IsMin (c : ℕ → ℝ) (t : ℕ) (I : ℝ) : Prop :=
  (∃ h : ℕ, 1 ≤ h ∧ h ≤ t ∧ c h = I) ∧ ∀ h : ℕ, 1 ≤ h → h ≤ t → I ≤ c h

theorem tw_optimum {L D : ℝ} (hL : 0 < L) (hD : 0 < D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n t : ℕ) (I : ℝ), 1 ≤ t → t ≤ n → n ≤ 2*t → IsMin (twCost L D n t) t I →
      |I - (L*(n*(n-1)/2 - (t:ℝ)^2/2) + n*√n*((1-(t:ℝ)/n)*√(2*L*(t/n)*D)))| ≤ K*n := by
  obtain ⟨K, hK, h⟩ := min_bound (L+D) L (L/2) L (D/2) (by positivity) hL.le (by positivity)
    (by positivity) hL.le
  refine ⟨K, hK, fun n t I ht htn hnt hI => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast ht.trans htn
  have t0 : (0:ℝ) < t := by exact_mod_cast ht
  have r1 : (t:ℝ) ≤ n := by exact_mod_cast htn
  have r2 : (n:ℝ) ≤ 2*t := by exact_mod_cast hnt
  have key := h n t (L*(n*(n-1)/2 - (t:ℝ)^2/2)) (L*t) (D*((n:ℝ)-t)^2/2) I (twCost L D n t) ht htn hnt
    (by nlinarith) (by nlinarith) (by positivity)
    (by nlinarith [mul_nonneg hD.le (mul_nonneg t0.le (by linarith : 0 ≤ 2*(n:ℝ)-t))])
    (fun k h1 h2 => (tw_bounds hL.le hD.le htn h1 h2).2.1)
    (fun k h1 h2 => (tw_bounds hL.le hD.le htn h1 h2).2.2)
    (fun k h1 h2 => (tw_bounds hL.le hD.le htn h1 h2).1) hI.1 hI.2
  have e : 2*√(L*t*(D*((n:ℝ)-t)^2/2)) = n*√n*((1-(t:ℝ)/n)*√(2*L*(t/n)*D)) := by
    have s1 : 0 ≤ 1-(t:ℝ)/n := by rw [sub_nonneg, div_le_one n0]; exact r1
    have p : L*t*(D*((n:ℝ)-t)^2/2) = (n*(1-(t:ℝ)/n)/2)^2*(n*(2*L*(t/n)*D)) := by field_simp
    rw [p, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul n0.le]
    ring
  rwa [e] at key

theorem ind_optimum {L D : ℝ} (hL : 0 < L) (hD : 0 < D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n t : ℕ) (I : ℝ), 1 ≤ t → t ≤ n → n ≤ 2*t → IsMin (indCost L D n t) t I →
      |I - (L*(n*(n-1)/2 - (n*t/2 - (t:ℝ)^2/8)) + n*√n*((1-(t:ℝ)/n/2)*√(1-(t:ℝ)/n/2)*√(L*D)))| ≤ K*n := by
  obtain ⟨K, hK, h⟩ := min_bound (3*L+3*D) L (L/4) L (D/2) (by positivity) hL.le (by positivity)
    (by positivity) hL.le
  refine ⟨K, hK, fun n t I ht htn hnt hI => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast ht.trans htn
  have t0 : (0:ℝ) < t := by exact_mod_cast ht
  have r1 : (t:ℝ) ≤ n := by exact_mod_cast htn
  have r2 : (n:ℝ) ≤ 2*t := by exact_mod_cast hnt
  have key := h n t (L*(n*(n-1)/2 - (n*t/2 - (t:ℝ)^2/8))) (L*((n:ℝ)/2-t/4)) (D*((n:ℝ)-t/2)^2/2) I
    (indCost L D n t) ht htn hnt
    (by nlinarith) (by nlinarith) (by positivity)
    (by
      have : ((n:ℝ)-t/2)^2 ≤ n^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith)
    (fun k h1 h2 => (ind_bounds hL.le hD.le htn h1 h2).2.1)
    (fun k h1 h2 => (ind_bounds hL.le hD.le htn h1 h2).2.2)
    (fun k h1 h2 => (ind_bounds hL.le hD.le htn h1 h2).1) hI.1 hI.2
  have e : 2*√(L*((n:ℝ)/2-t/4)*(D*((n:ℝ)-t/2)^2/2)) =
      n*√n*((1-(t:ℝ)/n/2)*√(1-(t:ℝ)/n/2)*√(L*D)) := by
    have s1 : 0 ≤ 1-(t:ℝ)/n/2 := by
      have : (t:ℝ)/n ≤ 1 := (div_le_one n0).2 r1
      linarith
    have p : L*((n:ℝ)/2-t/4)*(D*((n:ℝ)-t/2)^2/2) =
        (n*(1-(t:ℝ)/n/2)/2)^2*(n*((1-(t:ℝ)/n/2)*(L*D))) := by field_simp; ring
    rw [p, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul n0.le,
      Real.sqrt_mul s1]
    ring
  rwa [e] at key

end FiniteMath.SymmBias
