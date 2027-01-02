module

public import Review.ExpansionSuppMoreProof.SharesDefs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-! # The share of a triple increases with the bias -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore

open FiniteMath.Verification.ExpansionSuppShares

theorem substitution (t : ℝ) : threshold t = curve (Real.exp (8*t)) := by
  have hs : √(Real.exp (8*t)) = Real.exp (4*t) := by
    rw [show 8*t = 4*t + 4*t by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  have h1 : Real.exp (12*t) = Real.exp (4*t) ^ 3 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h2 : Real.exp (8*t) = Real.exp (4*t) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h3 : Real.exp (-4*t) = (Real.exp (4*t))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  have h4 : Real.exp (-(4*t)) = (Real.exp (4*t))⁻¹ := Real.exp_neg _
  have hp := Real.exp_pos (4*t)
  rw [threshold, curve, hs, Real.cosh_eq, h1, h2, h3, h4]
  field_simp
  norm_num

theorem derivative {u : ℝ} (hu : 0 < u) :
    HasDerivAt curve (2 * ((u-1) * (u^2+6*u-3)) / (3 * √u * (u+1)^3)) u ∧
      (1 < u → 0 < (u-1) * (u^2+6*u-3)) := by
  constructor
  · have hs : 0 < √u := Real.sqrt_pos.mpr hu
    have hq : √u ^ 2 = u := Real.sq_sqrt hu.le
    have h1 : HasDerivAt (fun u : ℝ => 4 * √u) (4 * (1 / (2 * √u))) u :=
      (Real.hasDerivAt_sqrt hu.ne').const_mul 4
    have h2 : HasDerivAt (fun u : ℝ => u^2 + 3) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const 3
    have h3 : HasDerivAt (fun u : ℝ => 3 * (u+1)^2) (3 * (2 * (u+1))) u := by
      simpa using (((hasDerivAt_id u).add_const 1).pow 2).const_mul 3
    have h := (h1.mul h2).div h3 (by positivity)
    refine h.congr_deriv ?_
    have h0 : u + 1 ≠ 0 := by positivity
    simp only [Pi.mul_apply]
    field_simp
    rw [hq]
    ring
  · intro h
    exact mul_pos (by linarith) (by nlinarith)

theorem curve_mono : StrictMonoOn curve (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) (fun u hu => ?_) fun u hu => ?_
  · exact (derivative (zero_lt_one.trans_le hu)).1.continuousAt.continuousWithinAt
  · rw [interior_Ici] at hu
    have hu : 1 < u := hu
    have h0 : 0 < u := by linarith
    rw [(derivative h0).1.deriv]
    have := (derivative h0).2 hu
    have := Real.sqrt_pos.mpr h0
    positivity

theorem threshold_mono : StrictMonoOn threshold (Set.Ici 0) := by
  intro s hs t ht h
  have hs : (0:ℝ) ≤ s := hs
  have ht : (0:ℝ) ≤ t := ht
  rw [substitution, substitution]
  exact curve_mono (Real.one_le_exp (by linarith)) (Real.one_le_exp (by linarith))
    (Real.exp_lt_exp.mpr (by linarith))

theorem threshold_pos (t : ℝ) : 0 < threshold t := by
  have := Real.cosh_pos (4*t)
  unfold threshold
  positivity

theorem growth {q : ℝ} (hq : 0 < q) : StrictMonoOn (share q) (Set.Ici 0) := by
  intro s hs t ht h
  have h := threshold_mono hs ht h
  have h1 := threshold_pos s
  have h2 := threshold_pos t
  unfold share
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem threshold_zero : threshold 0 = 4/3 := by
  norm_num [threshold]

theorem share_iff {q t : ℝ} (hq : 0 < q) : 1/2 < share q t ↔ q < threshold t := by
  have h1 := threshold_pos t
  unfold share
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  constructor <;> intro h <;> linarith

theorem set_eq (t : ℝ) : {q | 0 < q ∧ 1/2 < share q t} = Set.Ioo 0 (threshold t) := by
  ext q
  exact and_congr_right fun h => share_iff h

theorem region : (∀ q, 0 < q → (share q 0 = 1/2 ↔ q = 4/3)) ∧
    (∀ t, {q | 0 < q ∧ 1/2 < share q t} = Set.Ioo 0 (threshold t)) ∧
    ∀ s t, 0 ≤ s → s < t →
      {q | 0 < q ∧ 1/2 < share q s} ⊂ {q | 0 < q ∧ 1/2 < share q t} := by
  refine ⟨fun q hq => ?_, set_eq, fun s t hs h => ?_⟩
  · rw [share, threshold_zero, div_eq_div_iff (by positivity) (by norm_num)]
    constructor <;> intro h <;> linarith
  · rw [set_eq, set_eq]
    have hlt := threshold_mono hs (hs.trans h.le) h
    refine ⟨Set.Ioo_subset_Ioo_right hlt.le, fun hc => ?_⟩
    exact lt_irrefl _ (hc ⟨threshold_pos s, hlt⟩).2

end FiniteMath.Boundary.Expansion.SuppMore
end
