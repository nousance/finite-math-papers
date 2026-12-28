module

public import Review.WalkDisplacementProof.DisplacementSlope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
From the polynomial bounds in Appendix B to the strict scalar inequalities.
The biased estimate here uses b = λ = r, the lower endpoint.
-/

namespace FiniteMath.WalkDisplacement
open Real
noncomputable section

/-- D of Appendix B with the logarithm of the quotient expanded. -/
def expandedD (c b lam : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  log (G c b t) - log (2*(1+c)^2) - b/(2*lam)*log (1-lam*t) -
  b*c/(2*((1+c)+1))*(T c b R t / G c b t ^ 2)

def D (c b lam : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  let s := 1+c
  log ((1-b*t/(2*s^2))/(1-lam*t)^(b/(2*lam))) -
    b*c*t*(1-t)/(2*(s+1))*(R t + 2*s/G c b t)^2

private theorem G_pos {c b t : ℝ} (hc : 0 ≤ c) (hb : b ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 < G c b t := by
  unfold G
  nlinarith [mul_le_of_le_one_left ht hb, sq_nonneg c]

private theorem L_pos {lam t : ℝ} (hl : 0 < lam) (hl' : lam < 1)
    (ht' : t ≤ 1) : 0 < 1-lam*t := by
  exact sub_pos.mpr ((mul_le_of_le_one_right hl.le ht').trans_lt hl')

theorem D_eq {c b lam : ℝ} (R : ℝ → ℝ) (t : ℝ) (hc : 0 ≤ c) (hb : b ≤ 1)
    (hl : 0 < lam) (hl' : lam < 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    D c b lam R t = expandedD c b lam R t := by
  have hg := G_pos hc hb ht ht'
  have hL := L_pos hl hl' ht'
  have h : 0 < 2*(1+c)^2 := by positivity
  have hq : 1-b*t/(2*(1+c)^2) = G c b t/(2*(1+c)^2) := by
    rw [G, sub_div, div_self h.ne']
  dsimp only [D, expandedD]
  rw [hq, log_div (div_pos hg h).ne' (rpow_pos_of_pos hL _).ne',
    log_div hg.ne' h.ne', log_rpow hL]
  unfold T
  field_simp

private theorem expandedD_deriv {c b lam : ℝ} {R : ℝ → ℝ} (t : ℝ)
    (hc : 0 ≤ c) (hb : b ≤ 1) (hl : 0 < lam) (hl' : lam < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : Differentiable ℝ R) :
    HasDerivAt (expandedD c b lam R)
      (b*(((1+c)+1)*(G c b t-2*(1-lam*t))*G c b t^2 -
        c*(1-lam*t)*(G c b t*deriv (T c b R) t+2*b*T c b R t)) /
        (2*((1+c)+1)*(1-lam*t)*G c b t^3)) t := by
  have hg := G_pos hc hb ht ht'
  have hL := L_pos hl hl' ht'
  have dg : HasDerivAt (G c b) (-b) t := by
    unfold G
    simpa using ((hasDerivAt_id' t).const_mul b).const_sub (2*(1+c)^2)
  have dl : HasDerivAt (fun z => 1-lam*z) (-lam) t := by
    simpa using ((hasDerivAt_id' t).const_mul lam).const_sub 1
  have dt : DifferentiableAt ℝ (T c b R) t := by unfold T G; fun_prop
  have dlog := ((dg.log hg.ne').sub_const (2*(1+c)^2).log).sub
    ((dl.log hL.ne').const_mul (b/(2*lam)))
  have dpen := (dt.hasDerivAt.div (dg.pow 2) (pow_ne_zero 2 hg.ne')).const_mul
    (b*c/(2*((1+c)+1)))
  apply (dlog.sub dpen).congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem displacement_strict {c b lam m : ℝ} {R : ℝ → ℝ}
    (hc : 0 ≤ c) (hb : b ≤ 1) (hl : 0 < lam) (hl' : lam < 1)
    (hr : ContDiff ℝ 2 R) (hr₀ : R 0 = 1)
    (hp : ∀ z, 0 < z → z ≤ 1 → 0 < cleared c b lam m R z)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    1+c < U c R t * exp (m * D c b lam R t) := by
  let f (z : ℝ) := U c R z * exp (m * expandedD c b lam R z)
  have dr := hr.differentiable (by norm_num)
  have dr' := (hr.deriv' (n := 1)).differentiable (by norm_num)
  have du : Differentiable ℝ (U c R) := by unfold U; fun_prop
  have df (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt f
      (exp (m * expandedD c b lam R z) * cleared c b lam m R z /
        (2*((1+c)+1)*(1-lam*z)*G c b z^3)) z := by
    have dD := expandedD_deriv z hc hb hl hl' hz.1 hz.2 dr
    apply ((du z).hasDerivAt.mul (dD.const_mul m).exp).congr_deriv
    have hg := G_pos hc hb hz.1 hz.2
    have hL := L_pos hl hl' hz.2
    dsimp only [cleared]
    field_simp
  have mono : StrictMonoOn f (Set.Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact continuousOn_of_forall_continuousAt fun z hz => (df z hz).continuousAt
    · rw [interior_Icc]
      intro z hz
      rw [(df z ⟨hz.1.le, hz.2.le⟩).deriv]
      have hg := G_pos hc hb hz.1.le hz.2.le
      have hL := L_pos hl hl' hz.2.le
      have h := hp z hz.1 hz.2.le
      positivity
  have h₀ : f 0 = 1+c := by simp [f, U, expandedD, G, T, hr₀]
  rw [D_eq R t hc hb hl hl' ht.le ht', ← h₀]
  exact mono (Set.left_mem_Icc.mpr zero_le_one) ⟨ht.le, ht'⟩ ht

private theorem fair_upper {c t : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : U c (fairR c) t ≤ 1+c := by
  have h := hasDerivAt_id' t
  have d : HasDerivAt (fairR c)
      (2/3+t+(5-31*c)*3*t^2/10+(23*c-9)*4*t^3/10) t := by
    apply ((((((h.const_mul 2).div_const 3).const_add 1).add
      ((h.pow 2).div_const 2)).add (((h.pow 3).const_mul (5-31*c)).div_const 10)).add
        (((h.pow 4).const_mul (23*c-9)).div_const 10)).congr_deriv
    simp
    ring
  let q₀ := 1/6-t/2+(121/10-9*t)*t^2
  let q₁ := 1/6+t*(106-167*t+70*t^2)/5
  have h₀ : 0 ≤ q₀ := by
    dsimp [q₀]
    nlinarith [sq_nonneg (t-1/12), mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg t)]
  have h₁ : 0 ≤ q₁ := by
    have hp : 0 ≤ 106-167*t+70*t^2 := by nlinarith [sq_nonneg (t-1)]
    dsimp [q₁]
    positivity
  have e : 1+c - U c (fairR c) t = c*t^2*((1-c)*q₀+c*q₁) := by
    unfold U
    rw [d.deriv]
    unfold fairR q₀ q₁
    ring
  rw [← sub_nonneg, e]
  have : 0 ≤ 1-c := sub_nonneg.mpr hc'
  positivity

private theorem biased_upper {y t : ℝ} (hb : 0 < bias y) (hb' : bias y < 1)
    (ht : 0 ≤ t) : U (y^2) (biasedR y) t ≤ 1+y^2 := by
  have h := hasDerivAt_id' t
  have d : HasDerivAt (biasedR y) (2/3+bias y*t) t := by
    apply ((((h.const_mul 2).div_const 3).const_add 1).add
      (((h.pow 2).const_mul (bias y)).div_const 2)).congr_deriv
    simp
    ring
  have e : 1+y^2 - U (y^2) (biasedR y) t =
      y^2*t^2*(8/3-5*bias y/2+3*bias y*t) := by
    unfold U
    rw [d.deriv]
    unfold biasedR
    ring
  rw [← sub_nonneg, e]
  have : 0 < 8/3-5*bias y/2 := by linarith
  positivity

def J (c : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ := U c R t / (1+c)

/-- The two scalar requirements with the exact equality condition. -/
def scalarBound (c b lam m : ℝ) (R : ℝ → ℝ) (t : ℝ) : Prop :=
  0 < J c R t ∧ J c R t ≤ 1 ∧
  0 ≤ D c b lam R t + log (J c R t) / m ∧
  (D c b lam R t + log (J c R t) / m = 0 ↔ t = 0)

private theorem scalar_of_cleared {c b lam m t : ℝ} {R : ℝ → ℝ}
    (hc : 0 ≤ c) (hb : b ≤ 1) (hl : 0 < lam) (hl' : lam < 1) (hm : 0 < m)
    (hr : ContDiff ℝ 2 R) (hr₀ : R 0 = 1)
    (hp : ∀ z, 0 < z → z ≤ 1 → 0 < cleared c b lam m R z)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : U c R t ≤ 1+c) :
    scalarBound c b lam m R t := by
  have hs : 0 < 1+c := by positivity
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [scalarBound, J, U, hr₀, D, div_self hs.ne']
  have hgt := displacement_strict hc hb hl hl' hr hr₀ hp h ht'
  have hu' := pos_of_mul_pos_left (hs.trans hgt) (exp_pos _).le
  have hJ := div_pos hu' hs
  have hslope : 0 < D c b lam R t + log (J c R t) / m := by
    have hlog := log_lt_log hs hgt
    rw [log_mul hu'.ne' (exp_pos _).ne', log_exp] at hlog
    rw [J, log_div hu'.ne' hs.ne', ← neg_lt_iff_pos_add, ← neg_div, div_lt_iff₀ hm]
    linarith
  exact ⟨hJ, (div_le_iff₀ hs).mpr (by rw [one_mul]; exact hu),
    hslope.le, iff_of_false hslope.ne' h.ne'⟩

theorem fair_scalar {c t : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    scalarBound c 1 (10/13) (1+3*c*(13+3*c)/8) (fairR c) t := by
  apply scalar_of_cleared hc le_rfl (by norm_num) (by norm_num) (by positivity)
    (by unfold fairR; fun_prop) (by simp [fairR]) _ ht ht' (fair_upper hc hc' ht ht')
  exact fun _ hz hz' => fair_cleared_pos hz hz' hc hc'

theorem biased_scalar {y t : ℝ} (hy : 0 < y) (hy' : 2*y ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    scalarBound (y^2) (bias y) (bias y) (3/2+3*y^2) (biasedR y) t := by
  have hb : 0 < bias y := by unfold bias; positivity
  have hb' : bias y < 1 := by
    unfold bias
    rw [div_lt_iff₀ (by positivity)]
    linarith
  apply scalar_of_cleared (sq_nonneg y) hb'.le hb hb' (by positivity)
    (by unfold biasedR; fun_prop) (by simp [biasedR]) _ ht ht' (biased_upper hb hb' ht)
  exact fun _ hz hz' => biased_cleared_pos hz hz' hy hy'

end
end FiniteMath.WalkDisplacement
