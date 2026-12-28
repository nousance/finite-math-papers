module

public import Review.WalkDisplacementProof.DisplacementEval
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
Relate the certified integer polynomials to the derivative expression
in Appendix B, using ordinary real derivatives with respect to t.
-/

namespace FiniteMath.WalkDisplacement
namespace Poly

private theorem diffFrom_eval (x y : ℝ) (p : List Row) (n : Nat) :
    Dense.eval (Row.val y) x (diffFrom n p) =
      n * Dense.eval (Row.val y) x p +
      x * Dense.eval (Row.val y) x (diffFrom 1 p.tail) := by
  induction p generalizing n with
  | nil => simp [diffFrom, Dense.eval]
  | cons a p ih =>
    simp only [diffFrom, Dense.eval, Row.val_scale, List.tail_cons]
    rw [ih (n+1), ih 1]
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    ring

private theorem hasDerivRows (x y : ℝ) (p : List Row) :
    HasDerivAt (fun z => Dense.eval (Row.val y) z p)
      (Dense.eval (Row.val y) x (diffFrom 1 p.tail)) x := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih =>
    rw [List.tail_cons, diffFrom_eval, Nat.cast_one, one_mul]
    have h := ((hasDerivAt_id' x).mul ih).const_add (Row.val y a)
    rw [one_mul] at h
    exact h

theorem dt_eval (p : Poly) (x y : ℝ) :
    HasDerivAt (fun z => p.eval z y) (p.dt.eval x y) x :=
  hasDerivRows x y p.rows

theorem dt_scaled {p : Poly} {k y : ℝ} {f : ℝ → ℝ} (hk : 0 < k)
    (h : ∀ z, p.eval z y = k * f z) (x : ℝ) :
    p.dt.eval x y = k * deriv f x := by
  have h' : (fun z => k⁻¹ * p.eval z y) = f := by
    funext z
    rw [h, inv_mul_cancel_left₀ hk.ne']
  have hd := ((dt_eval p x y).const_mul k⁻¹).deriv
  rw [h'] at hd
  rw [hd, mul_inv_cancel_left₀ hk.ne']

end Poly

noncomputable def U (c : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 + c * ((1-2*t)*R t + 2*t*(1-t)*deriv R t)

def G (c b t : ℝ) : ℝ := 2*(1+c)^2 - b*t

def T (c b : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  t*(1-t)*(G c b t * R t + 2*(1+c))^2

/-- The right side of t Q in Appendix B. -/
noncomputable def cleared (c b lam m : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  let s := 1+c
  let L := 1-lam*t
  let g := G c b t
  2*(s+1)*L*g^3*deriv (U c R) t +
    m*b*U c R t*((s+1)*(g-2*L)*g^2-c*L*(g*deriv (T c b R) t+2*b*T c b R t))

open Poly

set_option maxHeartbeats 600000 in
private theorem numerator_eval
    {cp hp bp lp mp rp r l a : Poly}
    {c H b lam m r₀ l₀ a₀ y : ℝ} {R : ℝ → ℝ}
    (hc : ∀ z, cp.eval z y = c)
    (hh : ∀ z, hp.eval z y = H)
    (hb : ∀ z, bp.eval z y = H*b)
    (hl : ∀ z, lp.eval z y = l₀*H*(1-lam*z))
    (hm : ∀ z, mp.eval z y = a₀*m)
    (hr : ∀ z, rp.eval z y = r₀*H*R z)
    (hr₀ : ∀ z, r.eval z y = r₀)
    (hl₀ : ∀ z, l.eval z y = l₀)
    (ha₀ : ∀ z, a.eval z y = a₀)
    (hH : 0 < H) (hR : 0 < r₀) (x : ℝ) :
    (numerator cp hp bp lp mp rp r l a).eval x y =
      a₀*l₀*r₀^3*H^8 * cleared c b lam m R x := by
  let up := r*hp + cp*((1-2*t)*rp + 2*t*(1-t)*rp.dt)
  let gp := 2*(1+cp)^2*hp - bp*t
  let tp := t*(1-t)*(gp*rp + 2*(1+cp)*hp^2*r)^2
  have hu (z : ℝ) : up.eval z y = r₀*H*U c R z := by
    simp only [up, eval_add, eval_sub, eval_mul, eval_t, hc, hh, hr, hr₀,
      dt_scaled (mul_pos hR hH) hr, eval_ofNat z y 1, eval_ofNat z y 2, U]
    ring
  have hg (z : ℝ) : gp.eval z y = H*G c b z := by
    simp only [gp, eval_sub, eval_add, eval_mul, eval_pow, eval_t, hc, hh, hb,
      eval_ofNat z y 1, eval_ofNat z y 2, G]
    ring
  have ht (z : ℝ) : tp.eval z y = r₀^2*H^4*T c b R z := by
    simp only [tp, eval_add, eval_sub, eval_mul, eval_pow, eval_t, hg, hr, hc, hh, hr₀,
      eval_ofNat z y 1, eval_ofNat z y 2, T]
    ring
  have du := dt_scaled (mul_pos hR hH) hu
  have dtp := dt_scaled (by positivity) ht
  change (2*((1+cp)+1)*lp*gp^3*up.dt*hp^3*a*r^2 +
    mp*bp*up*(((1+cp)+1)*(l*gp-2*lp)*gp^2*hp^3*r^2 -
      cp*lp*(gp*tp.dt+2*bp*tp))).eval x y = _
  simp only [eval_add, eval_sub, eval_mul, eval_pow, hc, hh, hb, hl, hm, hr₀, hl₀, ha₀,
    hu, hg, ht, du, dtp, eval_ofNat x y 1, eval_ofNat x y 2, cleared]
  ring

noncomputable def fairR (c t : ℝ) : ℝ :=
  1+2*t/3+t^2/2+(5-31*c)*t^3/10+(23*c-9)*t^4/10

noncomputable def bias (y : ℝ) : ℝ := 4*y/(1+3*y)

noncomputable def biasedR (y t : ℝ) : ℝ := 1+2*t/3+bias y*t^2/2

theorem fair_identity (x c : ℝ) :
    x * (fair.cancel 0).eval x c =
      8*13*30^3 * cleared c 1 (10/13) (1+3*c*(13+3*c)/8) (fairR c) x := by
  have h := eval_eq fairCheck.2.2.1 x c
  rw [eval_mul, eval_t] at h
  rw [← h]
  unfold fair
  rw [show (8*13*30^3 : ℝ) = 8*13*30^3*1^8 by ring]
  apply numerator_eval
  · exact fun z => eval_v z c
  · intro z; rw [eval_ofNat, Nat.cast_one]
  · intro z; rw [eval_ofNat, Nat.cast_one, one_mul]
  · intro z; rw [eval_sub, eval_mul, eval_t, eval_ofNat, eval_ofNat]; ring
  · intro z
    simp only [eval_add, eval_mul, eval_v, eval_ofNat z c 8, eval_ofNat z c 3, eval_ofNat z c 13]
    ring
  · intro z
    simp only [eval_add, eval_mul, eval_pow, eval_v, eval_t, eval_sub, fairR,
      eval_ofNat z c 30, eval_ofNat z c 20, eval_ofNat z c 15, eval_ofNat z c 3,
      eval_ofNat z c 5, eval_ofNat z c 31, eval_ofNat z c 23, eval_ofNat z c 9]
    ring
  · intro z; rw [eval_ofNat]; norm_num
  · intro z; rw [eval_ofNat]; norm_num
  · intro z; rw [eval_ofNat]; norm_num
  · exact one_pos
  · positivity

theorem biased_identity (x y : ℝ) (hy : 0 ≤ y) :
    x*y^2 * (biased.cancel 2).eval x y =
      2*1*3^3*(1+3*y)^8 *
        cleared (y^2) (bias y) (bias y) (3/2+3*y^2) (biasedR y) x := by
  have h := eval_eq biasedCheck.2.2.1 x y
  rw [eval_mul, eval_mul, eval_pow, eval_t, eval_v] at h
  rw [← h]
  have hH : 0 < 1+3*y := by positivity
  have hb : (1+3*y)*bias y = 4*y := mul_div_cancel₀ _ hH.ne'
  unfold biased
  apply numerator_eval
  · intro z; rw [eval_pow, eval_v]
  · intro z; rw [eval_add, eval_mul, eval_v, eval_ofNat, eval_ofNat]; ring
  · intro z; rw [eval_mul, eval_v, eval_ofNat, hb]; ring
  · intro z
    simp only [eval_sub, eval_add, eval_mul, eval_v, eval_t, eval_ofNat z y 1, eval_ofNat z y 3,
      eval_ofNat z y 4]
    rw [one_mul, mul_sub, ← mul_assoc, hb]
    ring
  · intro z; rw [eval_add, eval_mul, eval_pow, eval_v, eval_ofNat, eval_ofNat]; ring
  · intro z
    simp only [eval_add, eval_mul, eval_pow, eval_v, eval_t,
      eval_ofNat z y 1, eval_ofNat z y 2, eval_ofNat z y 3, eval_ofNat z y 6, biasedR]
    rw [mul_assoc 3 (1+3*y), mul_add (1+3*y), ← mul_div_assoc, ← mul_assoc (1+3*y), hb]
    ring
  · intro z; rw [eval_ofNat]; norm_num
  · intro z; rw [eval_ofNat]; norm_num
  · intro z; rw [eval_ofNat]; norm_num
  · exact hH
  · positivity

theorem fair_cleared_pos {x c : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    0 < cleared c 1 (10/13) (1+3*c*(13+3*c)/8) (fairR c) x := by
  have h := mul_pos hx (fair_pos hx.le hx' hc hc')
  rw [fair_identity] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem biased_cleared_pos {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hy : 0 < y) (hy' : 2*y ≤ 1) :
    0 < cleared (y^2) (bias y) (bias y) (3/2+3*y^2) (biasedR y) x := by
  have h := mul_pos (mul_pos hx (pow_pos hy 2)) (biased_pos hx.le hx' hy.le hy')
  rw [biased_identity x y hy.le] at h
  exact pos_of_mul_pos_right h (by positivity)

end FiniteMath.WalkDisplacement
