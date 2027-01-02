module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Entropy along the arc: the maximum is at an end -/

namespace BallsArc
open Real Set

noncomputable def F (u v : ℝ) : ℝ := (u + v) * log (u + v) - u * log u - v * log v

lemma atanh_ge {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 2 * t ≤ log (1 + t) - log (1 - t) := by
  have h := hasSum_log_sub_log_of_abs_lt_one (x := t) (by rw [abs_of_pos h0]; exact h1)
  have := sum_le_hasSum {0} (fun i _ => by positivity) h
  simpa using this

noncomputable def m (t : ℝ) : ℝ :=
  -log (1 + t) - log (1 - t) - (log (1 + t) - log (1 - t)) / t

lemma m_deriv {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt m ((log (1 + t) - log (1 - t) - 2 * t) / t ^ 2) t := by
  have ha : (1 + t) ≠ 0 := by linarith
  have hb : (1 - t) ≠ 0 := by linarith
  have e1 : HasDerivAt (fun x : ℝ => log (1 + x)) (1 / (1 + t)) t :=
    ((hasDerivAt_id' t).const_add 1).log ha
  have e2 : HasDerivAt (fun x : ℝ => log (1 - x)) (-1 / (1 - t)) t :=
    ((hasDerivAt_id' t).const_sub 1).log hb
  have d := (e1.neg.sub e2).sub ((e1.sub e2).div (hasDerivAt_id' t) h0.ne')
  have ef : (((-fun x => log (1 + x)) - fun x => log (1 - x)) -
      ((fun x => log (1 + x)) - fun x => log (1 - x)) / fun x => x) = m := by
    funext x; simp [m]
  have d' : HasDerivAt m _ t := ef ▸ d
  refine d'.congr_deriv ?_
  have h0' := h0.ne'
  simp only [Pi.sub_apply]
  field_simp
  ring

lemma m_mono : MonotoneOn m (Ioo 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · exact fun t ht => (m_deriv ht.1 ht.2).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact fun t ht => (m_deriv ht.1 ht.2).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro t ht
    rw [(m_deriv ht.1 ht.2).deriv]
    have := atanh_ge ht.1 ht.2
    exact div_nonneg (by linarith) (by positivity)

/-- The slope in normalized coordinates grows. -/
lemma slope_mono {t₁ t₂ v₁ v₂ : ℝ} (h0 : 0 < t₁) (h : t₁ ≤ t₂) (h1 : t₂ < 1) (hv : v₂ ≤ v₁)
    (hv0 : 0 ≤ v₂) (hv1 : v₁ ≤ 1) :
    -(1 + v₁ / t₁) * log (1 + t₁) - (1 - v₁ / t₁) * log (1 - t₁) ≤
      -(1 + v₂ / t₂) * log (1 + t₂) - (1 - v₂ / t₂) * log (1 - t₂) := by
  have hm := m_mono ⟨h0, h.trans_lt h1⟩ ⟨h0.trans_le h, h1⟩ h
  have hk : log (1 + t₂) + log (1 - t₂) ≤ log (1 + t₁) + log (1 - t₁) := by
    rw [← log_mul (by linarith) (by linarith), ← log_mul (by linarith) (by linarith)]
    exact log_le_log (by nlinarith) (by nlinarith)
  have hl : 0 ≤ (log (1 + t₂) - log (1 - t₂)) / t₂ :=
    div_nonneg (by linarith [atanh_ge (h0.trans_le h) h1]) (by linarith)
  unfold m at hm
  have e (v t : ℝ) : -(1 + v / t) * log (1 + t) - (1 - v / t) * log (1 - t) =
      -(log (1 + t) + log (1 - t)) - v * ((log (1 + t) - log (1 - t)) / t) := by ring
  rw [e, e]
  nlinarith [mul_le_mul_of_nonneg_right hv hl]

noncomputable def w (q z s : ℝ) : ℝ := √(q * z / 2 - (q - s) ^ 2)

noncomputable def φ (q z s : ℝ) : ℝ :=
  2 * s * log (2 * s) - (s + w q z s) * log (s + w q z s) - (s - w q z s) * log (s - w q z s)

lemma F_eq (s x : ℝ) : F (s + x) (s - x) =
    2 * s * log (2 * s) - (s + x) * log (s + x) - (s - x) * log (s - x) := by
  unfold F; rw [show s + x + (s - x) = 2 * s by ring]

lemma φ_cont (q z : ℝ) : Continuous (φ q z) := by
  have hw : Continuous (w q z) := by unfold w; fun_prop
  have h := continuous_mul_log
  unfold φ
  exact ((h.comp (continuous_const.mul continuous_id)).sub
    (h.comp (continuous_id.add hw))).sub (h.comp (continuous_id.sub hw))

variable {d z q : ℝ}

/-- The slope along the arc. -/
lemma φ_deriv {s : ℝ} (hs : 0 < s) (hpos : (q - s) ^ 2 < q * z / 2) (hlt : w q z s < s) :
    HasDerivAt (φ q z)
      (2 * log 2 + (-(1 + ((q - s) / s) / (w q z s / s)) * log (1 + w q z s / s)
        - (1 - ((q - s) / s) / (w q z s / s)) * log (1 - w q z s / s))) s := by
  have hw : 0 < w q z s := sqrt_pos.mpr (by linarith)
  have dw : HasDerivAt (w q z) ((q - s) / w q z s) s := by
    have h1 : HasDerivAt (fun x => q * z / 2 - (q - x) ^ 2) (2 * (q - s)) s := by
      have := (((hasDerivAt_id' s).const_sub q).pow 2).const_sub (q * z / 2)
      convert this using 1; norm_num
    refine (h1.sqrt (by linarith)).congr_deriv ?_
    rw [mul_div_mul_left _ _ two_ne_zero]; rfl
  have hx (x : ℝ) (hx : x ≠ 0) := hasDerivAt_mul_log hx
  have d1 := (hx (2 * s) (by positivity)).comp s ((hasDerivAt_id' s).const_mul 2)
  have d2 := (hx (s + w q z s) (by positivity)).comp s ((hasDerivAt_id' s).add dw)
  have d3 := (hx (s - w q z s) (by linarith)).comp s ((hasDerivAt_id' s).sub dw)
  have d := (d1.sub d2).sub d3
  have ef : (fun x => x * log x) ∘ HMul.hMul 2 - (fun x => x * log x) ∘ ((fun x => x) + w q z) -
      (fun x => x * log x) ∘ ((fun x => x) - w q z) = φ q z := by
    funext x; simp [φ]
  have d' : HasDerivAt (φ q z) _ s := ef ▸ d
  refine d'.congr_deriv ?_
  have l1 : log (s + w q z s) = log s + log (1 + w q z s / s) := by
    rw [← log_mul hs.ne' (by positivity)]; congr 1; field_simp
  have l2 : log (s - w q z s) = log s + log (1 - w q z s / s) := by
    rw [← log_mul hs.ne' (by rw [sub_ne_zero]; exact ((div_lt_one hs).mpr hlt).ne')]
    congr 1; field_simp
  rw [l1, l2, log_mul two_ne_zero hs.ne']
  have : (q - s) / s / (w q z s / s) = (q - s) / w q z s := by field_simp
  rw [this]
  ring

lemma basics (hz : 0 < z) (hd : z < d) (hq : q = d + z) :
    0 < √(d * z) ∧ √(d * z) ^ 2 = d * z ∧ 0 < √(q * z / 2) ∧ √(q * z / 2) ^ 2 = q * z / 2 ∧
    z < √(d * z) ∧ √(d * z) ≤ q / 2 ∧ √(q * z / 2) < q / 2 ∧ z + √(d * z) ≤ 2 * √(q * z / 2) := by
  have h1 : 0 < √(d * z) := sqrt_pos.mpr (by nlinarith)
  have h2 : √(d * z) ^ 2 = d * z := sq_sqrt (by nlinarith)
  have h3 : 0 < √(q * z / 2) := sqrt_pos.mpr (by nlinarith)
  have h4 : √(q * z / 2) ^ 2 = q * z / 2 := sq_sqrt (by nlinarith)
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · exact lt_of_pow_lt_pow_left₀ 2 h1.le (by nlinarith)
  · exact le_of_sq_le_sq (by nlinarith [sq_nonneg (d - z)]) (by linarith)
  · exact lt_of_pow_lt_pow_left₀ 2 (by linarith) (by nlinarith)
  · exact le_of_sq_le_sq (by nlinarith [sq_nonneg (z - √(d * z))]) (by linarith)

lemma φ_convex (hz : 0 < z) (hd : z < d) (hq : q = d + z) :
    ConvexOn ℝ (Icc (q - √(q * z / 2)) (q - (z + √(d * z)) / 2)) (φ q z) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := basics hz hd hq
  have good {s : ℝ} (hs : s ∈ Ioo (q - √(q * z / 2)) (q - (z + √(d * z)) / 2)) :
      0 < s ∧ (q - s) ^ 2 < q * z / 2 ∧ w q z s < s ∧ q / 2 < s ∧ s < q ∧ 2 * s ≤ d + d + z := by
    have h1 := hs.1; have h2 := hs.2
    have h3 : (q - s) ^ 2 < q * z / 2 := by
      rw [← b4]; exact pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    refine ⟨by linarith, h3, ?_, by linarith, by linarith, by linarith⟩
    refine (sqrt_lt' (by linarith)).mpr ?_
    nlinarith [sq_nonneg (q - 2 * s)]
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (φ_cont q z).continuousOn
  · rw [interior_Icc]
    intro s hs
    obtain ⟨h1, h2, h3, -⟩ := good hs
    exact (φ_deriv h1 h2 h3).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs s' hs' hss
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := good hs
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := good hs'
    rw [(φ_deriv h1 h2 h3).deriv, (φ_deriv k1 k2 k3).deriv]
    have p1 : 0 < w q z s := sqrt_pos.mpr (by linarith)
    have p2 : 0 < w q z s' := sqrt_pos.mpr (by linarith)
    refine add_le_add le_rfl (slope_mono (by positivity) ?_ ((div_lt_one k1).mpr k3) ?_ ?_ ?_)
    · rw [div_le_div_iff₀ h1 k1]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, w, w, sq_sqrt (by linarith), sq_sqrt (by linarith)]
      have key : (q * z / 2 - (q - s') ^ 2) * s ^ 2 - (q * z / 2 - (q - s) ^ 2) * s' ^ 2 =
          (s' - s) * (q * ((q - z / 2) * (s + s') - 2 * s * s')) := by ring
      have : 0 ≤ (q - z / 2) * (s + s') - 2 * s * s' := by nlinarith
      have := mul_nonneg (sub_nonneg.mpr hss) (mul_nonneg (by linarith : 0 ≤ q) this)
      linarith
    · rw [div_le_div_iff₀ k1 h1]; nlinarith
    · exact div_nonneg (by linarith) k1.le
    · rw [div_le_one h1]; linarith

lemma φ_left (hz : 0 < z) (hd : z < d) (hq : q = d + z) :
    φ q z (q - √(q * z / 2)) = 2 * (q - √(q * z / 2)) * log 2 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := basics hz hd hq
  have : w q z (q - √(q * z / 2)) = 0 := by
    unfold w; rw [sub_sub_cancel, b4, sub_self, sqrt_zero]
  unfold φ
  rw [this, log_mul two_ne_zero (by linarith), add_zero, sub_zero]; ring

lemma φ_right (hz : 0 < z) (hd : z < d) (hq : q = d + z) :
    φ q z (q - (z + √(d * z)) / 2) = F d (q - √(d * z)) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := basics hz hd hq
  have : w q z (q - (z + √(d * z)) / 2) = (√(d * z) - z) / 2 := by
    unfold w
    rw [show q * z / 2 - (q - (q - (z + √(d * z)) / 2)) ^ 2 = ((√(d * z) - z) / 2) ^ 2 by
      subst hq; nlinarith]
    exact sqrt_sq (by linarith)
  unfold φ
  rw [this, ← F_eq]
  congr 1
  · subst hq; ring
  · ring

lemma root_two (hz : 0 < z) (hq : 0 < q) : √(q * z) / √2 = √(q * z / 2) := by
  rw [sqrt_div (by positivity)]

lemma F_comm (u v : ℝ) : F u v = F v u := by unfold F; rw [add_comm]; ring

lemma arc_le (hz : 0 < z) (hd : z < d) (hq : q = d + z) {x y : ℝ} (hxy : x ≤ y)
    (h : x ^ 2 + y ^ 2 = q * z) (hx : z ≤ x) :
    F (q - x) (q - y) ≤ max (2 * (q - √(q * z / 2)) * log 2) (F d (q - √(d * z))) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := basics hz hd hq
  have mem : q - (x + y) / 2 ∈ Icc (q - √(q * z / 2)) (q - (z + √(d * z)) / 2) := by
    constructor
    · have : x + y ≤ 2 * √(q * z / 2) := le_of_sq_le_sq (by nlinarith [sq_nonneg (x - y)]) (by linarith)
      linarith
    · have hyz : z * √(d * z) ≤ x * y := by
        refine le_of_sq_le_sq ?_ (by nlinarith)
        rw [mul_pow, mul_pow, b2]
        have e : y ^ 2 = d * z + z ^ 2 - x ^ 2 := by rw [hq] at h; linarith
        have : x ^ 2 ≤ d * z := by nlinarith
        have : z ^ 2 ≤ x ^ 2 := by nlinarith
        rw [e]; nlinarith
      have : z + √(d * z) ≤ x + y := le_of_sq_le_sq (by subst hq; nlinarith) (by linarith)
      linarith
  have key := (φ_convex hz hd hq).le_max_of_mem_Icc
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) mem
  rw [φ_left hz hd hq, φ_right hz hd hq] at key
  refine le_trans (le_of_eq ?_) key
  have : w q z (q - (x + y) / 2) = (y - x) / 2 := by
    unfold w
    rw [show q * z / 2 - (q - (q - (x + y) / 2)) ^ 2 = ((y - x) / 2) ^ 2 by nlinarith]
    exact sqrt_sq (by linarith)
  unfold φ
  rw [this, ← F_eq]
  congr 1 <;> ring

theorem two_ends (n : ℝ) (h1 : n / 3 < d) (h2 : d < n / 2) :
    IsGreatest {e | ∃ x y, x ^ 2 + y ^ 2 = √((n - d) * (n - 2 * d)) ^ 2 ∧
        n - 2 * d ≤ x ∧ n - 2 * d ≤ y ∧ e = 2 * F (n - d - x) (n - d - y)}
      (max (4 * (n - d - √((n - d) * (n - 2 * d)) / √2) * log 2)
        (2 * F d (n - d - √(d * (n - 2 * d))))) := by
  have hz : 0 < n - 2 * d := by linarith
  have hd : n - 2 * d < d := by linarith
  have hq : n - d = d + (n - 2 * d) := by ring
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := basics hz hd hq
  have hR : √((n - d) * (n - 2 * d)) ^ 2 = (n - d) * (n - 2 * d) :=
    sq_sqrt (mul_nonneg (by linarith) hz.le)
  rw [hR, root_two hz (by linarith)]
  constructor
  · rcases max_choice (4 * (n - d - √((n - d) * (n - 2 * d) / 2)) * log 2)
      (2 * F d (n - d - √(d * (n - 2 * d)))) with h | h <;> rw [h]
    · refine ⟨√((n - d) * (n - 2 * d) / 2), √((n - d) * (n - 2 * d) / 2), ?_, ?_, ?_, ?_⟩
      · rw [b4]; ring
      · linarith
      · linarith
      · have := F_eq (n - d - √((n - d) * (n - 2 * d) / 2)) 0
        rw [add_zero, sub_zero] at this
        rw [this, log_mul two_ne_zero (by linarith)]; ring
    · refine ⟨n - 2 * d, √(d * (n - 2 * d)), ?_, le_rfl, b5.le, ?_⟩
      · rw [b2]; ring
      · congr 2; ring
  · rintro e ⟨x, y, h, hx, hy, rfl⟩
    have e4 : max (4 * (n - d - √((n - d) * (n - 2 * d) / 2)) * log 2)
        (2 * F d (n - d - √(d * (n - 2 * d)))) =
        2 * max (2 * (n - d - √((n - d) * (n - 2 * d) / 2)) * log 2)
        (F d (n - d - √(d * (n - 2 * d)))) := by
      rw [mul_max_of_nonneg _ _ zero_le_two]; congr 1; ring
    rw [e4]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rcases le_total x y with hxy | hxy
    · exact arc_le hz hd hq hxy h hx
    · rw [F_comm]; exact arc_le hz hd hq hxy (by linarith) hy

end BallsArc
