module

public import FiniteMath.Corank.Scalar
public import FiniteMath.Corank.Restrict

@[expose] public section

/-!
# The scalar moment estimate at the order `q^16`

For a prime `q ≥ 2^18` and `2^(α+1) ≤ q`, the estimate behind the restriction theorem holds at
the moment of order `2 q^16`, for every mass `s`. The smallest gap between two roots of unity is
estimated by `1/q`.
-/

noncomputable section
namespace CorankExtra.Phases
open Finset Scalar
open scoped ComplexConjugate

private lemma exchange {z : ℂ} (hz : ‖z‖ = 1) (a b : ℂ) :
    ‖a + z*b‖ = ‖conj b + z*conj a‖ := by
  have h : z * conj (a + z*b) = conj b + z*conj a := by
    rw [map_add, map_mul, mul_add, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp [add_comm]
  rw [← h, norm_mul, hz, Complex.norm_conj, one_mul]

private lemma power_chord {z : ℂ} (hz : ‖z‖ = 1) (i : ℕ) : ‖z ^ i - 1‖ ≤ (i : ℝ) * ‖z - 1‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, show z^i*z - 1 = z^i*(z-1) + (z^i-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hz, one_pow, Nat.cast_succ]
    linarith

/-- A nontrivial root of unity of order dividing `N` is at least `1/N` away from one. -/
lemma root_chord {z : ℂ} {N : ℕ} (hN : 0 < N) (hz : ‖z‖ = 1) (hne : z ≠ 1) (hpow : z ^ N = 1) :
    1 / (N : ℝ) ≤ ‖z - 1‖ := by
  have hsum : ∑ i ∈ range N, z^i = 0 := by
    have h := geom_sum_mul z N
    rw [hpow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hN', mul_comm ‖z-1‖]
  apply le_of_mul_le_mul_left _ hN'
  rw [mul_one]
  calc
    (N : ℝ) = ‖∑ i ∈ range N, (z^i - 1)‖ := by simp [Finset.sum_sub_distrib, hsum]
    _ ≤ ∑ i ∈ range N, ‖z^i - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range N, (N:ℝ) * ‖z-1‖ := sum_le_sum fun i hi => (power_chord hz i).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) (norm_nonneg _))
    _ = _ := by simp

variable {q : ℕ} [NeZero q]

lemma unit (i : ZMod q) : ‖ZMod.stdAddChar i‖ = 1 := Circle.norm_coe _

/-- Two different phases never add up to more than `2 - 1/(4 q²)`. -/
lemma gap {i j : ZMod q} (hij : i ≠ j) :
    ‖(ZMod.stdAddChar i : ℂ) + ZMod.stdAddChar j‖ ≤ 2 - 1 / (4 * (q : ℝ)^2) := by
  have hq : 1 ≤ q := NeZero.one_le
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hne : (ZMod.stdAddChar (i-j) : ℂ) ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := q)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.ne (sub_ne_zero.mpr hij)
  have hpow : (ZMod.stdAddChar (i-j) : ℂ) ^ q = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hc := root_chord hq (unit (i-j)) hne hpow
  have he : ‖(ZMod.stdAddChar i : ℂ) - ZMod.stdAddChar j‖ = ‖(ZMod.stdAddChar (i-j) : ℂ) - 1‖ := by
    rw [← mul_one ‖(ZMod.stdAddChar (i-j) : ℂ) - 1‖, ← unit j, ← norm_mul, sub_mul,
      ← AddChar.map_add_eq_mul, sub_add_cancel, one_mul]
  rw [← he] at hc
  set z : ℂ := ZMod.stdAddChar i with hz
  set w : ℂ := ZMod.stdAddChar j with hw
  have hzn : ‖z‖ = 1 := unit i
  have hwn : ‖w‖ = 1 := unit j
  have h : ‖z+w‖ ^ 2 + ‖z-w‖ ^ 2 = 4 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hzn, hwn]
    ring
  have hsq := pow_le_pow_left₀ (by positivity) hc 2
  have hsmall : 1 / (4 * (q : ℝ)^2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hform : (1 / (q : ℝ))^2 = 4 * (1 / (4 * (q : ℝ)^2)) := by field_simp
  rw [hform] at hsq
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).mp
  nlinarith [sq_nonneg (1 / (4 * (q : ℝ)^2))]

lemma sum_phases (hq : 2 ≤ q) : ∑ i : ZMod q, (ZMod.stdAddChar i : ℂ) = 0 := by
  apply AddChar.sum_eq_zero_of_ne_one
  have hc : 1 < Fintype.card (ZMod q) := by rw [ZMod.card]; omega
  obtain ⟨i, j, hne⟩ := Fintype.one_lt_card_iff.mp hc
  intro heq
  apply hne
  apply ZMod.injective_stdAddChar
  rw [heq, one_apply, one_apply]

variable {α : ℝ}

omit [NeZero q] in
/-- Consequences of the size of `q` for both ranges of `s`. -/
lemma size (hq : 2^18 ≤ q) (hα' : 2 * (2:ℝ)^α ≤ q) :
    (2:ℝ)^18 ≤ q ∧ α ≤ q := by
  have hq' : (2:ℝ)^18 ≤ q := by exact_mod_cast hq
  refine ⟨hq', ?_⟩
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  rcases le_total α 0 with h | h
  · exact h.trans (by positivity)
  have h2 : α / 2 ≤ (2:ℝ)^α := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    linarith [Real.add_one_le_exp (Real.log 2 * α), mul_le_mul_of_nonneg_right hl h]
  linarith

lemma envelope_near {s y : ℝ} (hα : 0 < α) (hs : 0 ≤ s) (hy : 0 ≤ y) (hsy : s ≤ y^2) :
    envelope α s ≤ Real.exp (2 * α * y) := by
  have h1 : Real.sqrt (1-s) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have h2 : Real.sqrt s ≤ y := Real.sqrt_le_iff.mpr ⟨hy, hsy⟩
  have h3 : Real.sqrt (1-s) + Real.sqrt s ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  unfold envelope
  refine (Real.rpow_le_rpow (by positivity) h3 (by positivity)).trans (le_of_eq ?_)
  rw [← Real.exp_mul]
  ring_nf

omit [NeZero q] in
/-- The factor for one coordinate, over both ranges of `s`. -/
lemma envelope_bound (hq : 2^18 ≤ q) (hα : 0 < α) (hα' : 2 * (2:ℝ)^α ≤ q)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hks : 1/1024 ≤ (q:ℝ)^16 * s) :
    envelope α s * (1 + ((q:ℝ)-1) * Real.exp (-(1 / (4 * (q:ℝ)^2) / 8 * ((q:ℝ)^16 * s)))) ≤ q := by
  obtain ⟨hq', hαq⟩ := size hq hα'
  have hq0 : (0:ℝ) < q := lt_of_lt_of_le (by norm_num) hq'
  have hq1 : (1:ℝ) ≤ q := le_trans (by norm_num) hq'
  have hqm : 0 ≤ (q:ℝ) - 1 := by linarith
  have he : 0 ≤ envelope α s := by unfold envelope; positivity
  rcases le_total s ((1 / (q:ℝ)^4)^2) with h | h
  · set x : ℝ := 1 / (32768 * (q:ℝ)^2) with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 := by
      rw [hx, div_le_one (by positivity)]
      nlinarith
    have hxs : x ≤ 1 / (4 * (q:ℝ)^2) / 8 * ((q:ℝ)^16 * s) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hks (by positivity))
      rw [hx]; field_simp; norm_num
    have hexp : Real.exp (-x) ≤ 1 - x/2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
      nlinarith [Real.add_one_le_exp x, Real.exp_pos x]
    have hfac : 1 + ((q:ℝ)-1) * Real.exp (-(1 / (4 * (q:ℝ)^2) / 8 * ((q:ℝ)^16 * s))) ≤
        q * Real.exp (-(x/4)) := by
      have h1 : Real.exp (-(1 / (4 * (q:ℝ)^2) / 8 * ((q:ℝ)^16 * s))) ≤ 1 - x/2 :=
        (Real.exp_le_exp.mpr (neg_le_neg hxs)).trans hexp
      have h2 : 1 - x/4 ≤ Real.exp (-(x/4)) := by linarith [Real.add_one_le_exp (-(x/4))]
      have h3 := mul_le_mul_of_nonneg_left h1 hqm
      have h4 := mul_le_mul_of_nonneg_left h2 hq0.le
      nlinarith
    refine (mul_le_mul (envelope_near hα hs (by positivity) h) hfac (by positivity)
      (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_of_le_one_right hq0.le (Real.exp_le_one_iff.mpr ?_)
    have hkey : 2 * α * (1 / (q:ℝ)^4) ≤ x/4 := by
      rw [hx, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : 262144 * α ≤ (q:ℝ)^2 := by nlinarith
      have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ (q:ℝ)^2)
      nlinarith
    linarith
  · have hbig : (q:ℝ) ≤ 1 / (4 * (q:ℝ)^2) / 8 * ((q:ℝ)^16 * s) := by
      have h1 : (q:ℝ)^8 ≤ (q:ℝ)^16 * s := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
        field_simp
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
      rw [div_div, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      have h2 : (32:ℝ) ≤ (q:ℝ)^5 := le_trans (by linarith) (le_self_pow₀ hq1 (by norm_num))
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (q:ℝ)^3)
      nlinarith
    have hexp : ((q:ℝ)-1) * Real.exp (-(1 / (4 * (q:ℝ)^2) / 8 * ((q:ℝ)^16 * s))) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hbig)) hqm).trans ?_
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (q:ℝ)]
    have h2 := envelope_le hs hs' hα.le
    nlinarith

private theorem half (hq : 2^18 ≤ q) (hα : 0 < α) (hα' : 2 * (2:ℝ)^α ≤ q)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) {a b : ℂ}
    (ha : ‖a‖ ≤ (1-s) ^ (1-α/(2*((q^16 : ℕ):ℝ))))
    (hb : ‖b‖ ≤ s ^ (1-α/(2*((q^16 : ℕ):ℝ)))) :
    ∑ i : ZMod q, ‖a + ZMod.stdAddChar i * b‖ ^ (2*q^16) ≤ (q:ℝ) := by
  obtain ⟨hq', hαq⟩ := size hq hα'
  have hq0 : (0:ℝ) < q := lt_of_lt_of_le (by norm_num) hq'
  have hq1 : (1:ℝ) ≤ q := le_trans (by norm_num) hq'
  set k : ℕ := q^16 with hkdef
  have hkc : (k:ℝ) = (q:ℝ)^16 := by rw [hkdef, Nat.cast_pow]
  have hk2 : 64 * (q:ℝ)^2 ≤ k := by
    rw [hkc]
    have h1 : (64:ℝ) ≤ (q:ℝ)^14 := le_trans (by linarith) (le_self_pow₀ hq1 (by norm_num))
    calc 64 * (q:ℝ)^2 ≤ (q:ℝ)^14 * (q:ℝ)^2 := by gcongr
      _ = _ := by ring
  have hkq : 2 * (q:ℝ) ≤ k := by nlinarith
  have hk0 : 0 < (k:ℝ) := by linarith
  have h1 : 0 ≤ 1-s := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hr : α / k ≤ 1/2 := (div_le_iff₀ hk0).mpr (by linarith)
  have hr0 : 0 ≤ α / k := by positivity
  have hr' : (k:ℝ) ^ (α/k) ≤ 2 := by
    have hlog : Real.log k ≤ 16 * q := by
      rw [hkc, Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos hq0]
    have hl : (1:ℝ)/2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [Real.rpow_def_of_pos hk0, ← Real.le_log_iff_exp_le (by norm_num)]
    refine le_trans ?_ hl
    rw [← mul_div_assoc, div_le_iff₀ hk0]
    have := mul_le_mul hlog hαq hα.le (by positivity)
    nlinarith
  have hcard : (Fintype.card (ZMod q) : ℝ) = q := by rw [ZMod.card]
  rw [show α / (2*(k:ℝ)) = α / k / 2 by ring] at ha hb
  rcases le_total ((k:ℝ)*s) (1/1024) with hks | hks
  · rw [← hcard]
    exact small_mass (fun i : ZMod q => ZMod.stdAddChar i) unit
      (sum_phases (le_trans (by norm_num) hq)) (by linarith) hr hr' hs hs1 hks ha hb
  have hT : (1-s) ^ (1-α/k/2) + s ^ (1-α/k/2) ≤ 2 := by
    have h : 0 ≤ 1-α/k/2 := by linarith
    linarith only [Real.rpow_le_one h1 (by linarith) h, Real.rpow_le_one hs hs1 h]
  have hAB : s/2 ≤ (1-s) ^ (1-α/k/2) * s ^ (1-α/k/2) := by
    have h : 1-α/k/2 ≤ 1 := by linarith
    have hA : 1/2 ≤ (1-s) ^ (1-α/k/2) :=
      le_trans (by linarith : (1:ℝ)/2 ≤ 1-s) (Real.self_le_rpow_of_le_one h1 (by linarith) h)
    rw [div_eq_inv_mul]
    exact mul_le_mul (by simpa only [one_div] using hA)
      (Real.self_le_rpow_of_le_one hs hs1 h) hs (by positivity)
  refine (separated_moment (fun i : ZMod q => ZMod.stdAddChar i) unit
    (by positivity : 0 < 1 / (4 * (q:ℝ)^2)) (fun i j hij => gap hij) ha hb hT hs hAB k).trans ?_
  rw [hcard]
  refine (mul_le_mul_of_nonneg_right (aligned_moment hs hs' hk0 hα.le (by linarith)) ?_).trans ?_
  · have : 0 ≤ (q:ℝ)-1 := by linarith
    positivity
  · rw [hkc] at hks ⊢
    exact envelope_bound hq hα hα' hs hs1 hks

/-- Exchanging the two terms covers the larger masses. -/
theorem both (hq : 2^18 ≤ q) (hα : 0 < α) (hα' : 2 * (2:ℝ)^α ≤ q)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) {a b : ℂ}
    (ha : ‖a‖ ≤ (1-s) ^ (1-α/(2*((q^16 : ℕ):ℝ))))
    (hb : ‖b‖ ≤ s ^ (1-α/(2*((q^16 : ℕ):ℝ)))) :
    ∑ i : ZMod q, ‖a + ZMod.stdAddChar i * b‖ ^ (2*q^16) ≤ (q:ℝ) := by
  rcases le_total s (1/2) with h | h
  · exact half hq hα hα' hs h ha hb
  simp_rw [fun i => exchange (unit (q := q) i) a b]
  apply half hq hα hα' (s := 1-s) (by linarith) (by linarith)
  · rwa [Complex.norm_conj, sub_sub_cancel]
  · rwa [Complex.norm_conj]

/-- The scalar estimate at the explicit order. -/
theorem scalar (hq : 2^18 ≤ q) (hα : 0 < α) (hα' : 2 * (2:ℝ)^α ≤ q) :
    BinaryCube.ScalarBound (ZMod.stdAddChar : AddChar (ZMod q) ℂ) (q^16)
      (1-α/(2*((q^16 : ℕ):ℝ))) := by
  intro s hs hs'
  have h1 : 0 ≤ 1-s := by linarith
  have ha : ‖(((1-s) ^ (1-α/(2*((q^16 : ℕ):ℝ))) : ℝ) : ℂ)‖ ≤ (1-s) ^ (1-α/(2*((q^16 : ℕ):ℝ))) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hb : ‖((s ^ (1-α/(2*((q^16 : ℕ):ℝ))) : ℝ) : ℂ)‖ ≤ s ^ (1-α/(2*((q^16 : ℕ):ℝ))) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact both hq hα hα' hs hs' ha hb

end CorankExtra.Phases
