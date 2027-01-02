module

public import Review.SquaresAtomsProof.Atoms
public import Mathlib.Algebra.Order.Round

@[expose] public section

/-! # One column with its weight -/

noncomputable section
namespace SquaresAt
open Finset
open scoped Classical

variable {n q : ℕ}

/-- The distance of a real number to the nearest integer. -/
def nd (x : ℝ) : ℝ := |x - round x|

lemma nd_nonneg (x : ℝ) : 0 ≤ nd x := abs_nonneg _
lemma nd_le (x : ℝ) (k : ℤ) : nd x ≤ |x - k| := round_le x k
lemma nd_half (x : ℝ) : nd x ≤ 1 / 2 := abs_sub_round x

lemma nd_add (x y : ℝ) : nd (x + y) ≤ nd x + nd y := by
  refine (nd_le _ (round x + round y)).trans ?_
  push_cast
  calc _ = |(x - round x) + (y - round y)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _

lemma nd_neg (x : ℝ) : nd (-x) = nd x := by
  have h : ∀ x, nd (-x) ≤ nd x := by
    intro x
    refine (nd_le _ (-round x)).trans (le_of_eq ?_)
    push_cast
    unfold nd
    rw [← abs_neg]; congr 1; ring
  exact le_antisymm (h x) (by have := h (-x); rwa [neg_neg] at this)

lemma nd_int (x : ℝ) (k : ℤ) : nd (x + k) = nd x := by
  have h : ∀ (x : ℝ) (k : ℤ), nd (x + k) ≤ nd x := by
    intro x k
    refine (nd_le _ (round x + k)).trans (le_of_eq ?_)
    push_cast; unfold nd; congr 1; ring
  refine le_antisymm (h x k) ?_
  have := h (x + k) (-k)
  push_cast at this
  rwa [add_neg_cancel_right] at this

lemma nd_small {x : ℝ} (h : |x| ≤ 1 / 2) : nd x = |x| := by
  refine le_antisymm (by simpa using nd_le x 0) ?_
  unfold nd
  by_cases h0 : round x = 0
  · rw [h0]; simp
  · have : (1 : ℝ) ≤ |(round x : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have := abs_sub_abs_le_abs_sub (round x : ℝ) x
    rw [abs_sub_comm] at this
    linarith

lemma nd_dist [NeZero q] (m : ℤ) : nd (m / q) = dist (m : ZMod q) := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h : (q : ℤ) ∣ m - (m : ZMod q).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
  obtain ⟨k, hk⟩ := h
  have e : (m : ℝ) / q = ((m : ZMod q).valMinAbs : ℝ) / q + k := by
    have : (m : ℝ) - ((m : ZMod q).valMinAbs : ℝ) = q * k := by exact_mod_cast hk
    field_simp; linarith
  rw [e, nd_int]
  have d : |((m : ZMod q).valMinAbs : ℝ) / q| = dist (m : ZMod q) := by unfold dist; rw [abs_div, abs_of_pos q0]
  rw [nd_small (by rw [d]; exact dist_half _), d]

/-- The factor of the characteristic function for a real phase. -/
lemma factor_real {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (x : ℝ) :
    ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)‖ ≤ Real.exp (-(8 * (p * (1 - p))) * nd x ^ 2) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.pi * nd x := ⟨_, rfl⟩
  have co : Real.cos (2 * Real.pi * x) = Real.cos (2 * θ) := by
    have e : 2 * Real.pi * x = 2 * Real.pi * (x - round x) + round x * (2 * Real.pi) := by ring
    rw [e, Real.cos_add_int_mul_two_pi, ← Real.cos_abs]
    congr 1
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), hθ]; unfold nd; ring
  have sq : ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)‖ ^ 2 = 1 - 4 * (p * (1 - p)) * Real.sin θ ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show ((1 - p : ℝ) : ℂ) + (p : ℂ) * ((Real.cos (2 * Real.pi * x) : ℝ) + ((Real.sin (2 * Real.pi * x) : ℝ) : ℂ) * Complex.I) = ((1 - p + p * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) + ((p * Real.sin (2 * Real.pi * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
    have h2 := Real.cos_two_mul θ
    have h3 := Real.sin_sq_add_cos_sq θ
    have h4 : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin θ ^ 2 := by rw [co]; linarith
    have h5 : Real.sin (2 * Real.pi * x) ^ 2 = 1 - (1 - 2 * Real.sin θ ^ 2) ^ 2 := by rw [← h4]; linarith
    rw [mul_pow, h5, h4]; ring
  have d0 := nd_nonneg x
  have low : 2 * nd x ≤ Real.sin θ := by
    have h := Real.mul_le_sin (x := θ) (by rw [hθ]; positivity) (by rw [hθ]; have := nd_half x; nlinarith [Real.pi_pos])
    refine le_trans (le_of_eq ?_) h
    rw [hθ]; field_simp
  have pq : 0 ≤ p * (1 - p) := mul_nonneg p0 (by linarith)
  have b : ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤ Real.exp (-(8 * (p * (1 - p))) * nd x ^ 2) ^ 2 := by
    rw [sq, ← Real.exp_nat_mul]
    have : (2 * nd x) ^ 2 ≤ Real.sin θ ^ 2 := by gcongr
    have h := Real.add_one_le_exp (((2 : ℕ) : ℝ) * (-(8 * (p * (1 - p))) * nd x ^ 2))
    refine le_trans ?_ h
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left this pq]
  exact le_of_sq_le_sq b (Real.exp_pos _).le

/-- A discrete Gaussian sum. -/
lemma gauss_sum (N : ℕ) [NeZero N] {b : ℝ} (hb : 0 < b) : ∑ w : ZMod N, Real.exp (-(b * (w.valMinAbs : ℝ) ^ 2)) ≤ 4 * (1 + 1 / Real.sqrt b) := by
  have s0 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have pt : ∀ k : ℕ, Real.exp (-(b * (k : ℝ) ^ 2)) ≤ 2 * Real.exp (-Real.sqrt b) ^ k := by
    intro k
    rw [← Real.exp_nat_mul]
    have h2 : Real.exp (1 / 4) ≤ 2 := by
      have := Real.exp_bound_div_one_sub_of_interval (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      linarith
    calc _ ≤ Real.exp (1 / 4 + k * -Real.sqrt b) := by
          apply Real.exp_le_exp.2
          have := Real.sq_sqrt hb.le
          nlinarith [sq_nonneg (Real.sqrt b * k - 1 / 2)]
      _ = Real.exp (1 / 4) * Real.exp (k * -Real.sqrt b) := Real.exp_add _ _
      _ ≤ _ := by gcongr
  have r0 := Real.exp_pos (-Real.sqrt b)
  have r1 : Real.exp (-Real.sqrt b) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have geo : ∀ K : ℕ, ∑ k ∈ range K, Real.exp (-Real.sqrt b) ^ k ≤ 1 + 1 / Real.sqrt b := by
    intro K
    have g := mul_neg_geom_sum (Real.exp (-Real.sqrt b)) K
    have rK : 0 < Real.exp (-Real.sqrt b) ^ K := by positivity
    have : ∑ k ∈ range K, Real.exp (-Real.sqrt b) ^ k ≤ (1 - Real.exp (-Real.sqrt b))⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith)]; linarith
    refine this.trans ?_
    rw [inv_le_comm₀ (by linarith) (by positivity)]
    have : (1 + 1 / Real.sqrt b)⁻¹ = 1 - 1 / (1 + Real.sqrt b) := by field_simp; ring
    rw [this]
    have h : Real.exp (-Real.sqrt b) ≤ 1 / (1 + Real.sqrt b) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (Real.sqrt b)])
    linarith
  let f : ZMod N → ℕ × Bool := fun w => (w.valMinAbs.natAbs, decide (0 ≤ w.valMinAbs))
  have inj : Function.Injective f := by
    intro w w' h
    apply ZMod.injective_valMinAbs
    have h1 : w.valMinAbs.natAbs = w'.valMinAbs.natAbs := congrArg Prod.fst h
    have h2 : (0 ≤ w.valMinAbs) ↔ (0 ≤ w'.valMinAbs) := by simpa [f] using congrArg Prod.snd h
    omega
  calc _ = ∑ w : ZMod N, Real.exp (-(b * ((f w).1 : ℝ) ^ 2)) := by
        refine sum_congr rfl fun w _ => ?_
        congr 3
        show (w.valMinAbs : ℝ) ^ 2 = ((w.valMinAbs.natAbs : ℕ) : ℝ) ^ 2
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    _ = ∑ r ∈ univ.image f, Real.exp (-(b * (r.1 : ℝ) ^ 2)) := (sum_image (f := fun r : ℕ × Bool => Real.exp (-(b * (r.1 : ℝ) ^ 2))) (g := f) fun x _ y _ h => inj h).symm
    _ ≤ ∑ r ∈ range (N + 1) ×ˢ (univ : Finset Bool), Real.exp (-(b * (r.1 : ℝ) ^ 2)) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (Real.exp_pos _).le
        intro r hr
        obtain ⟨w, -, rfl⟩ := mem_image.1 hr
        have := ZMod.natAbs_valMinAbs_le w
        exact mem_product.2 ⟨mem_range.2 (by show w.valMinAbs.natAbs < N + 1; omega), mem_univ _⟩
    _ = 2 * ∑ k ∈ range (N + 1), Real.exp (-(b * (k : ℝ) ^ 2)) := by rw [sum_product]; simp [mul_sum]
    _ ≤ 2 * ∑ k ∈ range (N + 1), 2 * Real.exp (-Real.sqrt b) ^ k := by gcongr with k _; exact pt k
    _ = 4 * ∑ k ∈ range (N + 1), Real.exp (-Real.sqrt b) ^ k := by rw [← mul_sum]; ring
    _ ≤ _ := by gcongr; exact geo _

/-- The same sum over a shifted lattice. -/
lemma shift_sum (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    ∑ u : ZMod N, Real.exp (-(c * nd (θ + u.valMinAbs / N) ^ 2)) ≤ 4 * (1 + 2 * N / Real.sqrt c) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = round (θ * N) := ⟨_, rfl⟩
  have near : |θ - m / N| ≤ 1 / 2 / N := by
    have h := abs_sub_round (θ * N)
    rw [← hm] at h
    have : θ - m / N = (θ * N - m) / N := by field_simp
    rw [this, abs_div, abs_of_pos N0]; gcongr
  have each : ∀ u : ZMod N, dist (u + (m : ZMod N)) ^ 2 / 4 ≤ nd (θ + u.valMinAbs / N) ^ 2 := by
    intro u
    have e : dist (u + (m : ZMod N)) = nd (((u.valMinAbs + m : ℤ) : ℝ) / N) := by
      rw [nd_dist]; push_cast; simp
    have t : nd (((u.valMinAbs + m : ℤ) : ℝ) / N) ≤ nd (θ + u.valMinAbs / N) + 1 / 2 / N := by
      have e2 : ((u.valMinAbs + m : ℤ) : ℝ) / N = (θ + u.valMinAbs / N) + -(θ - m / N) := by push_cast; ring
      rw [e2]
      refine (nd_add _ _).trans (add_le_add le_rfl ?_)
      rw [nd_neg]
      exact (by simpa using nd_le (θ - m / N) 0 : nd (θ - m / N) ≤ |θ - m / N|).trans near
    rw [← e] at t
    have n0 := nd_nonneg (θ + u.valMinAbs / N)
    have d0 := dist_nonneg (u + (m : ZMod N))
    by_cases z : (u + (m : ZMod N)).valMinAbs = 0
    · have : dist (u + (m : ZMod N)) = 0 := by unfold dist; rw [z]; simp
      rw [this]; simpa using sq_nonneg _
    · have : 1 / N ≤ dist (u + (m : ZMod N)) := by
        unfold dist; gcongr; exact_mod_cast Int.one_le_abs z
      have h2 : dist (u + (m : ZMod N)) / 2 ≤ nd (θ + u.valMinAbs / N) := by
        have : 1 / 2 / (N : ℝ) = (1 / N) / 2 := by ring
        linarith
      calc _ = (dist (u + (m : ZMod N)) / 2) ^ 2 := by ring
        _ ≤ _ := by gcongr
  calc _ ≤ ∑ u : ZMod N, Real.exp (-(c * (dist (u + (m : ZMod N)) ^ 2 / 4))) := by
        gcongr with u _; exact each u
    _ = ∑ w : ZMod N, Real.exp (-(c * (dist w ^ 2 / 4))) := Equiv.sum_comp (Equiv.addRight (m : ZMod N)) fun w => Real.exp (-(c * (dist w ^ 2 / 4)))
    _ = ∑ w : ZMod N, Real.exp (-(c / (4 * N ^ 2) * (w.valMinAbs : ℝ) ^ 2)) := by
        refine sum_congr rfl fun w _ => ?_
        congr 2; unfold dist; rw [div_pow, sq_abs]; field_simp
    _ ≤ _ := gauss_sum N (by positivity)
    _ = _ := by
        congr 2
        rw [Real.sqrt_div hc.le, show (4 : ℝ) * N ^ 2 = (2 * N) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        field_simp

/-- The probability of a prescribed inner product together with a prescribed weight. -/
def atomw (p : ℝ) (v : Fin n → ZMod q) (t : ZMod q) (d : ℕ) : ℝ :=
  ∑ x : Fin n → Bool, if (∑ i, (if x i then v i else 0) = t ∧ #{i | x i = true} = d) then ∏ i, (if x i then p else 1 - p) else 0

lemma char_real [NeZero q] {N : ℕ} [NeZero N] (x : ZMod q) (u : ZMod N) :
    (ZMod.stdAddChar x : ℂ) * ZMod.stdAddChar u = Complex.exp (((2 * Real.pi * (x.valMinAbs / q + u.valMinAbs / N) : ℝ) : ℂ) * Complex.I) := by
  conv_lhs => rw [← ZMod.coe_valMinAbs x, ← ZMod.coe_valMinAbs u]
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add]; congr 1; push_cast; ring

/-- The phases of one frequency: the energies against all anchors are controlled at any shift. -/
lemma shift_anchor [NeZero q] (z : ZMod q) (v : Fin n → ZMod q) (y : ℝ) :
    ∑ b : Fin n, energy z (fun i => v i - v b) ≤ 4 * (n * ∑ i, nd ((z * v i).valMinAbs / q + y) ^ 2) := by
  calc _ ≤ ∑ b : Fin n, ∑ i, (2 * nd ((z * v i).valMinAbs / q + y) ^ 2 + 2 * nd ((z * v b).valMinAbs / q + y) ^ 2) := by
        refine sum_le_sum fun b _ => sum_le_sum fun i _ => ?_
        have e : dist (z * (v i - v b)) = nd ((((z * v i).valMinAbs - (z * v b).valMinAbs : ℤ) : ℝ) / q) := by
          rw [nd_dist]; congr 1; push_cast; ring
        have h1 : dist (z * (v i - v b)) ≤ nd ((z * v i).valMinAbs / q + y) + nd ((z * v b).valMinAbs / q + y) := by
          rw [e]
          have : (((z * v i).valMinAbs - (z * v b).valMinAbs : ℤ) : ℝ) / q = ((z * v i).valMinAbs / q + y) + -((z * v b).valMinAbs / q + y) := by push_cast; ring
          rw [this]
          exact (nd_add _ _).trans (by rw [nd_neg])
        have h0 := dist_nonneg (z * (v i - v b))
        nlinarith [sq_nonneg (nd ((z * v i).valMinAbs / q + y) - nd ((z * v b).valMinAbs / q + y))]
    _ = _ := by
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]; ring

/-- The mean of exponentials. -/
lemma exp_mean (n0 : 0 < n) (f : Fin n → ℝ) : Real.exp ((1 / n) * ∑ i, f i) ≤ (1 / n) * ∑ i, Real.exp (f i) := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have jen := convexOn_exp.map_sum_le (t := (univ : Finset (Fin n))) (w := fun _ => (1 / n : ℝ)) (p := f)
    (fun _ _ => by positivity) (by simp [nr.ne']) (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul, ← mul_sum] using jen

/-- One frequency, summed over the weight phase. -/
lemma phase_sum [NeZero q] (n0 : 0 < n) {s κ : ℝ} (hs : 0 < s) (hκ : κ ≤ s) (z : ZMod q) (v : Fin n → ZMod q) :
    ∑ u : ZMod (n + 1), Real.exp (-(8 * s * ∑ i, nd ((z * v i).valMinAbs / q + u.valMinAbs / (n + 1 : ℕ)) ^ 2)) ≤
      ((1 / n) * ∑ b : Fin n, Real.exp (-κ * energy z fun i => v i - v b)) * (4 * (1 + 2 * (n + 1 : ℕ) / Real.sqrt (4 * s * n))) := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨m, hm⟩ : ∃ m, m = (1 / n) * ∑ b : Fin n, Real.exp (-κ * energy z fun i => v i - v b) := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have first : ∀ y : ℝ, Real.exp (-(4 * s * ∑ i, nd ((z * v i).valMinAbs / q + y) ^ 2)) ≤ m := by
    intro y
    have a := shift_anchor z v y
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, nd ((z * v i).valMinAbs / q + y) ^ 2 := ⟨_, rfl⟩
    rw [← hS] at a ⊢
    rw [hm]
    refine le_trans (Real.exp_le_exp.2 ?_) (exp_mean n0 _)
    rw [← mul_sum]
    have E0 : 0 ≤ ∑ b : Fin n, energy z (fun i => v i - v b) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have h1 : κ * ∑ b : Fin n, energy z (fun i => v i - v b) ≤ s * (4 * (n * S)) := (mul_le_mul_of_nonneg_right hκ E0).trans (by gcongr)
    have h2 : (1 / n : ℝ) * (κ * ∑ b : Fin n, energy z (fun i => v i - v b)) ≤ (1 / n) * (s * (4 * (n * S))) := by gcongr
    have h3 : (1 / n : ℝ) * (s * (4 * (n * S))) = 4 * s * S := by field_simp
    linarith
  have second : ∀ y : ℝ, Real.exp (-(4 * s * ∑ i, nd ((z * v i).valMinAbs / q + y) ^ 2)) ≤ (1 / n) * ∑ i, Real.exp (-(4 * s * n * nd ((z * v i).valMinAbs / q + y) ^ 2)) := by
    intro y
    refine le_trans (le_of_eq ?_) (exp_mean n0 _)
    congr 1
    rw [sum_neg_distrib, ← mul_sum]; field_simp
  calc _ ≤ ∑ u : ZMod (n + 1), m * ((1 / n) * ∑ i, Real.exp (-(4 * s * n * nd ((z * v i).valMinAbs / q + u.valMinAbs / (n + 1 : ℕ)) ^ 2))) := by
        refine sum_le_sum fun u _ => ?_
        have : ∀ S : ℝ, Real.exp (-(8 * s * S)) = Real.exp (-(4 * s * S)) * Real.exp (-(4 * s * S)) := by intro S; rw [← Real.exp_add]; congr 1; ring
        rw [this]
        exact mul_le_mul (first _) (second _) (Real.exp_pos _).le m0
    _ = m * ((1 / n) * ∑ i, ∑ u : ZMod (n + 1), Real.exp (-(4 * s * n * nd ((z * v i).valMinAbs / q + u.valMinAbs / (n + 1 : ℕ)) ^ 2))) := by
        rw [← mul_sum, ← mul_sum, sum_comm]
    _ ≤ m * ((1 / n) * ∑ _i : Fin n, 4 * (1 + 2 * (n + 1 : ℕ) / Real.sqrt (4 * s * n))) := by
        gcongr with i _
        exact shift_sum (n + 1) (by positivity) _
    _ = _ := by rw [← hm]; congr 1; simp; field_simp

lemma indicator [NeZero q] (y t : ZMod q) : (if y = t then (1 : ℂ) else 0) = 1 / q * ∑ z : ZMod q, ZMod.stdAddChar (z * (y - t)) := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h := AddChar.sum_mulShift (y - t) (ZMod.isPrimitive_stdAddChar q)
  rw [show ∑ z : ZMod q, (ZMod.stdAddChar (z * (y - t)) : ℂ) = _ from h, ZMod.card]
  simp only [sub_eq_zero]
  split_ifs
  · have : (q : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
    field_simp
  · simp

lemma atomw_fourier [NeZero q] {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (v : Fin n → ZMod q) (t : ZMod q) {d : ℕ} (hd : d ≤ n) :
    atomw p v t d ≤ 1 / q * ∑ z : ZMod q, (1 / (n + 1 : ℕ) * ∑ u : ZMod (n + 1),
      Real.exp (-(8 * (p * (1 - p)) * ∑ i, nd ((z * v i).valMinAbs / q + u.valMinAbs / (n + 1 : ℕ)) ^ 2))) := by
  let χ : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  let ψ : AddChar (ZMod (n + 1)) ℂ := ZMod.stdAddChar
  let F : ZMod q → ZMod (n + 1) → ℂ := fun z u => ∏ i, (((1 - p : ℝ) : ℂ) + (p : ℂ) * (χ (z * v i) * ψ u))
  have pr : ∀ z u, F z u = ∑ x : Fin n → Bool, χ (z * ∑ i, (if x i then v i else 0)) * ψ (u * ((#{i | x i = true} : ℕ) : ZMod (n + 1))) * ((∏ i, (if x i then p else 1 - p) : ℝ) : ℂ) := by
    intro z u
    have h := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) (fun i b => (if b then (p : ℂ) * (χ (z * v i) * ψ u) else ((1 - p : ℝ) : ℂ))))
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Fintype.piFinset_univ] at h
    calc _ = ∏ i, ((p : ℂ) * (χ (z * v i) * ψ u) + ((1 - p : ℝ) : ℂ)) := prod_congr rfl fun i _ => add_comm _ _
      _ = _ := h
      _ = _ := by
        refine sum_congr rfl fun x _ => ?_
        have c : ((#{i | x i = true} : ℕ) : ZMod (n + 1)) = ∑ i, if x i then 1 else 0 := by rw [card_filter]; push_cast; rfl
        rw [c, mul_sum, mul_sum, char_sum, char_sum, Complex.ofReal_prod, ← prod_mul_distrib, ← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        split_ifs
        · rw [mul_one]; ring
        · simp
  have wt : ∀ x : Fin n → Bool, #{i | x i = true} = d ↔ ((#{i | x i = true} : ℕ) : ZMod (n + 1)) = d := by
    intro x
    have : #{i | x i = true} ≤ n := (card_le_univ _).trans (by simp)
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have main : ((atomw p v t d : ℝ) : ℂ) = 1 / q * ∑ z : ZMod q, (1 / (n + 1 : ℕ) * ∑ u : ZMod (n + 1), χ (-(z * t)) * ψ (-(u * d)) * F z u) := by
    have each : ∀ x : Fin n → Bool, (((if (∑ i, (if x i then v i else 0) = t ∧ #{i | x i = true} = d) then ∏ i, (if x i then p else 1 - p) else 0 : ℝ)) : ℂ) =
        1 / q * ∑ z : ZMod q, (1 / (n + 1 : ℕ) * ∑ u : ZMod (n + 1), χ (-(z * t)) * ψ (-(u * d)) * (χ (z * ∑ i, (if x i then v i else 0)) * ψ (u * ((#{i | x i = true} : ℕ) : ZMod (n + 1))) * ((∏ i, (if x i then p else 1 - p) : ℝ) : ℂ))) := by
      intro x
      have e : (((if (∑ i, (if x i then v i else 0) = t ∧ #{i | x i = true} = d) then ∏ i, (if x i then p else 1 - p) else 0 : ℝ)) : ℂ) =
          (if ∑ i, (if x i then v i else 0) = t then (1 : ℂ) else 0) * (if ((#{i | x i = true} : ℕ) : ZMod (n + 1)) = d then (1 : ℂ) else 0) * ((∏ i, (if x i then p else 1 - p) : ℝ) : ℂ) := by
        by_cases h1 : ∑ i, (if x i then v i else 0) = t
        · by_cases h2 : #{i | x i = true} = d
          · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left ((wt x).1 h2)]; ring
          · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right (fun h => h2 ((wt x).2 h))]; simp
        · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; simp
      rw [e, indicator, indicator, mul_assoc, mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun z _ => ?_
      have r : ∀ A c S w : ℂ, A * (c * S * w) = c * (S * (A * w)) := by intros; ring
      rw [r, sum_mul]
      congr 1
      refine sum_congr rfl fun u _ => ?_
      have a1 : χ (z * (∑ i, (if x i then v i else 0) - t)) = χ (-(z * t)) * χ (z * ∑ i, (if x i then v i else 0)) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      have a2 : ψ (u * (((#{i | x i = true} : ℕ) : ZMod (n + 1)) - d)) = ψ (-(u * d)) * ψ (u * ((#{i | x i = true} : ℕ) : ZMod (n + 1))) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      show ψ _ * (χ _ * _) = _
      rw [a1, a2]; ring
    unfold atomw
    rw [Complex.ofReal_sum]
    simp only [each, pr]
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
  have a0 : 0 ≤ atomw p v t d := sum_nonneg fun x _ => by
    split_ifs
    · exact prod_nonneg fun i _ => by split_ifs <;> linarith
    · exact le_rfl
  have nF : ∀ z u, ‖χ (-(z * t)) * ψ (-(u * d)) * F z u‖ ≤ Real.exp (-(8 * (p * (1 - p)) * ∑ i, nd ((z * v i).valMinAbs / q + u.valMinAbs / (n + 1 : ℕ)) ^ 2)) := by
    intro z u
    have u1 : ‖χ (-(z * t))‖ = 1 := by show ‖(ZMod.stdAddChar (-(z * t)) : ℂ)‖ = 1; rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
    have u2 : ‖ψ (-(u * d))‖ = 1 := by show ‖(ZMod.stdAddChar (-(u * (d : ZMod (n + 1)))) : ℂ)‖ = 1; rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
    rw [norm_mul, norm_mul, u1, u2, one_mul, one_mul, norm_prod, mul_sum, ← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    have := factor_real p0 p1 ((z * v i).valMinAbs / q + u.valMinAbs / (n + 1 : ℕ))
    rw [← char_real] at this
    rw [← neg_mul]; exact this
  calc atomw p v t d = ‖((atomw p v t d : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg a0]
    _ ≤ 1 / q * ∑ z : ZMod q, ‖(1 / (n + 1 : ℕ) * ∑ u : ZMod (n + 1), χ (-(z * t)) * ψ (-(u * d)) * F z u : ℂ)‖ := by
        rw [main, norm_mul]
        have : ‖(1 / q : ℂ)‖ = 1 / q := by simp
        rw [this]; gcongr; exact norm_sum_le _ _
    _ ≤ _ := by
        gcongr with z _
        rw [norm_mul]
        have : ‖(1 / (n + 1 : ℕ) : ℂ)‖ = 1 / (n + 1 : ℕ) := by rw [norm_div, norm_one, Complex.norm_natCast]
        rw [this]
        gcongr
        exact (norm_sum_le _ _).trans (sum_le_sum fun u _ => nF z u)

/-- One new column with its weight costs a further factor of order 1/sqrt n. -/
theorem atomw_le [NeZero q] (n0 : 0 < n) {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (v : Fin n → ZMod q) (t : ZMod q) (d : ℕ) :
    atomw p v t d ≤ 40 / η / Real.sqrt n * T (η / 8) v := by
  have nr : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have sn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have T0 : 0 ≤ T (η / 8) v := le_trans (by unfold term; positivity) (term_le (η / 8) v ⟨0, n0⟩)
  by_cases hd : d ≤ n
  swap
  · have : atomw p v t d = 0 := sum_eq_zero fun x _ => ite_eq_right fun h => by
      have : #{i | x i = true} ≤ n := (card_le_univ _).trans (by simp)
      omega
    rw [this]; positivity
  obtain ⟨s, hs⟩ : ∃ s, s = p * (1 - p) := ⟨_, rfl⟩
  have s1 : η / 2 ≤ s := by rw [hs]; nlinarith
  have s0 : 0 < s := by linarith
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * (1 + 2 * ((n + 1 : ℕ) : ℝ) / Real.sqrt (4 * s * n)) := ⟨_, rfl⟩
  have K1 : 1 / ((n + 1 : ℕ) : ℝ) * K ≤ 40 / η / Real.sqrt n := by
    have r : η * Real.sqrt n ≤ Real.sqrt (4 * s * n) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have : η ^ 2 ≤ 4 * s := by nlinarith
      gcongr
    have r2 : 2 * ((n + 1 : ℕ) : ℝ) / Real.sqrt (4 * s * n) ≤ 2 * ((n + 1 : ℕ) : ℝ) / (η * Real.sqrt n) := by gcongr
    have sq : Real.sqrt n ≤ n + 1 := by
      have := Real.sqrt_le_sqrt (show (n : ℝ) ≤ (n + 1) ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    have r3 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (η * Real.sqrt n) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; nlinarith
    calc _ ≤ 1 / ((n + 1 : ℕ) : ℝ) * (4 * (1 + 2 * ((n + 1 : ℕ) : ℝ) / (η * Real.sqrt n))) := by rw [hK]; gcongr
      _ = 4 * (1 / ((n + 1 : ℕ) : ℝ)) + 8 * (1 / (η * Real.sqrt n)) := by field_simp; ring
      _ ≤ 12 * (1 / (η * Real.sqrt n)) := by linarith
      _ ≤ 40 * (1 / (η * Real.sqrt n)) := by gcongr; norm_num
      _ = _ := by field_simp
  calc atomw p v t d ≤ _ := atomw_fourier (by linarith) (by linarith) v t hd
    _ ≤ 1 / q * ∑ z : ZMod q, (1 / ((n + 1 : ℕ) : ℝ) * (((1 / n) * ∑ b : Fin n, Real.exp (-(η / 8) * energy z fun i => v i - v b)) * K)) := by
        gcongr with z _
        rw [hK, ← hs]
        exact phase_sum n0 s0 (by linarith) z v
    _ = (1 / ((n + 1 : ℕ) : ℝ) * K) * ((1 / n) * ∑ b : Fin n, term (η / 8) v b) := by
        unfold term
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun z _ => by ring
    _ ≤ (40 / η / Real.sqrt n) * ((1 / n) * ∑ _b : Fin n, T (η / 8) v) := by
        have t0 : 0 ≤ (1 / n : ℝ) * ∑ b : Fin n, term (η / 8) v b := mul_nonneg (by positivity) (sum_nonneg fun b _ => by unfold term; positivity)
        gcongr with b _
        exact term_le _ _ _
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

end SquaresAt
