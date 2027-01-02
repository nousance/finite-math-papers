module

public import Review.DiagonalExpansionProof.Curve
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # The first order expansion of the permanent -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset
open scoped Nat Classical

variable {n : ℕ}

/-- det(1 - z^2 T T^t)^(-1/2). -/
def Gf (T : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : ℝ := (1 - z ^ 2 • (T * T.transpose)).det ^ (-(1 / 2) : ℝ)

/-- Q (1 + Q)^(-1). -/
def Bf (T : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := blk T * (1 + blk T)⁻¹

/-- The normalized permanent at z = 1. -/
def pf (T : Matrix (Fin n) (Fin n) ℝ) : ℝ := (n : ℝ) ^ n / n ! * ∑ s : Equiv.Perm (Fin n), ∏ i, (1 / (n : ℝ) + T i (s i))

/-- The first correction with numbers. -/
def Rf (B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : ℝ :=
  -(3 / 4) * ∑ i, B i i ^ 2 + 1 / 3 * ∑ i, ∑ j, B i j ^ 3 + 1 / 2 * ∑ i, ∑ j, B i i * B i j * B j j

/-- The value of the resolvent series at 1. -/
theorem ev_B {T : Matrix (Fin n) (Fin n) ℝ} {l : ℝ} {c : ℝ} (l1 : 1 ≤ l) (hB : ∀ a b, Bd l (B (blk T) a b) c) (a b : Fin n ⊕ Fin n) :
    ev (B (blk T) a b) = Bf T a b := by
  have l0 : 0 ≤ l := by linarith
  have hR : ∀ a b, Bd l (R (blk T) a b) (1 + c) := by
    intro a b
    have : R (blk T) a b = (if a = b then 1 else 0) - B (blk T) a b := by rw [B_eq]; ring
    rw [this]
    refine Bd.sub l0 ?_ (hB a b)
    split_ifs
    · exact Bd.one
    · intro K; simp
  set r : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of fun a b => ev (R (blk T) a b) with hr
  have X1 : Bd l PowerSeries.X l := by
    intro K
    rw [nrm]
    by_cases h : 1 ∈ range (K + 1)
    · rw [sum_eq_single_of_mem 1 h (fun k _ hk => by rw [PowerSeries.coeff_X, if_neg hk]; simp)]; simp [PowerSeries.coeff_X]
    · rw [sum_eq_zero (fun k hk => by rw [PowerSeries.coeff_X, if_neg (show ¬ k = 1 by rintro rfl; exact h hk)]; simp)]; exact l0
  have evX : ev PowerSeries.X = 1 := by
    rw [ev, tsum_eq_single 1 (fun k hk => by rw [PowerSeries.coeff_X, if_neg hk])]; simp [PowerSeries.coeff_X]
  have h1 : r * (1 + blk T) = 1 := by
    ext a b
    have h := congrArg ev (R_eq (blk T) a b)
    have s1 : ∀ k ∈ univ, Bd l (blk T k b • R (blk T) a k) (|blk T k b| * (1 + c)) := fun k _ => Bd.smul _ (hR a k)
    rw [ev_add l1 (hR a b) (X1.mul l0 (Bd.sum l0 univ s1)), ev_mul l1 X1 (Bd.sum l0 univ s1), evX, one_mul, ev_sum l1 univ s1] at h
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply]
    simp only [ev_smul] at h
    have e : ∑ k, r a k * blk T k b = ∑ k, blk T k b * ev (R (blk T) a k) := sum_congr rfl fun k _ => by rw [hr]; exact mul_comm _ _
    rw [e]; refine h.trans ?_
    split_ifs
    · exact ev_one
    · simp [ev]
  have h2 : (1 + blk T)⁻¹ = r := Matrix.inv_eq_left_inv h1
  have h3 : (1 + blk T) * r = 1 := mul_eq_one_comm.mp h1
  have h4 : Bf T = 1 - r := by
    rw [Bf, h2, eq_sub_iff_add_eq, ← h3, Matrix.add_mul, Matrix.one_mul, add_comm]
  rw [h4, Matrix.sub_apply, Matrix.one_apply, B_eq]
  have : ev ((if a = b then 1 else 0) - R (blk T) a b) = ev (if a = b then 1 else 0 : PowerSeries ℝ) - ev (R (blk T) a b) := by
    have d1 : Bd l (if a = b then 1 else 0 : PowerSeries ℝ) 1 := by
      split_ifs
      · exact Bd.one
      · intro K; simp
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (R (blk T) a b), ev_add l1 d1 (Bd.smul _ (hR a b)), ev_smul]; ring
  rw [this]
  congr 1
  split_ifs
  · exact ev_one
  · simp [ev]

theorem ev_R1 {T : Matrix (Fin n) (Fin n) ℝ} {l : ℝ} {c : ℝ} (l1 : 1 ≤ l) (hB : ∀ a b, Bd l (B (blk T) a b) c) :
    ev (R1 (blk T)) = Rf (Bf T) := by
  have l0 : 0 ≤ l := by linarith
  have m2 : ∀ a b a' b', Bd l (B (blk T) a b * B (blk T) a' b') (c * c) := fun a b a' b' => (hB a b).mul l0 (hB a' b')
  have m3 : ∀ a b a' b' a'' b'', Bd l (B (blk T) a b * B (blk T) a' b' * B (blk T) a'' b'') (c * c * c) :=
    fun a b a' b' a'' b'' => (m2 a b a' b').mul l0 (hB a'' b'')
  have s1 : ∀ i ∈ univ, Bd l (B (blk T) i i * B (blk T) i i) (c * c) := fun i _ => m2 i i i i
  have s2 : ∀ i, ∀ j ∈ univ, Bd l (B (blk T) i j * B (blk T) i j * B (blk T) i j) (c * c * c) := fun i j _ => m3 i j i j i j
  have s3 : ∀ i, ∀ j ∈ univ, Bd l (B (blk T) i i * B (blk T) i j * B (blk T) j j) (c * c * c) := fun i j _ => m3 i i i j j j
  have S2 := fun i (_ : i ∈ univ) => Bd.sum l0 univ (s2 i)
  have S3 := fun i (_ : i ∈ univ) => Bd.sum l0 univ (s3 i)
  rw [R1, ev_add l1 ((Bd.smul _ (Bd.sum l0 univ s1)).add l0 (Bd.smul _ (Bd.sum l0 univ S2))) (Bd.smul _ (Bd.sum l0 univ S3)),
    ev_add l1 (Bd.smul _ (Bd.sum l0 univ s1)) (Bd.smul _ (Bd.sum l0 univ S2)), ev_smul, ev_smul, ev_smul,
    ev_sum l1 univ s1, ev_sum l1 univ S2, ev_sum l1 univ S3, Rf]
  congr 1
  · congr 1
    · congr 1; exact sum_congr rfl fun i _ => by rw [ev_mul l1 (hB _ _) (hB _ _), ev_B l1 hB]; ring
    · congr 1; refine sum_congr rfl fun i _ => ?_
      rw [ev_sum l1 univ (s2 i)]
      exact sum_congr rfl fun j _ => by rw [ev_mul l1 (m2 _ _ _ _) (hB _ _), ev_mul l1 (hB _ _) (hB _ _), ev_B l1 hB]; ring
  · congr 1; refine sum_congr rfl fun i _ => ?_
    rw [ev_sum l1 univ (s3 i)]
    exact sum_congr rfl fun j _ => by rw [ev_mul l1 (m2 _ _ _ _) (hB _ _), ev_mul l1 (hB _ _) (hB _ _), ev_B l1 hB, ev_B l1 hB, ev_B l1 hB]

/-- Nonnegative coefficients. -/
theorem G_nonneg {G g : PowerSeries ℝ} (G0 : PowerSeries.coeff 0 G = 1) (hG : D G = g * G) (hg : ∀ k, 0 ≤ PowerSeries.coeff k g)
    (g0 : PowerSeries.coeff 0 g = 0) (k : ℕ) : 0 ≤ PowerSeries.coeff k G := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [G0]; norm_num
    · have h := congrArg (PowerSeries.coeff k) hG
      rw [coeff_D, PowerSeries.coeff_mul] at h
      have : 0 ≤ ∑ p ∈ antidiagonal k, PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 G := by
        refine sum_nonneg fun p hp => ?_
        have hs := mem_antidiagonal.mp hp
        rcases Nat.eq_zero_or_pos p.1 with h0 | h0
        · rw [h0, g0, zero_mul]
        · exact mul_nonneg (hg _) (ih _ (by omega))
      rw [← h] at this
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      exact nonneg_of_mul_nonneg_right this hk'

set_option maxHeartbeats 3000000 in
/-- The theorem for m ≥ 1, with elementary hypotheses. -/
theorem main_pos {A r : ℝ} (A0 : 0 < A) (r0 : 0 < r) (r1 : r < 1) : ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ) (T : Matrix (Fin n) (Fin n) ℝ),
    1 ≤ m → Good T m A r →
    |pf T - Gf T 1 * (1 + Rf (Bf T)) - deriv (deriv (Gf T)) 1 / (2 * n)| ≤ c * m / n ^ 3 ∧ 1 ≤ Gf T 1 := by
  set x := (1 - r) / 16 with hx
  have x0 : 0 < x := by rw [hx]; linarith
  have x1 : x < 1 / 16 := by rw [hx]; linarith
  set q := 1 + x with hq
  have q1 : 1 < q := by linarith
  set p := q * q with hp
  have p1 : 1 < p := by rw [hp]; nlinarith
  set l := p * p with hl
  have l1 : 1 < l := by rw [hl]; nlinarith
  have lr : l * r < 1 := by
    have : l ≤ 1 + 15 * x := by
      rw [hl, hp, hq]
      nlinarith [mul_pos x0 x0, mul_pos (mul_pos x0 x0) x0, mul_pos (mul_pos (mul_pos x0 x0) x0) x0]
    have h2 : l * r ≤ (1 + 15 * x) * r := mul_le_mul_of_nonneg_right this r0.le
    have h3 : (1 + 15 * x) * r < 1 := by rw [hx]; nlinarith
    linarith
  set C := cst A r l with hC
  have C1 : 1 ≤ C := by
    rw [hC, cst]; have : 0 < 1 - l * r := by linarith
    have : 0 < A * l + 2 * A ^ 2 * l ^ 2 / (1 - l * r) := by positivity
    linarith
  have C0 : 0 < C := by linarith
  have cg := grow_ge C0.le
  have cg0 : 0 < grow C := by linarith
  have n10 : 0 < N1 C := by have : 0 ≤ c1 C := by rw [c1]; positivity
                            rw [N1]; positivity
  have c20 : 0 ≤ c2 C := by have : 0 ≤ c1 C := by rw [c1]; positivity
                            rw [c2]; positivity
  set δ := min (1 - 1 / p) (min (1 / (512 * C ^ 3)) (1 / (2 * N1 C))) with hδ
  have δ0 : 0 < δ := by
    refine lt_min ?_ (lt_min (by positivity) (by positivity))
    rw [sub_pos, div_lt_one (by linarith)]; exact p1
  have δ1 : δ ≤ 1 - 1 / p := min_le_left _ _
  have δ2 : δ ≤ 1 / (512 * C ^ 3) := (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ 1 / (2 * N1 C) := (min_le_right _ _).trans (min_le_right _ _)
  set a := l * A / (1 - l * r) with ha
  have a0 : 0 ≤ a := by have : 0 < 1 - l * r := by linarith
                        positivity
  obtain ⟨c5, c50, hc5⟩ := assemble p1 δ0 δ1 a a0
  obtain ⟨d1, d10, hd1⟩ := Bd.D (q := p) p1
  obtain ⟨d2, d20, hd2⟩ := Bd.D (q := q) q1
  set h' := 2 * C * grow C + 18 * C ^ 4 * grow C with hh'
  have h'0 : 0 < h' := by positivity
  set cc := 2 * grow C * c2 C + c5 * h' + c5 + d1 * d2 * (18 * C ^ 4 * grow C) + d1 * (18 * C ^ 4 * grow C) with hcc
  refine ⟨cc, by positivity, ?_⟩
  intro n m T hm H
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast H.n1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast H.mn
  set Z := ∑ i, wt T m i with hZ
  have Z0 : 0 ≤ Z := sum_nonneg fun i _ => wt0 H i
  have Z2 : Z ≤ 2 * m := wt_sum H
  have Zn : Z ≤ 2 * n := Z2.trans (by linarith)
  have PR := fun K => pre H l1.le lr K
  obtain ⟨v, μ, μ0, v1, v2, tv⟩ := svd T
  have tge := tg_eq v2 v1 tv
  have tg0 : PowerSeries.coeff 0 (tg (blk T)) = 0 := by rw [tge, map_sum]; exact sum_eq_zero fun l _ => by simp [tl]
  obtain ⟨G, G0, hG⟩ := exists_solution (tg (blk T)) tg0
  have GB := fun K => G_bounds (PR K) Zn G0 hG
  have bG : Bd l G (grow C) := fun K => (GB K).2.1
  have bR : Bd l (R1 (blk T)) (9 * C ^ 4 * Z / n ^ 2) := fun K => (GB K).2.2.1
  have bG1 : Bd l (G - 1) (C * grow C * Z / n) := fun K => (GB K).2.2.2.1
  have bB : ∀ a b, Bd l (B (blk T) a b) (C / n) := fun a b K => (PR K).ent a b
  set F := G * (1 + R1 (blk T)) with hF
  have F0 : PowerSeries.coeff 0 F = 1 := by
    have h1 := coeff_zero_R1 (PR 0)
    simp only [PowerSeries.coeff_zero_eq_constantCoeff] at h1 G0 ⊢
    rw [hF, map_mul, map_add, h1, G0]; simp
  have bGR : Bd l (G * R1 (blk T)) (grow C * (9 * C ^ 4 * Z / n ^ 2)) := bG.mul (by positivity) bR
  have bF : Bd l (F - 1) (C * grow C * Z / n + grow C * (9 * C ^ 4 * Z / n ^ 2)) := by
    have : F - 1 = (G - 1) + G * R1 (blk T) := by rw [hF]; ring
    rw [this]; exact bG1.add (by positivity) bGR
  have hhb : C * grow C * Z / n + grow C * (9 * C ^ 4 * Z / n ^ 2) ≤ h' * m / n := by
    have b1 : C * grow C * Z / n ≤ C * grow C * (2 * m) / n := by gcongr
    have b2 : grow C * (9 * C ^ 4 * Z / n ^ 2) ≤ grow C * (9 * C ^ 4 * (2 * m) / n) := by
      have : (n : ℝ) ≤ n ^ 2 := by nlinarith
      gcongr
    calc _ ≤ C * grow C * (2 * m) / n + grow C * (9 * C ^ 4 * (2 * m) / n) := add_le_add b1 b2
      _ = _ := by rw [hh']; ring
  -- the comparison degree by degree
  have step : ∀ K : ℕ, (K : ℝ) ≤ δ * n → ∑ k ∈ range (K + 1), |pk T k - PowerSeries.coeff k F| * l ^ k ≤ 2 * grow C * c2 C * m / n ^ 3 := by
    intro K hK
    by_cases hN : N1 C ≤ n
    · have hK' : 512 * C ^ 3 * K ≤ n := by
        have : (K : ℝ) ≤ 1 / (512 * C ^ 3) * n := hK.trans (by gcongr)
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at this; linarith
      have := (divide (small H l1.le lr K hK') Zn hN G0 hG).1
      have e : ∑ k ∈ range (K + 1), |pk T k - PowerSeries.coeff k F| * l ^ k = nrm K l (M (blk T) 0 - F) :=
        sum_congr rfl fun k _ => by rw [map_sub]; rfl
      rw [e]
      refine this.trans ?_
      calc _ ≤ grow C * c2 C * (2 * m) / n ^ 3 := by gcongr
        _ = _ := by ring
    · push Not at hN
      have : (K : ℝ) < 1 := by
        have h1 : δ * n ≤ 1 / (2 * N1 C) * N1 C := by gcongr
        have h2 : 1 / (2 * N1 C) * N1 C = 1 / 2 := by field_simp
        linarith
      have K0 : K = 0 := by have : K < 1 := by exact_mod_cast this
                            omega
      rw [K0]
      have : pk T 0 = 1 := coeff_zero_F _
      simp only [zero_add, range_one, sum_singleton]
      rw [this, F0]; simp; positivity
  have tb : ∀ k ≤ n, |om n k * pk T k| * l ^ k ≤ Real.exp 1 * (n + 1) * Real.exp (a * √n) := by
    intro k hk
    refine (tail H l1.le lr hk).trans ?_
    have : l * (A * √m) / (1 - l * r) ≤ a * √n := by
      have : 0 < 1 - l * r := by linarith
      calc _ = a * √m := by rw [ha]; ring
        _ ≤ _ := by gcongr
    gcongr
  obtain ⟨Sw, main⟩ := hc5 n H.n1 (pk T) F _ _ F0 step bF tb
  -- the value of the polynomial
  have e1 : ∑ k ∈ range (n + 1), om n k * pk T k = pf T := by
    have := permanent (RingHom.id ℝ) H.n1 T 1
    simp only [RingHom.id_apply, one_mul, one_pow, mul_one] at this
    rw [pf, this]
  -- the value of the series
  have bG' : Bd p (D G) (d1 * grow C) := hd1 _ _ bG
  have bGR' : Bd p (D (G * R1 (blk T))) (d1 * (grow C * (9 * C ^ 4 * Z / n ^ 2))) := hd1 _ _ bGR
  have bF' : Bd l F (grow C + grow C * (9 * C ^ 4 * Z / n ^ 2)) := by
    have : F = G + G * R1 (blk T) := by rw [hF]; ring
    rw [this]; exact bG.add (by positivity) bGR
  have bDF : Bd p (D F) (d1 * (grow C + grow C * (9 * C ^ 4 * Z / n ^ 2))) := hd1 _ _ bF'
  have bDDF := hd2 _ _ bDF
  have down : ∀ {f : PowerSeries ℝ} {c : ℝ}, Bd l f c → Bd p f c := fun {f c} hf K => by
    refine le_trans (sum_le_sum fun k _ => ?_) (hf K)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith) k) (abs_nonneg _)
  have down' : ∀ {f : PowerSeries ℝ} {c : ℝ}, Bd p f c → Bd q f c := fun {f c} hf K => by
    refine le_trans (sum_le_sum fun k _ => ?_) (hf K)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith) k) (abs_nonneg _)
  have e2 : ∑' k, wk n k * PowerSeries.coeff k F = ev F + (1 / (2 * n)) * (ev (D (D F)) - ev (D F)) := by
    have t : ∀ k, wk n k * PowerSeries.coeff k F =
        PowerSeries.coeff k F + 1 / (2 * n) * (PowerSeries.coeff k (D (D F)) - PowerSeries.coeff k (D F)) := by
      intro k; rw [wk, coeff_D, coeff_D]; ring
    rw [tsum_congr t, (bF'.summable l1.le).tsum_add (((bDDF.summable q1.le).sub (bDF.summable p1.le)).mul_left _), tsum_mul_left,
      (bDDF.summable q1.le).tsum_sub (bDF.summable p1.le)]
    rfl
  -- G through the singular values
  have μr : ∀ l, μ l ≤ r ^ 2 := by
    intro t
    have h := H.op (v t)
    have a2 : ∑ j, v t j ^ 2 = 1 := by
      have := v1 t t; rw [if_pos rfl] at this; rw [← this]; exact sum_congr rfl fun i _ => sq _
    have a1 : ∑ i, (∑ j, T i j * v t j) ^ 2 = μ t := by
      calc _ = ∑ j, v t j * ∑ i, T i j * ∑ k, T i k * v t k := by
            simp only [mul_sum]; rw [sum_comm]
            refine sum_congr rfl fun i _ => ?_
            rw [sq, sum_mul_sum]
            exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
        _ = μ t * ∑ j, v t j ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [tv]; ring
        _ = _ := by rw [a2, mul_one]
    rwa [a1, a2, mul_one] at h
  have qr : q * r < 1 := by nlinarith
  have pr' : q * q * r < 1 := by nlinarith
  obtain ⟨f0, f1, f2⟩ := curve (f := Gf T) r0.le (fun l => ⟨μ0 l, μr l⟩) q1 qr (fun z => by rw [Gf, det_eq v1 tv])
  have tB : ∀ t ∈ univ, Bd p (tl (μ t)) (1 / (1 - p * r)) := fun t _ => tl_Bd (μ0 t) r0.le (μr t) (by positivity) (by nlinarith)
  have hG' : D G = (∑ t, tl (μ t)) * G := by rw [← tge]; exact hG
  have evG2 : ev G * ev G * ∏ t, (1 - μ t) = 1 := by
    have h := congrArg ev (G_sq G0 hG')
    have pe : ∀ s : Finset (Fin n), (∃ c, Bd l (∏ t ∈ s, fl (μ t)) c) ∧ ev (∏ t ∈ s, fl (μ t)) = ∏ t ∈ s, (1 - μ t) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨⟨1, by simpa using Bd.one⟩, by simpa using ev_one⟩
      | insert b s hb ih =>
        obtain ⟨⟨c, hc⟩, ih2⟩ := ih
        obtain ⟨c', hc'⟩ := fl_Bd (μ b) l (by positivity)
        refine ⟨⟨_, by rw [prod_insert hb]; exact hc'.mul (by positivity) hc⟩, ?_⟩
        rw [prod_insert hb, prod_insert hb, ev_mul l1.le hc' hc, ev_fl, ih2]
    obtain ⟨⟨c, hc⟩, h2⟩ := pe univ
    rw [ev_mul l1.le (bG.mul (by positivity) bG) hc, ev_mul l1.le bG bG, h2, ev_one] at h
    exact h
  have evG1 : 1 ≤ ev G := by
    have nn := G_nonneg G0 hG' (fun k => by
      rw [map_sum]; refine sum_nonneg fun t _ => ?_
      rw [tl, PowerSeries.coeff_mk]; split_ifs
      · exact le_rfl
      · exact pow_nonneg (μ0 t) _) (by rw [← tge]; exact tg0)
    have := (bG.summable l1.le).sum_le_tsum {0} (fun k _ => nn k)
    rw [sum_singleton, G0] at this; exact this
  have evGf : ev G = Gf T 1 := by
    have pp : 0 < ∏ t, (1 - μ t) := prod_pos fun t _ => by have := a_lt (μ0 t) r0.le (μr t) q1 pr'; linarith
    have : ev G ^ 2 = Gf T 1 ^ 2 := by
      apply mul_right_cancel₀ pp.ne'; rw [f1, sq, evG2]
    exact (pow_left_inj₀ (by linarith) f0.le (by norm_num)).mp this
  refine ⟨?_, by rw [← evGf]; exact evG1⟩
  have e3 : ev (D (D G)) - ev (D G) = deriv (deriv (Gf T)) 1 := by
    have tBs := Bd.sum (by positivity : 0 ≤ p) univ tB
    have tB' : ∀ t ∈ univ, Bd q (D (tl (μ t))) (d2 * (1 / (1 - p * r))) := fun t _ => hd2 _ _ (tB t (mem_univ t))
    have u1 : ev (∑ t, tl (μ t)) = ∑ t, μ t / (1 - μ t) := by
      rw [ev_sum p1.le univ tB]; exact sum_congr rfl fun t _ => ev_tl (μ0 t) r0.le (μr t) q1 pr'
    have u2 : ev (D (∑ t, tl (μ t))) = ∑ t, 2 * μ t / (1 - μ t) ^ 2 := by
      rw [D_sum, ev_sum q1.le univ tB']; exact sum_congr rfl fun t _ => ev_Dtl (μ0 t) r0.le (μr t) q1 pr'
    have w1 : ev (D G) = (∑ t, μ t / (1 - μ t)) * ev G := by rw [hG', ev_mul p1.le tBs (down bG), u1]
    have tD : Bd q (D (∑ t, tl (μ t))) (∑ _t : Fin n, d2 * (1 / (1 - p * r))) := by rw [D_sum]; exact Bd.sum (by positivity) univ tB'
    have w2 : ev (D (D G)) = (∑ t, 2 * μ t / (1 - μ t) ^ 2) * ev G + (∑ t, μ t / (1 - μ t)) * ev (D G) := by
      have : D (D G) = D (∑ t, tl (μ t)) * G + (∑ t, tl (μ t)) * D G := by nth_rw 1 [hG']; rw [D_mul]
      rw [this, ev_add q1.le (tD.mul (by positivity) (down' (down bG))) ((down' tBs).mul (by positivity) (down' bG')),
        ev_mul q1.le tD (down' (down bG)), ev_mul q1.le (down' tBs) (down' bG'), u1, u2]
    rw [w2, w1, f2, ← evGf]
    have : ∑ t, μ t * (1 + μ t) / (1 - μ t) ^ 2 = ∑ t, 2 * μ t / (1 - μ t) ^ 2 - ∑ t, μ t / (1 - μ t) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      have : 1 - μ t ≠ 0 := by have := a_lt (μ0 t) r0.le (μr t) q1 pr'; linarith
      field_simp; ring
    rw [this]; ring
  have e4 : ev F = Gf T 1 * (1 + Rf (Bf T)) := by
    rw [hF, ev_mul l1.le bG (Bd.one.add (by positivity) bR), ev_add l1.le Bd.one bR, ev_one, ev_R1 l1.le bB, evGf]
  have e5 : ev (D (D F)) - ev (D F) = deriv (deriv (Gf T)) 1 + (ev (D (D (G * R1 (blk T)))) - ev (D (G * R1 (blk T)))) := by
    have : F = G + G * R1 (blk T) := by rw [hF]; ring
    rw [← e3, this, D_add, D_add, ev_add q1.le (hd2 _ _ bG') (hd2 _ _ bGR'), ev_add p1.le bG' bGR']; ring
  have e6 : |ev (D (D (G * R1 (blk T)))) - ev (D (G * R1 (blk T)))| ≤
      (d2 * (d1 * (18 * C ^ 4 * grow C)) + d1 * (18 * C ^ 4 * grow C)) * m / n ^ 2 := by
    have y1 := ev_le q1.le (hd2 _ _ bGR')
    have y2 := ev_le p1.le bGR'
    have y3 : grow C * (9 * C ^ 4 * Z / n ^ 2) ≤ 18 * C ^ 4 * grow C * m / n ^ 2 := by
      calc _ ≤ grow C * (9 * C ^ 4 * (2 * m) / n ^ 2) := by gcongr
        _ = _ := by ring
    refine (abs_sub _ _).trans ((add_le_add y1 y2).trans ?_)
    calc _ ≤ d2 * (d1 * (18 * C ^ 4 * grow C * m / n ^ 2)) + d1 * (18 * C ^ 4 * grow C * m / n ^ 2) := by gcongr
      _ = _ := by ring
  rw [e1, e2, e4, e5] at main
  set E := ev (D (D (G * R1 (blk T)))) - ev (D (G * R1 (blk T))) with hE
  have e7 : |1 / (2 * n) * E| ≤ (d1 * d2 * (18 * C ^ 4 * grow C) + d1 * (18 * C ^ 4 * grow C)) * m / n ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 1 / (1 * n) * ((d2 * (d1 * (18 * C ^ 4 * grow C)) + d1 * (18 * C ^ 4 * grow C)) * m / n ^ 2) := by gcongr; norm_num
      _ = _ := by field_simp
  have e8 : c5 * (C * grow C * Z / n + grow C * (9 * C ^ 4 * Z / n ^ 2)) / n ^ 2 ≤ c5 * h' * m / n ^ 3 := by
    calc _ ≤ c5 * (h' * m / n) / n ^ 2 := by gcongr
      _ = _ := by field_simp
  have e9 : c5 / (n : ℝ) ^ 3 ≤ c5 * m / n ^ 3 := by gcongr; nlinarith
  have e10 : cc * m / n ^ 3 = 2 * grow C * c2 C * m / n ^ 3 + c5 * h' * m / n ^ 3 + c5 * m / n ^ 3 +
      (d1 * d2 * (18 * C ^ 4 * grow C) + d1 * (18 * C ^ 4 * grow C)) * m / n ^ 3 := by rw [hcc]; ring
  have e11 : pf T - Gf T 1 * (1 + Rf (Bf T)) - deriv (deriv (Gf T)) 1 / (2 * n) =
      (pf T - (Gf T 1 * (1 + Rf (Bf T)) + 1 / (2 * n) * (deriv (deriv (Gf T)) 1 + E))) + 1 / (2 * n) * E := by ring
  rw [e11, e10]
  refine (abs_add_le _ _).trans ?_
  linarith

end DiagonalExpansion
