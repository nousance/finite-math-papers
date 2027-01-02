module

public import Review.DiagonalSecondProof.Pair
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-! # Comparing F for two tables with the same margins -/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open Finsupp (single single_add)
open scoped Classical

variable {A : ℝ} {x : Ctx}

/-- F and 1/F are bounded for n ≥ N(A). -/
theorem Fb (A : ℝ) : ∃ c N1 : ℝ, 1 ≤ c ∧ ∀ x, Ok A x → N1 ≤ x.n → x.Y ≤ c ∧ ∃ J, x.F * J = 1 ∧ x.N J ≤ c := by
  set C := CC A with hC
  set a := grow C with ha
  set b := a * c2 C with hb
  refine ⟨|a| * 2 + |a| * 2 + 1, max (N1 C) (max 1 (4 * (18 * |C| ^ 4 + 2 * |b| * |a|))), by nlinarith [abs_nonneg a], fun x h hn => ?_⟩
  have h0 := h.n0
  have hC1 := h.C1
  have g0 : 0 < a := by have := grow_ge (c := C) (by linarith); linarith
  rw [abs_of_nonneg g0.le]
  have n1 : N1 C ≤ x.n := (le_max_left _ _).trans hn
  have n2 : (1 : ℝ) ≤ x.n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have n3 : 4 * (18 * |C| ^ 4 + 2 * |b| * a) ≤ x.n := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hn; rwa [abs_of_nonneg g0.le] at this
  have hmn : (x.m : ℝ) ≤ x.n := by exact_mod_cast h.good.mn
  have hκ : ∑ i, wt x.T x.m i ≤ 2 * x.n := (wt_sum h.good).trans (by linarith)
  have κ0 : 0 ≤ ∑ i, wt x.T x.m i := sum_nonneg fun i _ => h.sm.κ0 i
  obtain ⟨G, G0, hG⟩ := exists_solution (tg x.S) (by rw [tg, map_smul, map_sum, sum_eq_zero (fun i _ => coeff_zero_B h.sm.toPre i i), smul_zero])
  obtain ⟨⟨J, GJ, -, J0, nJ⟩, -⟩ := G_bounds h.sm.toPre hκ G0 hG
  obtain ⟨d1, d2, d3, -, -⟩ := divide h.sm hκ n1 G0 hG
  set r := DiagonalExpansion.M x.S 0 - G * (1 + R1 x.S) with hr
  have b0 : 0 ≤ b := by
    have : 0 ≤ c2 C := by rw [c2, c1]; have := grow_ge (c := C) (by linarith); positivity
    positivity
  rw [abs_of_nonneg b0, abs_of_nonneg (by linarith : 0 ≤ C)] at n3
  have hu : x.F * J = 1 + (R1 x.S + r * J) := by
    rw [hr]; linear_combination (1 + R1 x.S) * GJ
  set u := R1 x.S + r * J with hud
  have nu : x.N u ≤ 1 / 2 := by
    have t1 : x.N (R1 x.S) ≤ 18 * C ^ 4 / x.n := by
      refine d3.trans ?_
      rw [div_le_div_iff₀ (by positivity) h0]
      have : 9 * C ^ 4 * (∑ i, wt x.T x.m i) * x.n ≤ 9 * C ^ 4 * (2 * x.n) * x.n := by gcongr
      nlinarith
    have t2 : x.N r ≤ 2 * b / x.n := by
      refine d1.trans ?_
      rw [div_le_div_iff₀ (by positivity) h0]
      have e1 : b * (∑ i, wt x.T x.m i) * x.n ≤ b * (2 * x.n) * x.n := by gcongr
      have e2 : b * (2 * x.n) * x.n * 1 ≤ b * (2 * x.n) * x.n * x.n := mul_le_mul_of_nonneg_left n2 (by positivity)
      calc _ ≤ b * (2 * x.n) * x.n * x.n := by linarith
        _ = _ := by ring
    refine (N_add x _ _).trans ((add_le_add t1 (N_mul_le x t2 nJ)).trans ?_)
    rw [div_mul_eq_mul_div, ← add_div, div_le_iff₀ h0]; linarith
  have F0 : PowerSeries.coeff 0 x.F = 1 := coeff_zero_F x.S
  have k0 : PowerSeries.constantCoeff (x.F * J) ≠ 0 := by
    simp only [PowerSeries.coeff_zero_eq_constantCoeff] at F0 J0
    rw [map_mul, F0, J0]; norm_num
  have hV := PowerSeries.mul_inv_cancel (x.F * J) k0
  set V := (x.F * J)⁻¹ with hVd
  have nV : x.N V ≤ 2 := by
    have e : V = 1 - u * V := by rw [hu] at hV; linear_combination hV
    have h1 : x.N V ≤ 1 + 1 / 2 * x.N V := by
      conv_lhs => rw [e]
      exact (N_sub x _ _).trans (add_le_add (le_of_eq nrm_one) (N_mul_le x nu le_rfl))
    linarith
  refine ⟨?_, J * V, by rw [← mul_assoc]; exact hV, (N_mul_le x nJ nV).trans (by nlinarith)⟩
  have e : x.F = G * (1 + u) := by rw [← hu]; linear_combination (-x.F) * GJ
  rw [Ctx.Y, show x.M 0 = x.F from rfl, e]
  refine (N_mul_le x d2 ((N_add x _ _).trans (add_le_add (le_of_eq nrm_one) nu))).trans (by nlinarith)

/-- Tables with the same data. -/
def tab (x : Ctx) (T : Matrix (Fin x.n) (Fin x.n) ℝ) : Ctx := ⟨x.n, x.m, x.K, T, x.α⟩

theorem w4_eq (h : Ok A x) : w4 x = (ca x + cb x) / 2 * tS x 4 := by
  have h2 : x.S ^ 4 = Matrix.fromBlocks ((x.T * x.T.transpose) * (x.T * x.T.transpose)) 0 0 ((x.T.transpose * x.T) * (x.T.transpose * x.T)) := by
    have : x.S ^ 2 = Matrix.fromBlocks (x.T * x.T.transpose) 0 0 (x.T.transpose * x.T) := by
      rw [sq, Ctx.S, blk, Matrix.fromBlocks_multiply]; simp
    rw [show 4 = 2 + 2 from rfl, pow_add, this, Matrix.fromBlocks_multiply]; simp
  set P := (x.T * x.T.transpose) * (x.T * x.T.transpose) with hP
  set R := (x.T.transpose * x.T) * (x.T.transpose * x.T) with hR
  have tr : ∑ i, P i i = ∑ j, R j j := by
    have : P.trace = R.trace := by
      rw [hP, hR, Matrix.mul_assoc, Matrix.trace_mul_comm]
      congr 1; simp only [Matrix.mul_assoc]
    exact this
  have ac : ∀ i, act x.m i * P i i = P i i := fun i => by
    have : P = x.T * (x.T.transpose * (x.T * x.T.transpose)) := by rw [hP, Matrix.mul_assoc]
    rw [this, Matrix.mul_apply, mul_sum]
    exact sum_congr rfl fun k _ => by rw [← mul_assoc, h.bin.off]
  have e1 : tS x 4 = 2 * ∑ i, P i i := by
    rw [tS, h2, Fintype.sum_sum_type]; simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]; rw [← tr]; ring
  have e2 : w4 x = ca x * ∑ i, P i i + cb x * ∑ i, P i i := by
    rw [w4, h2, Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, ty, Sum.elim_inl, Sum.elim_inr]
    have a1 : ∑ i, ca x * act x.m i * P i i = ca x * ∑ i, P i i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_assoc, ac]
    have a2 : ∑ j, cb x * R j j = cb x * ∑ i, P i i := by rw [← mul_sum, tr]
    rw [a1, a2]
  rw [e1, e2]; ring

theorem tS_le (h : Ok A x) (k : ℕ) : |tS x (k + 1)| ≤ 2 * x.n * (A * x.s) ^ (k + 1) := by
  have hs := h.s0; have hA := h.A1
  rw [← card_V h, tS]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have h1 := (single_le_sum (f := fun i => (x.S ^ (k + 1)) j i ^ 2) (fun _ _ => by positivity) (mem_univ j)).trans (pow_row h k j)
  exact abs_le_of_sq_le_sq (h1.trans (le_of_eq (by ring))) (by positivity)

theorem K3_le (h : Ok A x) : |K3 x| ≤ 2 * x.n * ((A * x.s) ^ 2 * (A ^ 4 * x.s ^ 4)) := by
  have hs := h.s0; have hA := h.A1
  rw [← card_V h, K3]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_)
  have e : ∀ j, |(x.S ^ 2) i j| ≤ (A * x.s) ^ 2 := fun j => by
    have h1 := (single_le_sum (f := fun j => (x.S ^ 2) i j ^ 2) (fun _ _ => by positivity) (mem_univ j)).trans (pow_row h 1 i)
    exact abs_le_of_sq_le_sq (h1.trans (le_of_eq (by ring))) (by positivity)
  calc _ ≤ ∑ j, (A * x.s) ^ 2 * (x.S ^ 2) i j ^ 2 := sum_le_sum fun j _ => by
        rw [abs_pow, pow_succ, mul_comm, sq_abs]; exact mul_le_mul_of_nonneg_right (e j) (sq_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left ((S2_row h i).trans (le_of_eq (by ring))) (by positivity)

theorem D_mo (a : ℝ) (k : ℕ) : D (mo a k) = mo (k * a) k := by
  ext l; rw [coeff_D, coeff_mo, coeff_mo]; split_ifs with h
  · rw [h]
  · simp

/-- The leading part of log F - log F'. -/
def E1 (x y : Ctx) : PowerSeries ℝ := mo ((tS x 4 - tS y 4) / 8) 4 + mo ((tS x 6 - tS y 6) / 12 - (K3 x - K3 y) / 3) 6

theorem compare (A : ℝ) : ∃ c N1 : ℝ, 0 ≤ c ∧ ∀ (x : Ctx) (T' : Matrix (Fin x.n) (Fin x.n) ℝ), Ok A x → Ok A (tab x T') → N1 ≤ x.n →
    x.N (x.F - (tab x T').F * (1 + E1 x (tab x T'))) ≤ c * (x.s ^ 5 + x.s ^ 2 * |tS x 4 - tS (tab x T') 4|) := by
  obtain ⟨b, N1, b1, hb⟩ := Fb A
  obtain ⟨d, d0, hd⟩ := logder_pol A
  set a := 200000 * |A| ^ 6 with ha
  have a0 : 0 ≤ a := by positivity
  set g := 1 + a * (4 * |A| ^ 4 + 1) with hg
  have g0 : 0 ≤ g := by positivity
  have b0 : 0 ≤ b := by linarith
  set ρ0 := a ^ 2 * (4 * |A| ^ 4 + 2) * b + d * b + d * b * g with hρ0
  have ρ00 : 0 ≤ ρ0 := by positivity
  refine ⟨(b * ρ0 + (b + b * g) * (b * b) * (d * b)) * b + b * a, N1, by positivity, fun x T' hx hy hn => ?_⟩
  obtain ⟨Yx, J, FJ, nJ⟩ := hb x hx hn
  obtain ⟨Yy, -⟩ := hb (tab x T') hy hn
  have hs := hx.s0; have hs1 := hx.s1; have hA := hx.A1; have hnn := hx.ns
  have dx := hd x hx
  have dy := hd (tab x T') hy
  have pe := Pol_eq hx
  have pe' := Pol_eq hy
  have wx := w4_eq hx
  have wy := w4_eq hy
  have cx := cab_le hx
  have px := p_le hx
  have tx4 := tS_le hx 3; have ty4 := tS_le hy 3
  have tx6 := tS_le hx 5; have ty6 := tS_le hy 5
  have kx := K3_le hx; have ky := K3_le hy
  rw [show Cst (tab x T') = Cst x from rfl, show (tab x T').p = x.p from rfl] at pe'
  rw [show ca (tab x T') = ca x from rfl, show cb (tab x T') = cb x from rfl] at wy
  change |tS (tab x T') (3 + 1)| ≤ 2 * x.n * (A * x.s) ^ (3 + 1) at ty4
  change |tS (tab x T') (5 + 1)| ≤ 2 * x.n * (A * x.s) ^ (5 + 1) at ty6
  change |K3 (tab x T')| ≤ 2 * x.n * ((A * x.s) ^ 2 * (A ^ 4 * x.s ^ 4)) at ky
  change x.N _ ≤ d * x.s ^ 5 * (tab x T').Y at dy
  change (tab x T').Y ≤ b at Yy
  set F' : PowerSeries ℝ := (tab x T').F with hF'
  have nF' : x.N F' ≤ b := Yy
  have nF : x.N x.F ≤ b := Yx
  rw [abs_of_nonneg (by linarith : 0 ≤ A)] at ha hg hρ0
  have q4 : 2 * x.n * (A * x.s) ^ (3 + 1) = 2 * A ^ 4 * x.s ^ 2 := by linear_combination 2 * A ^ 4 * x.s ^ 2 * hnn
  have q6 : 2 * x.n * (A * x.s) ^ (5 + 1) = 2 * A ^ 6 * x.s ^ 4 := by linear_combination 2 * A ^ 6 * x.s ^ 4 * hnn
  have q3 : 2 * x.n * ((A * x.s) ^ 2 * (A ^ 4 * x.s ^ 4)) = 2 * A ^ 6 * x.s ^ 4 := by linear_combination 2 * A ^ 6 * x.s ^ 4 * hnn
  rw [q4] at tx4 ty4; rw [q6] at tx6 ty6; rw [q3] at kx ky
  norm_num only at tx4 ty4 tx6 ty6
  set u := tS x 4 - tS (tab x T') 4 with hu
  set v6 := tS x 6 - tS (tab x T') 6 with hv6
  set k3 := K3 x - K3 (tab x T') with hk3
  set w := w4 x - w4 (tab x T') with hw
  have e4 : |u| ≤ 4 * A ^ 4 * x.s ^ 2 := (abs_sub _ _).trans (by linarith)
  have e6 : |v6| ≤ 4 * A ^ 6 * x.s ^ 4 := (abs_sub _ _).trans (by linarith)
  have e3 : |k3| ≤ 4 * A ^ 6 * x.s ^ 4 := (abs_sub _ _).trans (by linarith)
  have ew : |w| ≤ A * x.s ^ 2 * |u| := by
    have : w = (ca x + cb x) / 2 * u := by rw [hw, wx, wy, hu]; ring
    rw [this, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := abs_add_le (ca x) (cb x); linarith
  have eu0 := abs_nonneg u
  have A6 : A ≤ A ^ 6 := le_self_pow₀ hA (by norm_num)
  have A61 : 1 ≤ A ^ 6 := one_le_pow₀ hA
  have s21 : x.s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
  have s41 : x.s ^ 4 ≤ 1 := pow_le_one₀ hs.le hs1
  have epu : |x.p * u| ≤ A * x.s ^ 2 * |u| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right px eu0
  set m := x.s ^ 5 + x.s ^ 2 * |u| with hm
  have m0 : 0 ≤ m := by positivity
  set E2 := mo (x.p * u) 5 + mo (3 / 2 * w) 6 with hE2
  set EE := E1 x (tab x T') + E2 with hEE
  have p0 : 0 ≤ A ^ 6 * (x.s ^ 2 * |u|) := by positivity
  have p1 : A * x.s ^ 2 * |u| ≤ A ^ 6 * (x.s ^ 2 * |u|) := by rw [mul_assoc]; gcongr
  have p2 : A ^ 6 * (x.s ^ 2 * |u|) ≤ A ^ 6 * |u| := by gcongr; nlinarith
  have p3 : 0 ≤ A ^ 6 * x.s ^ 4 := by positivity
  have p4 : |u| ≤ A ^ 6 * |u| := le_mul_of_one_le_left eu0 A61
  have nE2 : x.N E2 ≤ 8000 * (A ^ 6 * (x.s ^ 2 * |u|)) := by
    refine (N_add x _ _).trans ((add_le_add (N_mo x _ _) (N_mo x _ _)).trans ?_)
    rw [abs_mul (3 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith
  have nE1 : x.N (E1 x (tab x T')) ≤ 32 * |u| + 10000 * A ^ 6 * x.s ^ 4 := by
    refine (N_add x _ _).trans ((add_le_add (N_mo x _ _) (N_mo x _ _)).trans ?_)
    have t := abs_sub (v6 / 12) (k3 / 3)
    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_pos (by norm_num : (0 : ℝ) < 3)] at t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have : 0 ≤ A ^ 6 * x.s ^ 4 := by positivity
    linarith
  have x2u : x.s ^ 2 * |u| ≤ |u| := by nlinarith
  have nEE : x.N EE ≤ a * (|u| + x.s ^ 4) := by
    refine (N_add x _ _).trans ((add_le_add nE1 nE2).trans ?_)
    rw [ha]; linarith
  have nD : ∀ (a : ℝ) (k : ℕ), x.N (D (mo a k)) ≤ k * (|a| * 4 ^ k) := fun a k => by
    rw [D_mo]; refine (N_mo x _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k)]; ring
  have nDE : x.N (D EE) ≤ a * (|u| + x.s ^ 4) := by
    rw [hEE, hE2, E1, D_add, D_add, D_add]
    refine (N_add x _ _).trans ((add_le_add ((N_add x _ _).trans (add_le_add (nD _ _) (nD _ _))) ((N_add x _ _).trans (add_le_add (nD _ _) (nD _ _)))).trans ?_)
    have t := abs_sub (v6 / 12) (k3 / 3)
    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_pos (by norm_num : (0 : ℝ) < 3)] at t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_mul (3 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    rw [ha]; push_cast; linarith
  have DEE : D EE = (1 / 2 : ℝ) • Pol x - (1 / 2 : ℝ) • Pol (tab x T') := by
    rw [pe, pe', hEE, hE2, E1]
    simp only [D_add, D_mo, mo_nat]
    ext l
    simp only [map_add, map_sub, map_smul, coeff_mo, smul_eq_mul, hu, hv6, hk3, hw]
    split_ifs <;> first | omega | (push_cast; ring)
  -- the equation for the difference
  set Z := x.F - F' * (1 + EE) with hZ
  set r1 := D x.F - ((1 / 2 : ℝ) • Pol x) * x.F with hr1
  set r2 := D F' - ((1 / 2 : ℝ) • Pol (tab x T')) * F' with hr2
  set ρ := (D EE * EE) * F' + r1 - r2 * (1 + EE) with hρ
  have s5m : x.s ^ 5 ≤ m := by rw [hm]; have : 0 ≤ x.s ^ 2 * |u| := by positivity
                               linarith
  have Yx0 := Y0 x
  have Yy0 := Y0 (tab x T')
  have nr1 : x.N r1 ≤ d * b * m := dx.trans (by
    calc _ ≤ d * m * b := by gcongr
      _ = _ := by ring)
  have nr2 : x.N r2 ≤ d * b * m := dy.trans (by
    calc _ ≤ d * m * b := by gcongr
      _ = _ := by ring)
  have ng : x.N (1 + EE) ≤ g := by
    refine (N_add x _ _).trans (add_le_add (le_of_eq nrm_one) (nEE.trans ?_))
    refine mul_le_mul_of_nonneg_left ?_ a0
    rw [abs_of_nonneg (by linarith : 0 ≤ A)]
    have : A ^ 4 * x.s ^ 2 ≤ A ^ 4 := mul_le_of_le_one_right (by positivity) s21
    linarith
  have sq1 : (|u| + x.s ^ 4) * (|u| + x.s ^ 4) ≤ (4 * A ^ 4 + 2) * m := by
    have t1 : |u| * |u| ≤ 4 * A ^ 4 * x.s ^ 2 * |u| := mul_le_mul_of_nonneg_right e4 eu0
    have t2 : x.s ^ 4 * |u| ≤ x.s ^ 2 * |u| := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs.le hs1 (by norm_num)) eu0
    have t3 : x.s ^ 4 * x.s ^ 4 ≤ x.s ^ 5 := by rw [← pow_add]; exact pow_le_pow_of_le_one hs.le hs1 (by norm_num)
    have t4 : 0 ≤ (4 * A ^ 4 + 1) * x.s ^ 5 := by positivity
    rw [hm]; nlinarith
  have nρ : x.N ρ ≤ ρ0 * m := by
    have t1 : x.N (D EE * EE) ≤ a ^ 2 * ((4 * A ^ 4 + 2) * m) := by
      refine (N_mul_le x nDE nEE).trans ?_
      calc _ = a ^ 2 * ((|u| + x.s ^ 4) * (|u| + x.s ^ 4)) := by ring
        _ ≤ _ := by gcongr
    refine (N_sub x _ _).trans ((add_le_add ((N_add x _ _).trans (add_le_add (N_mul_le x t1 nF') nr1)) (N_mul_le x nr2 ng)).trans (le_of_eq ?_))
    rw [hρ0]; ring
  have DZ : D Z = ((1 / 2 : ℝ) • Pol x) * Z + ρ := by
    have e1 : D x.F = ((1 / 2 : ℝ) • Pol x) * x.F + r1 := by rw [hr1]; ring
    have e2 : D F' = ((1 / 2 : ℝ) • Pol (tab x T')) * F' + r2 := by rw [hr2]; ring
    have e3 : (1 / 2 : ℝ) • Pol (tab x T') = (1 / 2 : ℝ) • Pol x - D EE := by rw [DEE]; ring
    rw [hZ, D_sub, D_mul, D_add, D_one, e1, e2, e3, hρ]; ring
  have DJ : D J = -(J * J) * D x.F := by
    have h1 : D x.F * J + x.F * D J = 0 := by rw [← D_mul, FJ, D_one]
    linear_combination J * h1 - D J * FJ
  have DZJ : D (Z * J) = J * ρ - Z * (J * J) * r1 := by
    have e1 : D x.F = ((1 / 2 : ℝ) • Pol x) * x.F + r1 := by rw [hr1]; ring
    rw [D_mul, DJ, DZ, e1]; linear_combination (-(((1 / 2 : ℝ) • Pol x) * Z * J)) * FJ
  have F0 : PowerSeries.coeff 0 x.F = 1 := coeff_zero_F x.S
  have F0' : PowerSeries.coeff 0 F' = 1 := coeff_zero_F (tab x T').S
  have E0' : PowerSeries.coeff 0 EE = 0 := by
    rw [hEE, hE2, E1, map_add, map_add, map_add, coeff_mo, coeff_mo, coeff_mo, coeff_mo]; norm_num
  have Z0 : PowerSeries.coeff 0 (Z * J) = 0 := by
    simp only [PowerSeries.coeff_zero_eq_constantCoeff] at F0 F0' E0' ⊢
    rw [map_mul, hZ, map_sub, map_mul, map_add, F0, F0', E0']; simp
  have nZ0 : x.N Z ≤ b + b * g := (N_sub x _ _).trans (add_le_add nF (N_mul_le x nF' ng))
  have nZJ : x.N (Z * J) ≤ (b * ρ0 + (b + b * g) * (b * b) * (d * b)) * m := by
    refine (nrm_D_ge (by norm_num) _ Z0).trans ?_
    rw [DZJ]
    refine (N_sub x _ _).trans ((add_le_add (N_mul_le x nJ nρ) (N_mul_le x (N_mul_le x nZ0 (N_mul_le x nJ nJ)) nr1)).trans (le_of_eq (by ring)))
  have eZ : x.F - F' * (1 + E1 x (tab x T')) = Z * J * x.F + F' * E2 := by
    rw [mul_assoc, mul_comm J, FJ, mul_one, hZ, hEE]; ring
  rw [eZ]
  have nE2' : x.N E2 ≤ a * m := nE2.trans (by
    have : 0 ≤ A ^ 6 * x.s ^ 5 := by positivity
    rw [ha, hm]; linarith)
  refine (N_add x _ _).trans ((add_le_add (N_mul_le x nZJ nF) (N_mul_le x nF' nE2')).trans (le_of_eq ?_))
  rw [hρ0, hg]; ring

end DiagonalSecond
