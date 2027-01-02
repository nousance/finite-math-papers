module

public import Review.DiagonalExpansionProof.First
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Division by G

G solves z G' = -½ tr(B) G with G(0) = 1. Then F = G (1 + R_1) up to a relative error of order Σ κ_i / N^3. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The logarithmic derivative of G. -/
def tg (Q : Matrix V V ℝ) : PowerSeries ℝ := (-(1 / 2) : ℝ) • ∑ i, B Q i i

theorem nrm_one {K : ℕ} {l : ℝ} : nrm K l 1 = 1 := by
  rw [nrm, sum_range_succ', sum_eq_zero (fun k _ => by simp [PowerSeries.coeff_one])]; simp

theorem eq_one_of_D {f : PowerSeries ℝ} (h0 : PowerSeries.coeff 0 f = 1) (h : D f = 0) : f = 1 := by
  ext k
  cases k with
  | zero => rw [h0]; simp
  | succ k =>
    have := congrArg (PowerSeries.coeff (k + 1)) h
    rw [coeff_D] at this
    have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [PowerSeries.coeff_one, if_neg (by omega)]
    simp only [map_zero, mul_eq_zero] at this
    exact this.resolve_left h1

/-- The constants of `divide`. -/
def c1 (C : ℝ) : ℝ := grow C * (34 * (10000 * C ^ 4) ^ 5 + 9 * C ^ 4)

def N1 (C : ℝ) : ℝ := 4 * grow C * c1 C + 1

def c2 (C : ℝ) : ℝ := 34 * (10000 * C ^ 4) ^ 5 * grow C ^ 2 + 9 * C ^ 4 * (2 * grow C * c1 C) * 2

theorem grow_ge {c : ℝ} (hc : 0 ≤ c) : 1 ≤ grow c := by
  have : 1 ≤ (1 + c) ^ (Nat.ceil (2 * c) + 1) := one_le_pow₀ (by linarith)
  rw [grow]; linarith

theorem G_bounds {Q : Matrix V V ℝ} {K : ℕ} {l C N : ℝ} {κ : V → ℝ} (H : Pre Q K l C N κ) (hκ : ∑ i, κ i ≤ 2 * N)
    {G : PowerSeries ℝ} (G0 : PowerSeries.coeff 0 G = 1) (hG : D G = tg Q * G) :
    (∃ J, G * J = 1 ∧ D J = -tg Q * J ∧ PowerSeries.coeff 0 J = 1 ∧ nrm K l J ≤ grow C) ∧ nrm K l G ≤ grow C ∧
      nrm K l (R1 Q) ≤ 9 * C ^ 4 * (∑ i, κ i) / N ^ 2 ∧ nrm K l (G - 1) ≤ C * grow C * (∑ i, κ i) / N ∧
      nrm K l (D G) ≤ C * grow C * (∑ i, κ i) / N := by
  have hN := H.N0; have hC := H.C0; have hC1 := H.C1; have h0 := H.l0
  set Z := ∑ i, κ i with hZ
  have Z0 : 0 ≤ Z := sum_nonneg fun i _ => H.κ0 i
  have c0 := grow_ge hC.le
  have cg : 0 < grow C := by linarith
  -- the logarithmic derivative
  have g0 : PowerSeries.coeff 0 (tg Q) = 0 := by
    rw [tg, map_smul, map_sum, sum_eq_zero (fun i _ => coeff_zero_B H i i), smul_zero]
  have gn' : nrm K l (tg Q) ≤ C * Z / N := by
    rw [tg, nrm_smul]
    have : nrm K l (∑ i, B Q i i) ≤ ∑ i, C * κ i / N := (nrm_sum h0 _ _).trans (sum_le_sum fun i _ => H.dia i)
    have e : ∑ i, C * κ i / N = C * Z / N := by rw [hZ, mul_sum, Finset.sum_div]
    rw [e] at this
    have h1 := nrm_nonneg (K := K) h0 (∑ i, B Q i i)
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have gn : nrm K l (tg Q) ≤ C := by
    rw [tg, nrm_smul]
    have : nrm K l (∑ i, B Q i i) ≤ ∑ i, C * κ i / N := (nrm_sum h0 _ _).trans (sum_le_sum fun i _ => H.dia i)
    have e : ∑ i, C * κ i / N = C * Z / N := by rw [hZ, mul_sum, Finset.sum_div]
    rw [e] at this
    have h2 : C * Z / N ≤ 2 * C := by rw [div_le_iff₀ hN]; nlinarith
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  -- the inverse of G
  obtain ⟨J, J0, hJ⟩ := exists_solution (-tg Q) (by rw [map_neg, g0, neg_zero])
  have GJ : G * J = 1 := by
    refine eq_one_of_D ?_ (by rw [D_mul, hG, hJ]; ring)
    simp only [PowerSeries.coeff_zero_eq_constantCoeff] at G0 J0 ⊢
    rw [map_mul, G0, J0, one_mul]
  have nG : nrm K l G ≤ grow C := gron h0 hC.le G0 g0 hG gn
  have nJ : nrm K l J ≤ grow C := gron h0 hC.le J0 (by rw [map_neg, g0, neg_zero]) hJ (by rw [nrm_neg]; exact gn)
  have nDG : nrm K l (D G) ≤ C * grow C * Z / N := by
    rw [hG]
    refine (nrm_mul h0 _ _).trans ((mul_le_mul gn' nG (nrm_nonneg h0 _) (by positivity)).trans (le_of_eq (by ring)))
  have nG1 : nrm K l (G - 1) ≤ C * grow C * Z / N := by
    refine (nrm_D_ge h0 _ (by rw [map_sub, G0]; simp)).trans ?_
    rw [D_sub, D_one, sub_zero]; exact nDG
  have nDR := DR1_le H
  have nR : nrm K l (R1 Q) ≤ 9 * C ^ 4 * Z / N ^ 2 := (nrm_D_ge h0 _ (coeff_zero_R1 H)).trans nDR
  exact ⟨⟨J, GJ, hJ, J0, nJ⟩, nG, nR, nG1, nDG⟩

theorem divide {Q : Matrix V V ℝ} {K : ℕ} {l C N : ℝ} {κ : V → ℝ} (H : Small Q K l C N κ) (hκ : ∑ i, κ i ≤ 2 * N)
    (hN1 : N1 C ≤ N) {G : PowerSeries ℝ} (G0 : PowerSeries.coeff 0 G = 1) (hG : D G = tg Q * G) :
    nrm K l (M Q 0 - G * (1 + R1 Q)) ≤ grow C * c2 C * (∑ i, κ i) / N ^ 3 ∧ nrm K l G ≤ grow C ∧
      nrm K l (R1 Q) ≤ 9 * C ^ 4 * (∑ i, κ i) / N ^ 2 ∧ nrm K l (G - 1) ≤ C * grow C * (∑ i, κ i) / N ∧
      nrm K l (D G) ≤ C * grow C * (∑ i, κ i) / N := by
  have hN := H.N0; have hC := H.C0; have hC1 := H.C1; have h0 := H.l0
  set Z := ∑ i, κ i with hZ
  have Z0 : 0 ≤ Z := sum_nonneg fun i _ => H.κ0 i
  have c0 := grow_ge hC.le
  have cg : 0 < grow C := by linarith
  have nDR := DR1_le H.toPre
  obtain ⟨⟨J, GJ, hJ, J0, nJ⟩, nG, nR, nG1, nDG⟩ := G_bounds H.toPre hκ G0 hG
  refine ⟨?_, nG, nR, nG1, nDG⟩
  -- the equation for F
  set F := M Q 0 with hF
  set Y := nrm K l F with hY
  have Y0 : 0 ≤ Y := nrm_nonneg h0 _
  set E := D F - (tg Q + D (R1 Q)) * F with hE
  have nE : nrm K l E ≤ 17 * (10000 * C ^ 4) ^ 5 * Z / N ^ 3 * Y := by
    have := DF H rfl
    rw [lead_sum H.sym] at this; exact this
  have hN1' : 1 ≤ N := by
    refine le_trans ?_ hN1
    have : 0 ≤ 4 * grow C * c1 C := by rw [c1]; positivity
    rw [N1]; linarith
  have DFJ : D (F * J) = (E + D (R1 Q) * F) * J := by rw [D_mul, hJ, hE]; ring
  have FJ0 : PowerSeries.coeff 0 (F * J - 1) = 0 := by
    have := coeff_zero_F Q
    rw [map_sub]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff] at this J0 ⊢
    rw [map_mul, this, J0]; simp
  have n1 : nrm K l (F * J - 1) ≤ c1 C * Z / N ^ 2 * Y := by
    refine (nrm_D_ge h0 _ FJ0).trans ?_
    rw [D_sub, D_one, sub_zero, DFJ]
    have h1 : nrm K l (E + D (R1 Q) * F) ≤ 17 * (10000 * C ^ 4) ^ 5 * Z / N ^ 3 * Y + 9 * C ^ 4 * Z / N ^ 2 * Y :=
      add2 H nE ((nrm_mul h0 _ _).trans (mul_le_mul_of_nonneg_right nDR Y0))
    refine (nrm_mul h0 _ _).trans ((mul_le_mul h1 nJ (nrm_nonneg h0 _) (by positivity)).trans ?_)
    have h2 : 17 * (10000 * C ^ 4) ^ 5 * Z / N ^ 3 * Y ≤ 34 * (10000 * C ^ 4) ^ 5 * Z / N ^ 2 * Y := by
      gcongr <;> norm_num
    calc _ ≤ (34 * (10000 * C ^ 4) ^ 5 * Z / N ^ 2 * Y + 9 * C ^ 4 * Z / N ^ 2 * Y) * grow C := by gcongr
      _ = _ := by rw [c1]; ring
  have c10 : 0 ≤ c1 C := by rw [c1]; positivity
  have FG : F = G * (F * J) := by rw [show G * (F * J) = F * (G * J) by ring, GJ, mul_one]
  have Yb : Y ≤ 2 * grow C := by
    have h1 : Y ≤ grow C * (1 + c1 C * Z / N ^ 2 * Y) := by
      rw [hY]; nth_rw 1 [FG]
      refine (nrm_mul h0 _ _).trans (mul_le_mul nG ?_ (nrm_nonneg h0 _) cg.le)
      rw [show F * J = 1 + (F * J - 1) by ring]
      exact (nrm_add h0 _ _).trans (add_le_add (le_of_eq nrm_one) n1)
    have h2 : grow C * (c1 C * Z / N ^ 2) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have h3 : grow C * (c1 C * Z) ≤ grow C * (c1 C * (2 * N)) := by gcongr
      have h4 : (4 * grow C * c1 C) * N ≤ N * N := mul_le_mul_of_nonneg_right (by rw [N1] at hN1; linarith) hN.le
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 Y0]
  have n2 : nrm K l (F * J - 1) ≤ 2 * grow C * c1 C * Z / N ^ 2 := by
    refine n1.trans ?_
    calc _ ≤ c1 C * Z / N ^ 2 * (2 * grow C) := by gcongr
      _ = _ := by ring
  have DP : D (F * J - 1 - R1 Q) = E * J + D (R1 Q) * (F * J - 1) := by
    rw [D_sub, D_sub, D_one, DFJ]; ring
  have n3 : nrm K l (F * J - 1 - R1 Q) ≤ c2 C * Z / N ^ 3 := by
    refine (nrm_D_ge h0 _ (by rw [map_sub, FJ0, coeff_zero_R1 H.toPre, sub_zero])).trans ?_
    rw [DP]
    have h1 : nrm K l (E * J) ≤ 17 * (10000 * C ^ 4) ^ 5 * Z / N ^ 3 * (2 * grow C) * grow C :=
      (nrm_mul h0 _ _).trans (mul_le_mul (nE.trans (by gcongr)) nJ (nrm_nonneg h0 _) (by positivity))
    have h2 : nrm K l (D (R1 Q) * (F * J - 1)) ≤ 9 * C ^ 4 * Z / N ^ 2 * (2 * grow C * c1 C * Z / N ^ 2) :=
      (nrm_mul h0 _ _).trans (mul_le_mul nDR n2 (nrm_nonneg h0 _) (by positivity))
    refine (add2 H h1 h2).trans ?_
    have h3 : 9 * C ^ 4 * Z / N ^ 2 * (2 * grow C * c1 C * Z / N ^ 2) ≤ 9 * C ^ 4 * (2 * grow C * c1 C) * 2 * Z / N ^ 3 := by
      calc _ = 9 * C ^ 4 * (2 * grow C * c1 C) * Z * Z / N ^ 4 := by field_simp
        _ ≤ 9 * C ^ 4 * (2 * grow C * c1 C) * Z * (2 * N) / N ^ 4 := by gcongr
        _ = _ := by field_simp
    calc _ ≤ 17 * (10000 * C ^ 4) ^ 5 * Z / N ^ 3 * (2 * grow C) * grow C + 9 * C ^ 4 * (2 * grow C * c1 C) * 2 * Z / N ^ 3 :=
          add_le_add le_rfl h3
      _ = _ := by rw [c2]; ring
  have e : F - G * (1 + R1 Q) = G * (F * J - 1 - R1 Q) := by
    nth_rw 1 [FG]; ring
  rw [e]
  refine (nrm_mul h0 _ _).trans ((mul_le_mul nG n3 (nrm_nonneg h0 _) cg.le).trans (le_of_eq (by ring)))

end DiagonalExpansion
