module

public import Review.NearFair.General.UniformRates
public import Review.NearFair.General.RectangularProbability
public import Review.NearFair.PairlessRecurrence
public import Review.NearFair.BothCompressible

@[expose] public section

namespace NearFair.General
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

theorem strictRate_pairless_incompressible {k : ℕ} (hk : 2 ≤ k)
    {δ ν : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hD : StrictRate (fun n p => D p (k - 1) (n - 1) n) ((1 / 2 : ℝ) ^ (k - 1))) :
    StrictRate (fun n p => prob (bernMat p (Fin n) (Fin n))
      (fun W => PairlessRankDefect k W ∧ HasIncompressibleKernel δ ν W)) ((1 / 2 : ℝ) ^ k) := by
  obtain ⟨r, hr, hrs, wD, C, hwD, hwDc, hC, ND, hD⟩ := hD
  have hstep : (1 / 2 : ℝ) * (1 / 2) ^ (k - 1) = (1 / 2) ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hrhalf : (1 / 2 : ℝ) * r < (1 / 2) ^ k := by
    rw [← hstep]
    exact mul_lt_mul_of_pos_left hrs (by norm_num)
  obtain ⟨b, hrb, hbs⟩ := exists_between hrhalf
  have hb : 0 < b := (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hr).trans hrb
  let η := (b - (1 / 2) * r) / r
  have hη : 0 < η := div_pos (sub_pos.mpr hrb) hr
  have hprod : ((1 : ℝ) / 2 + η) * r = b := by
    dsimp [η]
    field_simp [ne_of_gt hr]
    ring
  obtain ⟨wB, L, hwB, _, hL, hrec⟩ := pairless_incomp_recurrence hδ hδ1 hν hν1 hη
  obtain ⟨NB, _, hrec⟩ := hrec 1 b hb
  obtain ⟨a, hba, has⟩ := exists_between hbs
  obtain ⟨NP, hpoly⟩ := exists_polynomial_geometric_bound
    (a := b) (b := a) (B := 1 + L * C) hb hba (by positivity) 1
  let w := min wD wB
  refine ⟨a, hb.trans hba, has, w, 1, lt_min hwD hwB,
    (min_le_left _ _).trans hwDc, by norm_num, ND + NB + NP + 1, ?_⟩
  intro n hn p hp
  have hpD : |p - 1 / 2| ≤ wD := hp.trans (min_le_left _ _)
  have hpB : |p - 1 / 2| ≤ wB := hp.trans (min_le_right _ _)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hD' := hD (m + 1) (by omega) p hpD
  have hdim : m + 1 - 1 = m := by omega
  simp only [hdim] at hD'
  change prob (bernMat p (Fin m) (Fin (m + 1))) (PairlessRankDefect (k - 1)) ≤
    C * r ^ (m + 1) at hD'
  have hrec' := hrec (m + 1) m (k - 1) (by omega) (by omega) (by omega) p hpB
  have hkdim : k - 1 + 1 = k := by omega
  rw [hkdim] at hrec'
  have hLR := mul_le_mul_of_nonneg_left hD'
    (show 0 ≤ L * ((1 : ℝ) / 2 + η) ^ (m + 1) by positivity)
  have h' := hrec'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hLR) (by positivity))
  have he : L * ((1 : ℝ) / 2 + η) ^ (m + 1) * (C * r ^ (m + 1)) =
      L * C * b ^ (m + 1) := by
    rw [← hprod, mul_pow]
    ring
  rw [he] at h'
  have hP := hpoly (m + 1) (by omega)
  simp only [pow_one, Nat.cast_add, Nat.cast_one] at hP
  simp only [one_mul]
  calc _ ≤ _ := h'
       _ = (1 + L * C) * ((m : ℝ) + 1) * b ^ (m + 1) := by ring
       _ ≤ _ := hP

theorem both_kernel_base_bound {k : ℕ} (hk : 2 ≤ k) :
    ((101 : ℝ) / 200) ^ (2 * k - 1) ≤ (3 / 5 : ℝ) * (1 / 2) ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have he : 2 * (2 + j) - 1 = 3 + 2 * j := by omega
  rw [he, pow_add, pow_mul]
  have hpow : (((101 : ℝ) / 200) ^ 2) ^ j ≤ ((1 : ℝ) / 2) ^ j :=
    pow_le_pow_left₀ (by positivity) (by norm_num) j
  calc _ ≤ ((101 : ℝ) / 200) ^ 3 * ((1 : ℝ) / 2) ^ j :=
         mul_le_mul_of_nonneg_left hpow (by positivity)
       _ ≤ ((3 : ℝ) / 20) * ((1 : ℝ) / 2) ^ j :=
         mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
       _ = _ := by rw [pow_add]; norm_num; ring

/-- The corank-raising square step. The input is the actual retained
rectangular probability; every analytic estimate and parameter choice in
the transfer is proved. Final induction endpoints discharge this input. -/
theorem strictRate_pairless_square {k : ℕ} (hk : 2 ≤ k)
    (hD : StrictRate (fun n p => D p (k - 1) (n - 1) n) ((1 / 2 : ℝ) ^ (k - 1))) :
    StrictRate (fun n p => U p k n) ((1 / 2 : ℝ) ^ k) := by
  obtain ⟨ν, hν, hν1, hboth⟩ := exists_both_compressible_bound k (by omega)
  obtain ⟨δ, hδ, hδhalf, hboth⟩ := hboth ν hν le_rfl
  obtain ⟨NB, _, hboth⟩ := hboth δ hδ le_rfl
  have hinc := strictRate_pairless_incompressible hk hδ hδhalf hν hν1 hD
  have hB : StrictRate (fun n p => prob (bernMat p (Fin n) (Fin n))
      (HasBothCompressibleFrames k δ ν)) ((1 / 2 : ℝ) ^ k) := by
    refine ⟨(3 / 5 : ℝ) * (1 / 2) ^ k, by positivity, ?_,
      1 / 200, 1, by norm_num, le_rfl, by norm_num, NB, ?_⟩
    · nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
    · intro n hn p hp
      have hpquarter : 1 / 4 ≤ p := by linarith [(abs_le.mp hp).1]
      have hpthree : p ≤ 3 / 4 := by linarith [(abs_le.mp hp).2]
      have hh0 : 0 ≤ max p (1 - p) := (show 0 ≤ p by linarith).trans (le_max_left _ _)
      have hhcap : max p (1 - p) ≤ (101 : ℝ) / 200 :=
        max_le (by linarith [(abs_le.mp hp).2]) (by linarith [(abs_le.mp hp).1])
      have hb := hboth n hn p hpquarter hpthree
      rw [pow_mul] at hb
      have hbase := (pow_le_pow_left₀ hh0 hhcap (2 * k - 1)).trans (both_kernel_base_bound hk)
      simpa only [one_mul] using hb.trans (pow_le_pow_left₀ (pow_nonneg hh0 _) hbase n)
  have hsum := strictRate_add (strictRate_poly (B := 2) (by norm_num) 0 hinc) hB
  obtain ⟨a, ha, has, hsum⟩ := hsum
  refine ⟨a, ha, has, ?_⟩
  apply uniformExp_of_le (w₀ := 1 / 200) (N₀ := 0) (by norm_num) _ hsum
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  simpa only [U, D, pow_zero, mul_one] using
    (prob_pairless_kernel_split (n := n) (d := k) (δ := δ) (ν := ν) hp0 hp1)

end
end NearFair.General
