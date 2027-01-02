module

public import Review.DiagonalSecondProof.Scalars

@[expose] public section

/-! # B^2 as a series, and Σ (B^2)_jk (B_jk)^2 -/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open Finsupp (single single_add)
open scoped Classical

variable {A : ℝ} {x : Ctx}

/-- The terms of degree > p of B^2 = Σ (l - 1) (-S)^l z^l. -/
def Rp (x : Ctx) (p : ℕ) (i j : x.V) : PowerSeries ℝ := PowerSeries.mk fun l => if l ≤ p then 0 else ((l : ℝ) - 1) * ((-x.S) ^ l) i j

theorem Rp_succ (p : ℕ) (i j : x.V) : Rp x p i j = mo ((-1) ^ (p + 1) * p * (x.S ^ (p + 1)) i j) (p + 1) + Rp x (p + 1) i j := by
  ext l
  rw [map_add, coeff_mo, Rp, Rp, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases h1 : l = p + 1
  · subst h1; simp only [if_true, le_refl, if_neg (show ¬(p + 1 ≤ p) by omega), npow]; push_cast; ring
  · rw [if_neg h1]
    by_cases h2 : l ≤ p
    · rw [if_pos h2, if_pos (by omega)]; simp
    · rw [if_neg h2, if_neg (by omega)]; simp

theorem Rp_same {i j : x.V} (h : same i j) (t : ℕ) : Rp x (2 * t) i j = Rp x (2 * t + 1) i j := by
  rw [Rp_succ, par_same t h, mul_zero, mo_zero, zero_add]

theorem Rp_cross {i j : x.V} (h : ¬ same i j) (t : ℕ) : Rp x (2 * t + 1) i j = Rp x (2 * t + 2) i j := by
  rw [Rp_succ, show 2 * t + 1 + 1 = 2 * (t + 1) by ring, par_cross (t + 1) h, mul_zero, mo_zero, zero_add]

theorem PP_Rp (h : Ok A x) (j k : x.V) : PP x 1 1 j k = Rp x 1 j k := by
  have e : PP x 1 1 j k = x.B j k - D (x.B j k) := by
    rw [show D (x.B j k) = _ from D_B x.S j k, sub_sub_cancel, PP]
    exact sum_congr rfl fun i _ => by rw [ty11' h, B_sym h i j]
  rw [e]
  ext l
  rw [map_sub, coeff_D, Ctx.B, DiagonalExpansion.B, Rp, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases l with _ | _ | l
  · simp
  · simp
  · rw [if_neg (by omega), if_neg (by omega)]; ring

theorem Rp_row (A : ℝ) (p : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ i : x.V, ∑ j, x.N (Rp x p i j) ^ 2 ≤ c * x.s ^ (2 * (p + 1)) := by
  refine ⟨4 * (256 * A ^ 2) ^ (p + 1), by positivity, fun x h i => ?_⟩
  have hs := h.s0; have hA := h.A1
  set y := 256 * (A * x.s) ^ 2 with hy
  have y0 : 0 ≤ y := by positivity
  have y1 : y ≤ 1 / 4 := by
    have : 0 ≤ A * x.s := by positivity
    have := h.small; rw [hy]; nlinarith
  have h1 : ∀ j, x.N (Rp x p i j) ^ 2 ≤ 2 * ∑ t ∈ Ico (p + 1) (max (p + 1) (x.K + 1)), 256 ^ t * (x.S ^ t) i j ^ 2 := by
    intro j
    have e : x.N (Rp x p i j) ≤ ∑ t ∈ Ico (p + 1) (max (p + 1) (x.K + 1)), (1 / 2 : ℝ) ^ t * (16 ^ t * |(x.S ^ t) i j|) := by
      rw [Ctx.N, nrm, range_eq_Ico]
      have h0 : ∀ t : ℕ, ¬ p + 1 ≤ t → |PowerSeries.coeff t (Rp x p i j)| * (4 : ℝ) ^ t = 0 := by
        intro t ht; rw [Rp, PowerSeries.coeff_mk, if_pos (by omega)]; simp
      rw [← sum_filter_add_sum_filter_not (Ico 0 (x.K + 1)) (fun t => p + 1 ≤ t),
        sum_eq_zero (s := (Ico 0 (x.K + 1)).filter fun t => ¬ p + 1 ≤ t) (fun t ht => h0 t (mem_filter.1 ht).2), add_zero]
      refine le_trans (le_of_eq (sum_congr (s₂ := Ico (p + 1) (max (p + 1) (x.K + 1))) ?_ fun _ _ => rfl)) (sum_le_sum fun t ht => ?_)
      · ext t; simp only [mem_filter, mem_Ico]; omega
      · have t1 := (mem_Ico.1 ht).1
        rw [Rp, PowerSeries.coeff_mk, if_neg (by omega), npow, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have t2 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
        have t3 : |(t : ℝ) - 1| ≤ 2 ^ t := by
          rw [abs_of_nonneg (by linarith)]
          have : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast Nat.lt_two_pow_self.le
          linarith
        calc _ ≤ 2 ^ t * |(x.S ^ t) i j| * 4 ^ t := by gcongr
          _ = _ := by rw [← mul_assoc, ← mul_pow, show (1 / 2 * 16 : ℝ) = 2 * 4 by norm_num, mul_pow]; ring
    refine (pow_le_pow_left₀ (N0 x _) e 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    have h2 : ∑ t ∈ Ico (p + 1) (max (p + 1) (x.K + 1)), ((1 / 2 : ℝ) ^ t) ^ 2 ≤ 2 := by
      have g1 : ∀ N : ℕ, ∑ t ∈ range N, (1 / 2 : ℝ) ^ t ≤ 2 := fun N => by
        have := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) N
        rw [this]
        have : 0 < (1 / 2 : ℝ) ^ N := by positivity
        rw [div_le_iff_of_neg (by norm_num)]; linarith
      refine le_trans (le_trans (sum_le_sum fun t _ => ?_) (sum_le_sum_of_subset_of_nonneg (t := range (max (p + 1) (x.K + 1)))
        (fun t ht => by rw [mem_range]; exact (mem_Ico.1 ht).2) fun _ _ _ => by positivity)) (g1 _)
      have a1 : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have a0 : 0 ≤ (1 / 2 : ℝ) ^ t := by positivity
      nlinarith
    have h3 : ∑ t ∈ Ico (p + 1) (max (p + 1) (x.K + 1)), ((16 : ℝ) ^ t * |(x.S ^ t) i j|) ^ 2 ≤
        ∑ t ∈ Ico (p + 1) (max (p + 1) (x.K + 1)), 256 ^ t * (x.S ^ t) i j ^ 2 := le_of_eq (sum_congr rfl fun t _ => by
          rw [mul_pow, sq_abs, ← pow_mul, mul_comm t 2, pow_mul]; norm_num)
    exact (mul_le_mul h2 h3 (by positivity) (by norm_num))
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [← mul_sum, sum_comm]
  have h4 : ∀ t ∈ Ico (p + 1) (max (p + 1) (x.K + 1)), ∑ j, 256 ^ t * (x.S ^ t) i j ^ 2 ≤ y ^ (p + 1) * (1 / 4) ^ (t - (p + 1)) := by
    intro t ht
    have ht1 := (mem_Ico.1 ht).1
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [← mul_sum]
    have := pow_row h u i
    calc _ ≤ 256 ^ (u + 1) * ((A * x.s) ^ 2) ^ (u + 1) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = y ^ (u + 1) := by rw [hy, mul_pow 256]
      _ = y ^ (p + 1) * y ^ (u + 1 - (p + 1)) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := by gcongr
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h4) (by norm_num)).trans ?_
  rw [← mul_sum, sum_Ico_eq_sum_range]
  have g1 : ∀ N : ℕ, ∑ t ∈ range N, (1 / 4 : ℝ) ^ t ≤ 2 := fun N => by
    have := geom_sum_eq (show (1 / 4 : ℝ) ≠ 1 by norm_num) N
    rw [this]
    have : 0 < (1 / 4 : ℝ) ^ N := by positivity
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  have g2 : ∑ t ∈ range (max (p + 1) (x.K + 1) - (p + 1)), (1 / 4 : ℝ) ^ (p + 1 + t - (p + 1)) ≤ 2 := by
    refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) (g1 _)
    congr 1; omega
  calc _ ≤ 2 * (y ^ (p + 1) * 2) := by gcongr
    _ = _ := by rw [hy, pow_mul, mul_pow A, ← mul_assoc 256, mul_pow (256 * A ^ 2)]; ring

theorem Rp_ent (A : ℝ) (p : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ i j : x.V, x.N (Rp x p i j) ≤ c * x.s ^ (p + 1) := by
  obtain ⟨c, c0, hc⟩ := Rp_row A p
  refine ⟨√c, by positivity, fun x h i j => ?_⟩
  have hs := h.s0
  have h1 := (single_le_sum (f := fun j => x.N (Rp x p i j) ^ 2) (fun _ _ => by positivity) (mem_univ j)).trans (hc x h i)
  refine (abs_le_of_sq_le_sq ?_ (by positivity) |> fun h => (le_abs_self _).trans h)
  rw [mul_pow, Real.sq_sqrt c0, ← pow_mul, mul_comm (p + 1) 2]; exact h1

/-- Sums of products of two rows, in the form used for errors. -/
theorem small2 (A : ℝ) (f g : ∀ x : Ctx, x.V → x.V → ℝ) (hf0 : ∀ x i j, 0 ≤ f x i j) (hg0 : ∀ x i j, 0 ≤ g x i j) (k l : ℕ) (hkl : 5 ≤ k + l)
    (hf : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ i, ∑ j, f x i j ^ 2 ≤ c * x.s ^ (2 * k))
    (hg : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ i, ∑ j, g x i j ^ 2 ≤ c * x.s ^ (2 * l)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.s ^ 2 * ∑ i, ∑ j, f x i j * g x i j ≤ c * x.s ^ 5 := by
  obtain ⟨c, c0, h1⟩ := hf; obtain ⟨d, d0, h2⟩ := hg
  refine ⟨2 * √(c * d), by positivity, fun x h => ?_⟩
  have hs := h.s0
  have r := rowsum2 h (f x) (g x) (hf0 x) (hg0 x) c0 d0 k l (h1 x h) (h2 x h)
  calc _ ≤ x.s ^ 2 * (2 * x.n * (√(c * d) * x.s ^ (k + l))) := by gcongr
    _ = 2 * √(c * d) * x.s ^ (k + l) := by linear_combination 2 * √(c * d) * x.s ^ (k + l) * h.ns
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le h.s1 hkl) (by positivity)

theorem HHs (A : ℝ) : Eq5 A (fun x => HH x 1 1) (fun x => ((2 : ℕ) : PowerSeries ℝ) * (mo (-(2 * (x.p * tS x 4))) 5 + mo (K3 x) 6)) := by
  -- PP B^2 = PP (S^2 z^2) + g^3 z^6 + error
  set W : ∀ x : Ctx, x.V → x.V → PowerSeries ℝ := fun x i j => Rp x 1 i j * (x.B i j * x.B i j) - mo (x.S i j ^ 2) 2 * Rp x 1 i j - mo ((x.S ^ 2) i j ^ 3) 6 with hW
  obtain ⟨e1, e10, g1⟩ := Rem_ent A 1
  obtain ⟨e2, e20, g2⟩ := S2_ent A
  obtain ⟨e3, e30, g3⟩ := Rp_ent A 1
  have bW : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, Ok A x → ∀ i j : x.V, x.N (W x i j) ≤ C * (x.s ^ 2 * (x.N (Rp x 2 i j) * x.N (Rem x 2 i j)) +
      x.s ^ 2 * (x.N (Rp x 1 i j) * x.N (Rem x 3 i j)) + x.s ^ 2 * (|(x.S ^ 2) i j| * x.N (Rp x 3 i j))) := by
    refine ⟨(8 * |A| + e1) + (e1 + 16 * e2) + 256 * e2, by positivity, fun x h i j => ?_⟩
    have hs := h.s0; have hA := h.A1
    rw [abs_of_nonneg (by linarith : 0 ≤ A)]
    have n1 := N0 x (Rem x 1 i j); have n2 := N0 x (Rem x 2 i j); have n3 := N0 x (Rem x 3 i j)
    have m1 := N0 x (Rp x 1 i j); have m2 := N0 x (Rp x 2 i j); have m3 := N0 x (Rp x 3 i j)
    have a0 : 0 ≤ x.s ^ 2 * (x.N (Rp x 2 i j) * x.N (Rem x 2 i j)) := by positivity
    have b0 : 0 ≤ x.s ^ 2 * (x.N (Rp x 1 i j) * x.N (Rem x 3 i j)) := by positivity
    have c0 : 0 ≤ x.s ^ 2 * (|(x.S ^ 2) i j| * x.N (Rp x 3 i j)) := by positivity
    by_cases hh : same i j
    · have z : x.S i j = 0 := by simpa using par_same (x := x) 0 hh
      have r : Rem x 1 i j = mo (-(x.S ^ 2) i j) 2 + Rem x 3 i j := by rw [Rem1_split]; congr 1; exact Rem_same hh 1
      have rp : Rp x 1 i j = mo ((x.S ^ 2) i j) 2 + Rp x 3 i j := by rw [Rp_succ, ← Rp_same hh 1]; norm_num
      set g := (x.S ^ 2) i j with hg
      have e : W x i j = Rp x 1 i j * Rem x 3 i j * (Rem x 1 i j + mo (-g) 2) + mo (g ^ 2) 4 * Rp x 3 i j := by
        have m : mo (g ^ 3) 6 = mo g 2 * (mo (-g) 2 * mo (-g) 2) := by rw [mo_mul, mo_mul]; congr 1; ring
        have m' : mo (g ^ 2) 4 = mo (-g) 2 * mo (-g) 2 := by rw [mo_mul]; congr 1; ring
        simp only [hW]
        rw [B_same hh, z, m, m', r, rp]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mo_zero]; ring
      have g4 : x.N (Rem x 1 i j) ≤ e1 * x.s ^ 2 := by simpa using g1 x h i j
      have gg : x.N (mo (-g) 2) ≤ 16 * (e2 * x.s ^ 2) := (N_mo x _ _).trans (by rw [abs_neg]; have := g2 x h i j; linarith)
      have gq : x.N (mo (g ^ 2) 4) ≤ 256 * (e2 * x.s ^ 2 * |g|) := (N_mo x _ _).trans (by
        rw [abs_pow, sq]; have := mul_le_mul_of_nonneg_right (g2 x h i j) (abs_nonneg g); linarith)
      rw [e]
      refine (N_add x _ _).trans ((add_le_add (N_mul_le x (N_mul x _ _) ((N_add x _ _).trans (add_le_add g4 gg))) (N_mul_le x gq le_rfl)).trans ?_)
      have w1 : 0 ≤ (8 * A + e1) + 256 * e2 := by positivity
      have w2 : 0 ≤ (8 * A + e1) + (e1 + 16 * e2) := by positivity
      nlinarith [mul_nonneg w1 b0, mul_nonneg w2 c0, mul_nonneg (show 0 ≤ (8 * A + e1) + (e1 + 16 * e2) + 256 * e2 by positivity) a0]
    · have z : (x.S ^ 2) i j = 0 := by simpa using par_cross (x := x) 1 hh
      have r : Rem x 1 i j = Rem x 2 i j := Rem_cross hh 0
      have rp : Rp x 1 i j = Rp x 2 i j := Rp_cross hh 0
      have e : W x i j = Rp x 2 i j * Rem x 2 i j * (((2 : ℕ) : PowerSeries ℝ) * mo (x.S i j) 1 + Rem x 2 i j) := by
        have m2 : mo (x.S i j ^ 2) 2 = mo (x.S i j) 1 * mo (x.S i j) 1 := by rw [mo_mul]; congr 1; ring
        simp only [hW]
        rw [B_split, z, r, rp, m2]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mo_zero]; push_cast; ring
      have g4 : x.N (Rem x 2 i j) ≤ e1 * x.s ^ 2 := by rw [← r]; simpa using g1 x h i j
      rw [e]
      have t1 := (N_add x _ _).trans (add_le_add (natm x 2 (N_moS h i j)) g4)
      refine (N_mul_le x (N_mul x _ _) t1).trans ?_
      push_cast
      have w : 0 ≤ (8 * A + e1) + (e1 + 16 * e2) + 256 * e2 := by positivity
      nlinarith [mul_nonneg w b0, mul_nonneg w c0, mul_nonneg (show 0 ≤ (e1 + 16 * e2) + 256 * e2 by positivity) a0]
  have hWs : Eq5 A (fun x => ∑ i, ∑ j, W x i j) (fun _ => 0) := by
    obtain ⟨C, C0, hC⟩ := bW
    obtain ⟨d1, d10, k1⟩ := small2 A (fun x i j => x.N (Rp x 2 i j)) (fun x i j => x.N (Rem x 2 i j)) (fun x _ _ => N0 x _) (fun x _ _ => N0 x _) 3 3 (by norm_num) (Rp_row A 2) (Rem_sq A 2)
    obtain ⟨d2, d20, k2⟩ := small2 A (fun x i j => x.N (Rp x 1 i j)) (fun x i j => x.N (Rem x 3 i j)) (fun x _ _ => N0 x _) (fun x _ _ => N0 x _) 2 4 (by norm_num) (Rp_row A 1) (Rem_sq A 3)
    obtain ⟨d3, d30, k3⟩ := small2 A (fun x i j => |(x.S ^ 2) i j|) (fun x i j => x.N (Rp x 3 i j)) (fun x _ _ => abs_nonneg _) (fun x _ _ => N0 x _) 2 4 (by norm_num)
      ⟨A ^ 4, by positivity, fun x h i => by simp only [sq_abs]; exact S2_row h i⟩ (Rp_row A 3)
    refine ⟨C * (d1 + d2 + d3), by positivity, fun x h => ?_⟩
    rw [sub_zero]
    refine (N_sum x _ _).trans ((sum_le_sum fun i _ => (N_sum x _ _).trans (sum_le_sum fun j _ => hC x h i j)).trans ?_)
    simp only [← mul_sum, sum_add_distrib]
    have := k1 x h; have := k2 x h; have := k3 x h
    calc _ ≤ C * (d1 * x.s ^ 5 + d2 * x.s ^ 5 + d3 * x.s ^ 5) := by gcongr
      _ = _ := by ring
  -- the term with S^2 z^2
  have hp : Eq5 A (fun x => x.p • ∑ i, ∑ j, mo (x.S i j) 2 * Rp x 1 i j) (fun x => mo (-(2 * (x.p * tS x 4))) 5) := by
    obtain ⟨d, d0, k⟩ := small2 A (fun x i j => |x.S i j|) (fun x i j => x.N (Rp x 4 i j)) (fun x _ _ => abs_nonneg _) (fun x _ _ => N0 x _) 1 5 (by norm_num)
      ⟨A ^ 2, by positivity, fun x h i => by simp only [sq_abs]; exact (S_row h i).trans (le_of_eq (by ring))⟩ (Rp_row A 4)
    refine ⟨16 * |A| * d, by positivity, fun x h => ?_⟩
    have hs := h.s0; have hA := h.A1
    have e : x.p • ∑ i, ∑ j, mo (x.S i j) 2 * Rp x 1 i j - mo (-(2 * (x.p * tS x 4))) 5 = x.p • ∑ i, ∑ j, mo (x.S i j) 2 * Rp x 4 i j := by
      rw [show -(2 * (x.p * tS x 4)) = x.p * (-(2 * tS x 4)) by ring, ← mo_smul, ← smul_sub, ← SS3, mul_sum, ← sum_neg_distrib]
      simp only [mul_sum, ← sum_neg_distrib, ← mo_sum, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hh : same i j
      · have : x.S i j = 0 := by simpa using par_same (x := x) 0 hh
        rw [this]; simp [mo_zero]
      · rw [Rp_cross hh 0, Rp_succ, Rp_cross hh 1, mul_add, mo_mul, sub_eq_iff_eq_add]
        rw [add_comm]; congr 2; push_cast; ring
    rw [e, N_smul]
    have t : x.N (∑ i, ∑ j, mo (x.S i j) 2 * Rp x 4 i j) ≤ 16 * ∑ i, ∑ j, |x.S i j| * x.N (Rp x 4 i j) := by
      refine (N_sum x _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun i _ => (N_sum x _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ => (N_mul_le x (N_mo x _ _) le_rfl).trans (le_of_eq (by norm_num; ring))
    refine (mul_le_mul (p_le h) t (N0 x _) (by positivity)).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ A)]
    have := k x h
    calc _ = 16 * A * (x.s ^ 2 * ∑ i, ∑ j, |x.S i j| * x.N (Rp x 4 i j)) := by ring
      _ ≤ 16 * A * (d * x.s ^ 5) := by gcongr
      _ = _ := by ring
  have a := (hWs.add hp).add (Eq5.of_eq (A := A) (f := fun x => mo (K3 x) 6) (g := fun x => mo (K3 x) 6) fun _ _ => rfl)
  obtain ⟨c, c0, hc⟩ := a.nat 2
  refine ⟨c, c0, fun x h => le_trans (le_of_eq ?_) (hc x h)⟩
  congr 1
  beta_reduce
  have s := SqR h (Rp x 1) 2 (fun j => by
    simp only [← PP_Rp h, PP, smul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    have : ∀ k, χ x j k • ty x 1 1 i • (x.B i k * x.B i j) = (χ x j k • x.B i k) * (ty x 1 1 i • x.B i j) := fun k => by
      rw [smul_mul_assoc, mul_smul_comm]
    simp only [this]; rw [← sum_mul, show ∑ k, χ x j k • x.B i k = 0 from B_ker h _ _ i, zero_mul])
  have w : ∑ i, ∑ j, W x i j = ∑ i, ∑ j, Rp x 1 i j * (x.B i j * x.B i j) - x.p • ∑ i, ∑ j, mo (x.S i j) 2 * Rp x 1 i j - mo (K3 x) 6 := by
    rw [← s, K3]
    simp only [hW, sum_sub_distrib, ← mo_sum]
  have hh : HH x 1 1 = ((2 : ℕ) : PowerSeries ℝ) * ∑ i, ∑ j, Rp x 1 i j * (x.B i j * x.B i j) := by
    rw [HH]; simp only [mul_sum, PP_Rp h]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by push_cast; ring
  rw [w, hh]; ring

end DiagonalSecond
