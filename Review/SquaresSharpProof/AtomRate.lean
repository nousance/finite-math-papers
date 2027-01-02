module

public import Review.SquaresSharpProof.Cover
public import Review.SquaresRouteProof.ClassRate

@[expose] public section

/-! # The atom lemma -/

noncomputable section
namespace SquaresSh
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt SquaresRt
open scoped Classical

/-- The scale A = n / log^10 n. -/
def AA (n : ℕ) : ℝ := n / Real.log n ^ 10

/-- All facts about the scales. -/
lemma sizes (K : ℝ) (hK : 10 ≤ K) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → K ≤ Real.log n ∧ K * Real.log n ^ 6 ≤ ell n ∧ K * Real.log n ^ 100 ≤ n ∧ K * Real.log n ^ 50 ≤ Real.sqrt n := by
  obtain ⟨n₀, h⟩ := log_scale K
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := h n hn
  have l1 : 1 ≤ Real.log n := by linarith
  have K1 : 1 ≤ K := by linarith
  have p6 : 1 ≤ Real.log n ^ 6 := one_le_pow₀ l1
  have e1 : (K * Real.log n ^ 6) ^ 20 ≤ n := (pow_le_pow_left₀ (by positivity) h2 20).trans (le_of_eq (ell_pow n))
  have e2 : (K * Real.log n ^ 6) ^ 10 ≤ Real.sqrt n := by rw [ell_sqrt n]; gcongr
  have a : ∀ k : ℕ, k ≠ 0 → K ≤ K ^ k := fun k hk => le_self_pow₀ K1 hk
  refine ⟨h1, h2, le_trans ?_ e1, le_trans ?_ e2⟩
  · rw [mul_pow, ← pow_mul]; exact mul_le_mul (a _ (by norm_num)) (pow_le_pow_right₀ l1 (by norm_num)) (by positivity) (by positivity)
  · rw [mul_pow, ← pow_mul]; exact mul_le_mul (a _ (by norm_num)) (pow_le_pow_right₀ l1 (by norm_num)) (by positivity) (by positivity)

lemma many_words {n k m : ℕ} {l α : ℝ} (hl : l = Real.log n) (n0 : 0 < n) (hα : 0 < α) (l0 : 10 ≤ l) (la : 1000 / α ≤ l) (ln : 10 * l ^ 100 ≤ n)
    (hk : k = ⌊α * n⌋₊) (kn : k ≤ n) (hm : (m : ℝ) ≤ 43 * (n / l ^ 5)) : (k + 1) * (2 * n + 1) ^ m < 2 ^ k := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have l1 : 1 ≤ l := by linarith
  have nl : (n : ℝ) = Real.exp l := by rw [hl, Real.exp_log nr]
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have c1 : (2 * n + 1 : ℝ) ≤ Real.exp (2 * l) := by
    have : (3 : ℝ) ≤ Real.exp l := by linarith [Real.add_one_le_exp l]
    calc (2 * n + 1 : ℝ) ≤ 3 * n := by linarith
      _ ≤ Real.exp l * Real.exp l := by rw [← nl] at this ⊢; gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have c2 : ((k : ℝ) + 1) ≤ Real.exp (2 * l) := by
    have : (k : ℝ) ≤ n := by exact_mod_cast kn
    linarith
  have c3 : α * n - 1 < k := by rw [hk]; linarith [Nat.lt_floor_add_one (α * n)]
  rw [div_le_iff₀ hα] at la
  have p5 : 0 < l ^ 5 := by positivity
  have d1 : (m : ℝ) * (2 * l) ≤ 86 * (n / l ^ 4) := by
    calc _ ≤ 43 * (n / l ^ 5) * (2 * l) := by gcongr
      _ = _ := by field_simp; ring
  have d2 : (n : ℝ) / l ^ 4 ≤ α * n / 1000 := by
    rw [div_le_iff₀ (by positivity)]
    have : l ≤ l ^ 4 := le_self_pow₀ l1 (by norm_num)
    calc (n : ℝ) ≤ l * α / 1000 * n := le_mul_of_one_le_left nr.le (by linarith)
      _ = α * n / 1000 * l := by ring
      _ ≤ _ := by gcongr
  have d3 : 2 * l + 1 ≤ α * n / 100 := by
    have h1 : l ^ 2 ≤ l ^ 100 := pow_le_pow_right₀ l1 (by norm_num)
    have h2 : α * (10 * l ^ 2) ≤ α * n := by gcongr; linarith
    have h3 : 1000 * l ≤ l * α * l := by gcongr
    nlinarith
  have h : ((k : ℝ) + 1) * (2 * n + 1) ^ m < 2 ^ k := by
    calc _ ≤ Real.exp (2 * l) * Real.exp (2 * l) ^ m := by gcongr
      _ = Real.exp (2 * l + m * (2 * l)) := by rw [Real.exp_add, Real.exp_nat_mul]
      _ < Real.exp (k * Real.log 2) := by
          apply Real.exp_lt_exp.2
          have d5 := Real.log_two_gt_d9
          have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          nlinarith
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  exact_mod_cast h

lemma final_numbers {n m : ℕ} {l η g : ℝ} (hl : l = Real.log n) (n0 : 0 < n) (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hg : g = Real.log (40 / η)) (l0 : 1000 ≤ l) (lg : Real.exp (8 * g + 40) ≤ l) (ln : 10 * l ^ 100 ≤ n)
    (hm : (m : ℝ) ≤ 43 * (n / l ^ 5)) (m1 : 1 ≤ m) (mn : 2 * (m + 1) ≤ n) :
    Real.exp (n * l + 2 * n) * ((2 ^ n * (2 ^ n * n) : ℕ) * ((n ^ m : ℕ) *
      ((((m * n) ^ m) ^ 2 : ℕ) * (((m * n) ^ m : ℕ) * n * (40 / η / Real.sqrt n) ^ (2 * n - m - 2) * (80 / l) ^ (n - 1 - m))))) ≤ Real.exp (-(4 / 5 * n)) := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have l1 : 1 ≤ l := by linarith
  have lp : 0 < l := by linarith
  have nl : (n : ℝ) = Real.exp l := by rw [hl, Real.exp_log nr]
  have g0 : 0 ≤ g := by rw [hg]; apply Real.log_nonneg; rw [le_div_iff₀ hη]; linarith
  have e1 : (40 / η / Real.sqrt n) = Real.exp (g - l / 2) := by
    rw [Real.exp_sub, hg, Real.exp_log (by positivity), hl, ← Real.log_sqrt nr.le, Real.exp_log (Real.sqrt_pos.2 nr)]
  have e2 : 80 / l ≤ Real.exp (5 - Real.log l) := by
    rw [Real.exp_sub, Real.exp_log lp]
    gcongr
    have := Real.exp_one_gt_d9
    calc (80 : ℝ) ≤ 2.7 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := by gcongr; linarith
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have e3 : (2 : ℝ) ^ n ≤ Real.exp n := by
    calc _ ≤ Real.exp 1 ^ n := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have mr : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
  have e4 : ((m : ℝ) * n) ≤ Real.exp (2 * l) := by
    calc (m : ℝ) * n ≤ Real.exp l * Real.exp l := by rw [← nl]; gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have y1 : 8 * g + 40 ≤ Real.log l := by rw [Real.le_log_iff_exp_le lp]; exact lg
  have ml : (m : ℝ) * l ≤ n / 20 := by
    calc _ ≤ 43 * (n / l ^ 5) * l := by gcongr
      _ = n * (43 / l ^ 4) := by field_simp
      _ ≤ n * (1 / 20) := by
          refine mul_le_mul_of_nonneg_left ?_ nr.le
          rw [div_le_iff₀ (by positivity)]
          have : l ≤ l ^ 4 := le_self_pow₀ l1 (by norm_num)
          linarith
      _ = _ := by ring
  have l2 : l ≤ n / 20 := by
    have : l * l ≤ l ^ 100 := by rw [← pow_two]; exact pow_le_pow_right₀ l1 (by norm_num)
    nlinarith
  push_cast
  calc _ ≤ Real.exp (n * l + 2 * n) * ((Real.exp n * (Real.exp n * Real.exp l)) * (Real.exp l ^ m * (((Real.exp (2 * l) ^ m) ^ 2) * (Real.exp (2 * l) ^ m * Real.exp l * Real.exp (g - l / 2) ^ (2 * n - m - 2) * Real.exp (5 - Real.log l) ^ (n - 1 - m))))) := by
        rw [e1]; gcongr
        · exact nl.le
        · exact nl.le
        · exact nl.le
    _ = Real.exp (n * l + 2 * n + (n + (n + l) + (m * l + ((2 : ℕ) * (m * (2 * l)) + (m * (2 * l) + l + (2 * n - m - 2 : ℕ) * (g - l / 2) + (n - 1 - m : ℕ) * (5 - Real.log l)))))) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have c1 : ((2 * n - m - 2 : ℕ) : ℝ) = 2 * n - m - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        have c2 : ((n - 1 - m : ℕ) : ℝ) = n - 1 - m := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [c1, c2]
        have h4 : (n : ℝ) / 4 ≤ n - 1 - m := by
          have : (2 * (m + 1) : ℝ) ≤ n := by exact_mod_cast mn
          linarith
        have h5 : ((n : ℝ) - 1 - m) * (5 - Real.log l) ≤ n / 4 * (-(8 * g + 35)) := by
          calc _ ≤ ((n : ℝ) - 1 - m) * (-(8 * g + 35)) := by
                refine mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            _ ≤ _ := by nlinarith
        have h6 : (0 : ℝ) ≤ (m + 2) * g := by positivity
        push_cast
        nlinarith

/-- Lemma 4.1. -/
theorem atom_rare {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : Negl η fun n _ _ X => ∃ u, SquaresLn.Rel X u ∧ ∃ q : ℕ, ∃ _ : NeZero q,
    2 / q < T (η / 8) (fun i => (u i : ZMod q)) ∧ Real.exp (-(2 * AA n)) < T (η / 8) (fun i => (u i : ZMod q)) := by
  obtain ⟨α, hα⟩ : ∃ α, α = Real.binEntropy η / 2 := ⟨_, rfl⟩
  have H0 : 0 < Real.binEntropy η := Real.binEntropy_pos hη (by linarith)
  have α0 : 0 < α := by rw [hα]; positivity
  have α1 : α ≤ 1 := by rw [hα]; linarith [entropy_two η]
  have l3 : Real.log 3 < 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num), Real.log_two_lt_d9, (by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num : Real.log 3 = Real.log 2 + Real.log (3 / 2))]
  have sums : Negl η fun n _ _ X => ∃ u, SquaresLn.Rel X u ∧ Clash ⌊α * n⌋₊ u := sums_rare hη hη1 α0 (by rw [hα]; nlinarith)
  obtain ⟨g, hg⟩ : ∃ g, g = Real.log (40 / η) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = max (max 1000 (1000 / α)) (max (Real.exp (8 * g + 40)) (max (240 / η) (10 * 512 / η ^ 2))) := ⟨_, rfl⟩
  have K1 : 1000 ≤ K := hK ▸ (le_max_left _ _).trans (le_max_left _ _)
  have K2 : 1000 / α ≤ K := hK ▸ (le_max_right _ _).trans (le_max_left _ _)
  have K3 : Real.exp (8 * g + 40) ≤ K := hK ▸ (le_max_left _ _).trans (le_max_right _ _)
  have K4 : 240 / η ≤ K := hK ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have K5 : 10 * 512 / η ^ 2 ≤ K := hK ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨n₁, H1⟩ := sizes K (by linarith)
  obtain ⟨n₂, H2⟩ := ratio hη
  have viol : Negl η fun n p a X => Viol (η / 8) (AA n) p a ⌊α * n⌋₊ X := by
    refine negl_count _ (max n₁ (max n₂ 1)) fun n hn p p1 p2 a ha => ?_
    obtain ⟨s1, s2, s3, s4⟩ := H1 n (by omega)
    have n0 : 0 < n := by omega
    have nr : (0 : ℝ) < n := by exact_mod_cast n0
    refine (H2 n (by omega) p p1 p2 a ha fun c => Viol (η / 8) (AA n) p a ⌊α * n⌋₊ (SquaresLn.tr c)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    obtain ⟨l, hl⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
    have hA : AA n = n / l ^ 10 := by rw [hl]; rfl
    rw [← hl] at s1 s2 s3 s4
    have l0 : 1000 ≤ l := K1.trans s1
    have l1 : 1 ≤ l := by linarith
    have lp : 0 < l := by linarith
    have ln : 10 * l ^ 100 ≤ n := le_trans (by gcongr; linarith) s3
    have pw : ∀ j : ℕ, j ≤ 100 → l ^ j ≤ n := fun j hj => (pow_le_pow_right₀ l1 hj).trans (by linarith [show 0 ≤ l ^ 100 by positivity])
    have A1 : 1 ≤ AA n := by rw [hA, le_div_iff₀ (by positivity), one_mul]; exact pw 10 (by norm_num)
    have r1 : 1 ≤ (n : ℝ) / l ^ 5 := by rw [le_div_iff₀ (by positivity), one_mul]; exact pw 5 (by norm_num)
    have ce : ((⌈20 * AA n⌉₊ : ℕ) : ℝ) ≤ 21 * AA n := by
      have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 20 * AA n by linarith)).le
      linarith
    have A5 : AA n ≤ n / l ^ 5 := by rw [hA]; exact div_le_div_of_nonneg_left nr.le (by positivity) (pow_le_pow_right₀ l1 (by norm_num))
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈42 * (n / l ^ 5)⌉₊ := ⟨_, rfl⟩
    have m2 : 42 * (n / l ^ 5) ≤ m := hm ▸ Nat.le_ceil _
    have m3 : (m : ℝ) ≤ 43 * (n / l ^ 5) := by
      have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 42 * (n / l ^ 5) by positivity)).le
      rw [← hm] at this; linarith
    have m1 : 1 ≤ m := by
      have : (1 : ℝ) ≤ m := by linarith
      exact_mod_cast this
    have mn : 2 * (m + 1) ≤ n := by
      have a1 : (n : ℝ) / l ^ 5 ≤ n / 1000 := by
        apply div_le_div_of_nonneg_left nr.le (by norm_num)
        exact l0.trans (le_self_pow₀ l1 (by norm_num))
      have : (2 * (m + 1) : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have kn : ⌊α * n⌋₊ ≤ n := by
      have : (⌊α * n⌋₊ : ℝ) ≤ n := (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) α1)
      exact_mod_cast this
    have sq1 : l ≤ Real.sqrt n := by
      refine le_trans ?_ s4
      calc l ≤ l ^ 50 := le_self_pow₀ l1 (by norm_num)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
    have h1 : 15 / l ^ 4 ≤ η / 8 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have a := K4.trans s1
      rw [div_le_iff₀ hη] at a
      have : l ≤ l ^ 4 := le_self_pow₀ l1 (by norm_num)
      nlinarith
    have h2 : 10 * l ≤ Real.exp (η / 8 * l / 2) := by
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ η / 8 * l / 2 by positivity)
      refine le_trans ?_ this
      have a := K5.trans s1
      rw [div_le_iff₀ (by positivity)] at a
      have : 10 * 512 * l ≤ l * η ^ 2 * l := by nlinarith
      have : 0 ≤ η / 8 * l / 2 := by positivity
      nlinarith
    have h4 : 20 * l ^ 3 < ell n ^ 5 := by
      have a1 : l ^ 3 ≤ l ^ 6 := pow_le_pow_right₀ l1 (by norm_num)
      have a0 : 0 < l ^ 3 := by positivity
      have a2 : 1000 * l ^ 3 ≤ ell n := le_trans (by gcongr) s2
      have a3 : 1 ≤ l ^ 3 := one_le_pow₀ l1
      have a4 : ell n ≤ ell n ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have cc : 40 / η / Real.sqrt n ≤ 1 := by
      rw [div_le_one (by linarith)]
      have : 40 / η ≤ 240 / η := by gcongr; norm_num
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left (viol_pay (A := AA n) (B := 21 * AA n * l ^ 5) (L := l) (m := m) m1 mn hη hη1 p1 p2 cc ha kn
      (many_words hl n0 α0 (by linarith) (K2.trans s1) ln rfl kn m3) h1 h2 (by linarith) h4 (by linarith) (by positivity) (by gcongr) ?_) (Real.exp_pos _).le) ?_
    · have : 21 * AA n * l ^ 5 = 21 * (n / l ^ 5) := by rw [hA]; field_simp
      linarith
    · rw [← hl]; exact final_numbers hl n0 hη hη1 hg l0 (K3.trans s1) ln m3 m1 mn
  refine negl_mono (negl_or (spread_rare hη hη1) (negl_or sums viol)) 0 fun n hn p p1 p2 a ha X reg core hE => ?_
  obtain ⟨u, hu, q, hq0, t1, t2⟩ := hE
  by_cases sp : SpreadZ u
  swap
  · exact Or.inl ⟨u, hu, sp⟩
  by_cases cl : Clash ⌊α * n⌋₊ u
  · exact Or.inr (Or.inl ⟨u, hu, cl⟩)
  exact Or.inr (Or.inr ⟨reg, core, u, hu, cl, sp, q, hq0, t1, t2⟩)

end SquaresSh
