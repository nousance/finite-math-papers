module

public import Review.SquaresRouteProof.Anti

@[expose] public section

/-! # The numerical step -/

noncomputable section
namespace SquaresRt
open Finset MarginCost MarginLowRank MarginGood MarginMatch SquaresAt
open scoped Classical

/-- All parameters are large. -/
lemma scales {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    15 / ell n ^ 4 ≤ η / 8 / 2 ∧ 10 * ell n ≤ Real.exp (η / 8 * ell n / 2) ∧ 100 ≤ ell n := by
  obtain ⟨n₁, h⟩ := ell_large (max 100 (max (240 / η) (10 * 512 / η ^ 2)))
  refine ⟨n₁, fun n hn => ?_⟩
  have h0 := h n hn
  have h1 : 100 ≤ ell n := (le_max_left _ _).trans h0
  have h2 : 240 / η ≤ ell n := ((le_max_left _ _).trans (le_max_right _ _)).trans h0
  have h3 : 10 * 512 / η ^ 2 ≤ ell n := ((le_max_right _ _).trans (le_max_right _ _)).trans h0
  have L0 : 0 < ell n := by linarith
  refine ⟨?_, ?_, h1⟩
  · rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hη] at h2
    have : ell n ≤ ell n ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  · have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ η / 8 * ell n / 2 by positivity)
    refine le_trans ?_ this
    rw [div_le_iff₀ (by positivity)] at h3
    have : 10 * 512 * ell n ≤ ell n * η ^ 2 * ell n := by nlinarith
    have : 0 ≤ η / 8 * ell n / 2 := by positivity
    nlinarith

lemma U_bound {n M' : ℕ} {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (n0 : 0 < n) (m0 : 0 < M') :
    MarginCost.Answer.B p M' n * Real.exp (1 * n) ≤
      Real.exp (n * ((Real.log (1 / η) - Real.log M') / 2) + M' * ((Real.log (1 / η) - Real.log n) / 2) + n) := by
  have w : ∀ k : ℕ, 0 < k → (width p k)⁻¹ ≤ Real.exp ((Real.log (1 / η) - Real.log k) / 2) := by
    intro k hk
    have k0 : (0 : ℝ) < k := by exact_mod_cast hk
    have : Real.exp ((Real.log (1 / η) - Real.log k) / 2) = (Real.sqrt (η * k))⁻¹ := by
      rw [← Real.log_div (by positivity) (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), Real.rpow_def_of_pos (by positivity)]
      congr 1
      rw [show 1 / η / (k : ℝ) = (η * k)⁻¹ by field_simp, Real.log_inv]; ring
    rw [this]
    unfold width
    have s : η ≤ 2 * Real.pi * (p * (1 - p)) := by
      have : η * (1 / 2) ≤ p * (1 - p) := by nlinarith
      nlinarith [Real.pi_gt_three]
    gcongr
  rw [MarginCost.Answer.B_eq p _ _ (by linarith) (by linarith)]
  unfold norma
  have w0 : ∀ k : ℕ, 0 ≤ (width p k)⁻¹ := fun k => by unfold width; positivity
  calc _ ≤ Real.exp ((Real.log (1 / η) - Real.log M') / 2) ^ n * Real.exp ((Real.log (1 / η) - Real.log n) / 2) ^ M' * Real.exp (1 * n) := by
        gcongr
        all_goals first | exact w _ m0 | exact w _ n0 | exact w0 _ | exact pow_nonneg (w0 _) _
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, one_mul]

lemma numbers {n M M' m : ℕ} {η g u L : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (Mr : (n : ℝ) = M + M') (n0 : 0 < n) (L0 : 0 < L)
    (LN : Real.log n = 20 * Real.log L) (PW : L ^ 20 = n) (l5 : Real.exp (4 * (2 * g + 19)) ≤ L) (l3 : 100 ≤ L) (hg : g = Real.log (40 / η))
    (nL : (n : ℝ) / L = L ^ 19) (m1 : (n : ℝ) / L ≤ M') (m2 : (M' : ℝ) ≤ n / L + 1) (m4 : (M' : ℝ) ≤ n / 4) (m6 : 0 < M')
    (k2 : (m : ℝ) ≤ 11 * L + 11 * L ^ 6 + 1)
    (hu : u = n * ((Real.log (1 / η) - Real.log M') / 2) + M' * ((Real.log (1 / η) - Real.log n) / 2) + n) :
    L ^ 10 + (M * (g - 10 * Real.log L) + u + (2 * n + (m * L ^ 10 + (n + M * (4 - Real.log L) + L * M')))) ≤ -(n * Real.log n) - 4 * n - L ^ 10 := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨y, hy⟩ : ∃ y, y = Real.log L := ⟨_, rfl⟩
  have y1 : 4 * (2 * g + 19) ≤ y := by rw [hy, Real.le_log_iff_exp_le L0]; exact l5
  have g1 : Real.log (1 / η) ≤ g := by rw [hg]; apply Real.log_le_log (by positivity); gcongr; norm_num
  have g0 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have lm : 19 * y ≤ Real.log M' := by
    rw [hy, show (19 : ℝ) * Real.log L = (19 : ℕ) * Real.log L by norm_num, ← Real.log_pow, ← nL]
    exact Real.log_le_log (by positivity) m1
  have pw : L ^ 10 + m * L ^ 10 + L ^ 10 ≤ n := by
    have a1 : L ≤ L ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have a2 : 1 ≤ L ^ 6 := one_le_pow₀ (by linarith)
    have a3 : (m : ℝ) ≤ 23 * L ^ 6 := by linarith
    calc _ ≤ L ^ 10 * L ^ 6 + 23 * L ^ 6 * L ^ 10 + L ^ 10 * L ^ 6 := by
          gcongr <;> exact le_mul_of_one_le_right (by positivity) a2
      _ = 25 * L ^ 16 := by ring
      _ ≤ L ^ 4 * L ^ 16 := by
          gcongr
          calc (25 : ℝ) ≤ 100 ^ 4 := by norm_num
            _ ≤ L ^ 4 := by gcongr
      _ = n := by rw [← PW]; ring
  have lM : L * M' ≤ 2 * n := by
    calc L * M' ≤ L * (n / L + 1) := by gcongr
      _ = n + L := by field_simp
      _ ≤ _ := by
          have : L ≤ L ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
          linarith
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have M'0 : (0 : ℝ) ≤ M' := Nat.cast_nonneg _
  rw [hu, LN, ← hy]
  have b1 : (n : ℝ) * (19 * y) ≤ n * Real.log M' := by gcongr
  have b2 : (n : ℝ) * Real.log (1 / η) ≤ n * g := by gcongr
  have b3 : (M' : ℝ) * Real.log (1 / η) ≤ M' * g := by gcongr
  have y0 : 0 ≤ y := by linarith
  have b4 : (M' : ℝ) * y ≤ n / 4 * y := by gcongr
  have b5 : (M' : ℝ) * g ≤ n * g := by
    have : 0 ≤ g := by linarith
    exact mul_le_mul_of_nonneg_right (by linarith) this
  have b6 : (n : ℝ) * (4 * (2 * g + 19)) ≤ n * y := by gcongr
  have g0' : 0 ≤ (n : ℝ) * g := by have : 0 ≤ g := by linarith
                                   positivity
  have eM : (M : ℝ) = n - M' := by linarith
  rw [eM]
  nlinarith

lemma powers {n M M' m : ℕ} {η g u L : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (Mr : (n : ℝ) = M + M') (n0 : 0 < n) (L0 : 0 < L)
    (LN : Real.log n = 20 * Real.log L) (PW : L ^ 20 = n) (l5 : Real.exp (4 * (2 * g + 19)) ≤ L) (l3 : 100 ≤ L) (hg : g = Real.log (40 / η))
    (nL : (n : ℝ) / L = L ^ 19) (m1 : (n : ℝ) / L ≤ M') (m2 : (M' : ℝ) ≤ n / L + 1) (m4 : (M' : ℝ) ≤ n / 4) (m6 : 0 < M')
    (k2 : (m : ℝ) ≤ 11 * L + 11 * L ^ 6 + 1)
    (hu : u = n * ((Real.log (1 / η) - Real.log M') / 2) + M' * ((Real.log (1 / η) - Real.log n) / 2) + n)
    (SQ : Real.sqrt n = L ^ 10) {q : ℕ} (qr : (q : ℝ) ≤ Real.exp (L ^ 10)) :
    q * ((40 / η / Real.sqrt n) ^ M * Real.exp u * (4 ^ n * (q ^ m * (2 ^ n * (40 / L) ^ M * Real.exp (L * M'))))) ≤
      Real.exp (-(n * Real.log n) - 4 * n - L ^ 10) := by
  have f1 : 40 / η / Real.sqrt n = Real.exp (g - 10 * Real.log L) := by
    rw [Real.exp_sub, hg, Real.exp_log (by positivity), SQ]
    congr 1
    rw [show (10 : ℝ) * Real.log L = (10 : ℕ) * Real.log L by norm_num, Real.exp_nat_mul, Real.exp_log L0]
  have f2 : 40 / L ≤ Real.exp (4 - Real.log L) := by
    rw [Real.exp_sub, Real.exp_log L0]
    gcongr
    have := Real.exp_one_gt_d9
    calc (40 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr; linarith
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have f3 : (4 : ℝ) ^ n ≤ Real.exp (2 * n) := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.exp_one_gt_d9
      calc (4 : ℝ) ≤ 2 ^ 2 := by norm_num
        _ ≤ Real.exp 1 ^ 2 := by gcongr; linarith
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    calc _ ≤ Real.exp 2 ^ n := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have f4 : (2 : ℝ) ^ n ≤ Real.exp n := by
    calc _ ≤ Real.exp 1 ^ n := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  calc _ ≤ Real.exp (L ^ 10) * (Real.exp (g - 10 * Real.log L) ^ M * Real.exp u * (Real.exp (2 * n) * (Real.exp (L ^ 10) ^ m * (Real.exp n * Real.exp (4 - Real.log L) ^ M * Real.exp (L * M'))))) := by
        rw [f1]; gcongr
    _ = Real.exp (L ^ 10 + (M * (g - 10 * Real.log L) + u + (2 * n + (m * L ^ 10 + (n + M * (4 - Real.log L) + L * M'))))) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := by
        exact Real.exp_le_exp.2 (numbers hη hη1 Mr n0 L0 LN PW l5 l3 hg nL m1 m2 m4 m6 k2 hu)

set_option maxHeartbeats 1000000 in
theorem conc_rare {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
    (#{X : Table n n | Reg a a X ∧ ∃ q : ℕ, 2 ≤ q ∧ (q : ℝ) ≤ Real.exp (Real.sqrt n) ∧ Conc (η / 8) (SquaresLn.tr X) q} : ℝ) ≤
      (#{X : Table n n | Reg a a X} : ℝ) * Real.exp (-(2 * n)) := by
  obtain ⟨n₁, H1⟩ := ratio hη
  obtain ⟨n₂, H2⟩ := scales hη
  obtain ⟨M₀, H3⟩ := MarginCost.Answer.cost_upper hη one_pos
  obtain ⟨g, hg⟩ : ∃ g, g = Real.log (40 / η) := ⟨_, rfl⟩
  obtain ⟨n₃, H4⟩ := ell_large (max (M₀ + 1) (Real.exp (4 * (2 * g + 19))))
  refine ⟨max n₁ (max n₂ (max n₃ 1)), fun n hn p p1 p2 a ha => ?_⟩
  obtain ⟨l1, l2, l3⟩ := H2 n (by omega)
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have l4 := (le_max_left _ _).trans (H4 n (by omega))
  have l5 := (le_max_right _ _).trans (H4 n (by omega))
  have p0 : 0 ≤ p := by linarith
  have p3 : p ≤ 1 := by linarith
  refine (H1 n (by omega) p p1 p2 a ha (fun c => ∃ q : ℕ, 2 ≤ q ∧ (q : ℝ) ≤ Real.exp (Real.sqrt n) ∧ Conc (η / 8) c q)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have LN := ell_log n0
  have SQ := ell_sqrt n
  have PW := ell_pow n
  obtain ⟨L, hL⟩ : ∃ L, L = ell n := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; linarith
  obtain ⟨M', hM'⟩ : ∃ M' : ℕ, M' = ⌈(n : ℝ) / L⌉₊ := ⟨_, rfl⟩
  have m1 : (n : ℝ) / L ≤ M' := hM' ▸ Nat.le_ceil _
  have m2 : (M' : ℝ) ≤ n / L + 1 := hM' ▸ (Nat.ceil_lt_add_one (by positivity)).le
  have nL : (n : ℝ) / L = L ^ 19 := by rw [← PW, ← hL]; field_simp
  rw [← hL] at LN PW SQ l5 l4
  have l3' : 100 ≤ L := hL ▸ l3
  have big : (100 : ℝ) ≤ n := by
    rw [← PW]; exact l3'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hM0 : M₀ ≤ M' := by
    have : (M₀ : ℝ) ≤ M' := by
      refine le_trans ?_ m1
      rw [nL]
      have : L ≤ L ^ 19 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    exact_mod_cast this
  have m4 : (M' : ℝ) ≤ n / 4 := by
    have : (n : ℝ) / L ≤ n / 100 := by gcongr
    linarith
  have m5 : M' ≤ n := by
    have : (M' : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have m6 : 0 < M' := by
    have : (0 : ℝ) < M' := lt_of_lt_of_le (by positivity) m1
    exact_mod_cast this
  obtain ⟨M, hM⟩ : ∃ M, n = M + M' := ⟨n - M', by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈11 * L + 11 * L ^ 6⌉₊ := ⟨_, rfl⟩
  have k1 : 11 * L + 11 * L ^ 6 ≤ m := hm ▸ Nat.le_ceil _
  have k2 : (m : ℝ) ≤ 11 * L + 11 * L ^ 6 + 1 := hm ▸ (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ⌊Real.exp (Real.sqrt n)⌋₊ := ⟨_, rfl⟩
  have Q1 : (Q : ℝ) ≤ Real.exp (L ^ 10) := by rw [hQ, ← SQ]; exact Nat.floor_le (Real.exp_pos _).le
  obtain ⟨u, hu⟩ : ∃ u, u = n * ((Real.log (1 / η) - Real.log M') / 2) + M' * ((Real.log (1 / η) - Real.log n) / 2) + n := ⟨_, rfl⟩
  have each : ∀ q ∈ Icc 2 Q, pay (n := n) p a (fun c => Conc (η / 8) c q) ≤ Real.exp (-(n * Real.log n) - 4 * n - L ^ 10) := by
    intro q hq
    rw [mem_Icc] at hq
    have qr : (q : ℝ) ≤ Real.exp (L ^ 10) := le_trans (by exact_mod_cast hq.2) Q1
    refine (conc_one hM n0 hq.1 hη hη1 p1 p2 l1 l2 l3 (m := m) (by rw [← hL]; exact k1) (U := Real.exp u) (Real.exp_pos _).le (fun e' => ?_)).trans ?_
    · refine le_trans ?_ ((H3 M' n hM0 m5 p p1 p2 (fun _ => a) e').trans (hu ▸ U_bound hη hη1 p1 p2 n0 m6))
      exact le_rfl
    rw [← hL]
    exact powers hη hη1 (by exact_mod_cast hM) n0 L0 LN PW l5 l3' hg nL m1 m2 m4 m6 k2 hu SQ qr
  calc _ ≤ Real.exp (n * Real.log n + 2 * n) * ∑ q ∈ Icc 2 Q, pay (n := n) p a (fun c => Conc (η / 8) c q) := by
        gcongr
        refine pay_exists p0 p3 a _ _ _ fun c hc => ?_
        obtain ⟨q, q2, q1, h⟩ := hc
        exact ⟨q, mem_Icc.2 ⟨q2, hQ ▸ Nat.le_floor q1⟩, h⟩
    _ ≤ Real.exp (n * Real.log n + 2 * n) * (Real.exp (L ^ 10) * Real.exp (-(n * Real.log n) - 4 * n - L ^ 10)) := by
        gcongr
        refine (sum_le_sum each).trans ?_
        rw [sum_const, nsmul_eq_mul]
        gcongr
        refine le_trans ?_ Q1
        rw [Nat.card_Icc]; exact_mod_cast (by omega : Q + 1 - 2 ≤ Q)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end SquaresRt
