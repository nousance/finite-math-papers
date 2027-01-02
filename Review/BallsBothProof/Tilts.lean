module

public import Review.BallsBothProof.Factors

@[expose] public section

/-! The two tilts by functions of the columns are admissible for the rows. -/

noncomputable section
namespace BallsRows
open Finset Filter Topology MeasureTheory
open scoped Classical

/-- The rate with its logarithmic factor. -/
lemma rate_le' {h : ℕ} (hh : 1 ≤ h) (x₁ : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ x, |x| ≤ x₁ → rate h n x ≤ 2 * Real.exp x₁ * √n / √(Real.log n) := by
  filter_upwards [level_facts hh x₁ 1, eventually_ge_atTop 1] with n hn n1 x hx
  obtain ⟨l1, hM, H⟩ := hn
  obtain ⟨u1, -⟩ := H x hx
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have v0 : 0 < √((2 * h - 1) * Real.log n) := by linarith
  have s1 := level_sq x v0
  have s2 := Real.sq_sqrt (show 0 ≤ (2 * h - 1) * Real.log n by nlinarith)
  have vl : √(Real.log n) ≤ √((2 * h - 1) * Real.log n) := Real.sqrt_le_sqrt (by nlinarith)
  have y0 : 0 < √(Real.log n) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨u, hu⟩ : ∃ u, u = level h n x := ⟨_, rfl⟩
  unfold rate
  rw [← hu] at u1 s1 ⊢
  have u0 : 0 < u := by linarith
  have q : BallsGumbel.Q u ≤ (Real.exp x₁ * ((n : ℝ) ^ h)⁻¹ * √n) / (√(Real.log n) / 2) := by
    refine (BallsGumbel.mills u0).1.trans ?_
    have f : BallsGumbel.phi u ≤ Real.exp x₁ * ((n : ℝ) ^ h)⁻¹ * √n := by
      unfold BallsGumbel.phi
      have t1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; nlinarith [Real.two_le_pi])
      calc _ ≤ 1 * Real.exp (-(u ^ 2 / 2)) := by gcongr
        _ ≤ Real.exp (x₁ + -(h * Real.log n) + Real.log n / 2) := by
          rw [one_mul, Real.exp_le_exp, s1, s2]
          nlinarith [sq_nonneg (x / √((2 * h - 1) * Real.log n)), (abs_le.1 hx).1]
        _ = _ := by
          rw [Real.exp_add, Real.exp_add, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), Real.exp_half, Real.exp_log n0]
    gcongr
    linarith
  have c : (n.choose h : ℝ) ≤ (n : ℝ) ^ h := by exact_mod_cast Nat.choose_le_pow n h
  have q0 : 0 ≤ BallsGumbel.Q u := by unfold BallsGumbel.Q; positivity
  calc _ ≤ (n : ℝ) ^ h * ((Real.exp x₁ * ((n : ℝ) ^ h)⁻¹ * √n) / (√(Real.log n) / 2)) := by gcongr
    _ = _ := by field_simp

/-- The factor G changes by a factor near one: K Λ / L is small. -/
lemma damp_small {h : ℕ} (hh : 1 ≤ h) (x₁ C : ℝ) (hC : 0 ≤ C) {ε₀ θ : ℝ} (hε : 0 < ε₀) (hθ : 0 < θ) : ∀ᶠ n : ℕ in atTop, ∀ x, |x| ≤ x₁ →
    10 * rate h n x * (C * (BallsTilt.size n + 1 : ℕ) / (ε₀ * √(n * Real.log n))) ≤ θ := by
  have L := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have t : Tendsto (fun n : ℕ => Real.log n ^ (1 / 3 : ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp L
  filter_upwards [rate_le' hh x₁, L.eventually_ge_atTop 1, eventually_ge_atTop 1, t.eventually_ge_atTop (60 * Real.exp x₁ * C / (ε₀ * θ))] with n h1 l1 n1 h2 x hx
  simp only [Function.comp] at l1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  obtain ⟨y, hy⟩ : ∃ y, y = Real.log n := ⟨_, rfl⟩
  rw [← hy] at l1 h2 ⊢
  have y0 : 0 < y := by linarith
  have k : ((BallsTilt.size n + 1 : ℕ) : ℝ) ≤ 3 * y ^ (2 / 3 : ℝ) := by
    have a1 : (BallsTilt.size n : ℝ) < Real.log n ^ (2 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one (by rw [← hy]; positivity)
    rw [← hy] at a1
    have a2 : 1 ≤ y ^ (2 / 3 : ℝ) := Real.one_le_rpow l1 (by norm_num)
    push_cast; linarith
  have r := h1 x hx
  rw [← hy] at r
  have s : √(n * y) = √n * √y := Real.sqrt_mul n0.le y
  have sy : √y * √y = y := Real.mul_self_sqrt y0.le
  have sy0 : 0 < √y := Real.sqrt_pos.2 y0
  have sn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have e : y = y ^ (2 / 3 : ℝ) * y ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add y0]; norm_num
  have z0 : 0 < y ^ (1 / 3 : ℝ) := by positivity
  have z1 : 0 < y ^ (2 / 3 : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity)] at h2
  have r0 := rate_nonneg h n x
  calc _ ≤ 10 * (2 * Real.exp x₁ * √n / √y) * (C * (3 * y ^ (2 / 3 : ℝ)) / (ε₀ * √(n * y))) := by gcongr
    _ = (60 * Real.exp x₁ * C) * y ^ (2 / 3 : ℝ) / (ε₀ * (√y * √y)) := by rw [s]; field_simp; ring
    _ = (60 * Real.exp x₁ * C) / (ε₀ * y ^ (1 / 3 : ℝ)) := by rw [sy]; nth_rewrite 2 [e]; field_simp
    _ ≤ θ := by rw [div_le_iff₀ (by positivity)]; linarith

/-- With clipped averages every threshold is far enough. -/
lemma phi_small {h : ℕ} (hh : 1 ≤ h) (x₁ : ℝ) {ε₀ : ℝ} (hε : 0 < ε₀) (hε1 : ε₀ ≤ 1 / (600 * h)) : ∀ᶠ n : ℕ in atTop, ∀ x, |x| ≤ x₁ →
    ∃ m : ℝ, (1 ≤ m ∧ 1 / 2 * √(Real.log n) ≤ m) ∧ m * √n ≤ √n * level h n x - ramp n - 2 * ε₀ * √(n * Real.log n) ∧ BallsGumbel.phi m ≤ (n : ℝ) ^ (-(h : ℝ) + 1 / 2 + 1 / 100) := by
  have L := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [L.eventually_ge_atTop (1 + (2 * (|x₁| + 1) / ε₀) ^ 2), eventually_ge_atTop 1] with n l1 n1 x hx
  simp only [Function.comp] at l1
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  obtain ⟨y, hy⟩ : ∃ y, y = √(Real.log n) := ⟨_, rfl⟩
  have l0 : 1 ≤ Real.log n := by nlinarith [sq_nonneg (2 * (|x₁| + 1) / ε₀)]
  have y2 : y ^ 2 = Real.log n := by rw [hy]; exact Real.sq_sqrt (by linarith)
  have y1 : 2 * (|x₁| + 1) / ε₀ ≤ y := by rw [hy]; exact Real.le_sqrt_of_sq_le (by linarith)
  have yy : 1 ≤ y := by rw [hy]; exact Real.one_le_sqrt.2 l0
  rw [div_le_iff₀ hε] at y1
  obtain ⟨r, hr⟩ : ∃ r, r = √(2 * h - 1 : ℝ) := ⟨_, rfl⟩
  have r2 : r ^ 2 = 2 * h - 1 := by rw [hr]; exact Real.sq_sqrt (by linarith)
  have r1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 (by linarith)
  have r3 : r ≤ 2 * h := by nlinarith
  have hv : √((2 * h - 1) * Real.log n) = r * y := by rw [Real.sqrt_mul (by linarith), hr, hy]
  have e3 : 3 * ε₀ * r ≤ 1 / 100 := by
    rw [le_div_iff₀ (by positivity)] at hε1
    nlinarith [mul_le_mul_of_nonneg_left r3 hε.le]
  have e4 : 3 * ε₀ ≤ 1 / 100 := by nlinarith
  have y5 : 2 ≤ y := by
    have : ε₀ ≤ 1 := by nlinarith
    nlinarith [abs_nonneg x₁]
  refine ⟨(r - 3 * ε₀) * y, ⟨by nlinarith, by rw [← hy]; nlinarith⟩, ?_, ?_⟩
  · have sn : √(n * Real.log n) = √n * y := by rw [Real.sqrt_mul n0.le, hy]
    have sn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
    have rm : ramp n ≤ √n := by
      unfold ramp; rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n1) (by norm_num)
    have lv : r * y - |x₁| ≤ level h n x := by
      unfold level; rw [hv]
      have w1 : 1 ≤ r * y := by nlinarith
      have : -|x₁| ≤ x / (r * y) := by
        rw [le_div_iff₀ (by linarith)]
        have := (abs_le.1 hx).1
        nlinarith [le_abs_self x₁, abs_nonneg x₁]
      linarith
    rw [sn]
    have k1 : ε₀ * y ≥ |x₁| + 1 := by nlinarith [abs_nonneg x₁]
    have k2 : (r - 3 * ε₀) * y ≤ level h n x - 1 - 2 * ε₀ * y := by nlinarith
    calc (r - 3 * ε₀) * y * √n ≤ (level h n x - 1 - 2 * ε₀ * y) * √n := by gcongr
      _ = √n * level h n x - √n - 2 * ε₀ * (√n * y) := by ring
      _ ≤ _ := by linarith
  · unfold BallsGumbel.phi
    have t1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; nlinarith [Real.two_le_pi])
    rw [Real.rpow_def_of_pos n0]
    calc _ ≤ 1 * Real.exp (-(((r - 3 * ε₀) * y) ^ 2 / 2)) := by gcongr
      _ ≤ _ := by
        rw [one_mul, Real.exp_le_exp, mul_pow, y2]
        have : 2 * h - 1 - 1 / 50 ≤ (r - 3 * ε₀) ^ 2 := by nlinarith
        nlinarith

variable {n : ℕ} {G : Type} [Fintype G]

/-- The weight F for both choices: the damping factor of the columns times exp(-D). -/
def tiltBy (ρ : Fin n → Option G) (d : ℕ) (X₀ : Table n) (F : Table n → ℝ) (X : Table n) : ℝ := F X / ∑ Y ∈ env ρ d X₀, F Y

/-- F = G Q on the columns gives an admissible tilt for the rows. -/
theorem tilt_Q {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) (x₁ : ℝ) (l A : ℕ) {ε ε₀ : ℝ} (hε : 0 < ε) (hε0 : 0 < ε₀) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n →
    ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G), (∀ g, 1 ≤ size ρ g ∧ size ρ g ≤ BallsTilt.size n + 1) → ∀ X₀ ∈ tables n d,
    ∀ x a : ℝ, |x| ≤ x₁ → Admissible ρ d X₀ (tiltBy ρ d X₀ fun X => damp h (d / n) f ρ (rate h n x) (ε₀ * √(n * Real.log n)) (flip X) *
      Real.exp (-penalty h (rate h n x) (weight n) (ramp n) a (BallsGroup.W h (d / n) f (flip X)))) l ε (1 / (n : ℝ) ^ A) := by
  have hh : 1 ≤ h := by have := BallsNormal.nonaffine_two hf; omega
  obtain ⟨δ, d0, T⟩ := disjoint_tilt hη hf x₁ l A hε
  filter_upwards [T, damp_small hh x₁ (2 * (1 / η) ^ h * l) (by positivity) hε0 (Real.log_pos (show 1 < 1 + δ by linarith)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ), eventually_ge_atTop 1] with n T hd l1 n1 d d1 d2 G _ ρ hρ X₀ h₀ x a hx
  simp only [Function.comp] at l1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have L0 : 0 < ε₀ * √(n * Real.log n) := by positivity
  have := T d d1 d2 G ρ hρ X₀ h₀ x a (abs_le.1 hx).1 (fun X => damp h (d / n) f ρ (rate h n x) (ε₀ * √(n * Real.log n)) (flip X)) (fun _ _ => Real.exp_pos _) (fun F hF X _ Y _ o => by
    refine (damp_near (Y := flip Y) (c := 2 * (1 / η) ^ h * (l * (BallsTilt.size n + 1 : ℕ))) (by positivity) (rate_nonneg h n x) L0 fun I => ?_).trans ?_
    · exact avg_near (fun g => (hρ g).2) hF (fun t ht => BallsNormal.res_bound hη ((le_div_iff₀ n0).2 d1) ((div_le_iff₀ n0).2 d2) hf ht) (off_symm o) I
    · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [← Real.exp_log (show 0 < 1 + δ by linarith), Real.exp_le_exp]
      refine le_trans (le_of_eq ?_) (hd x hx)
      ring)
  unfold tiltBy
  convert this using 3
  · exact mul_comm _ _
  · exact sum_congr rfl fun _ _ => mul_comm _ _

/-- F = G J on the columns gives an admissible tilt for the rows. -/
theorem tilt_J {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) (x₁ : ℝ) (l A : ℕ) {ε ε₀ : ℝ} (hε : 0 < ε) (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1 / (600 * h)) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n →
    ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G), (∀ g, 1 ≤ size ρ g ∧ size ρ g ≤ BallsTilt.size n + 1) → (∀ i, ρ i ≠ none) → ∀ X₀ ∈ tables n d,
    ∀ x c : ℝ, |x| ≤ x₁ → 0 ≤ c → c ≤ 2 → Admissible ρ d X₀ (tiltBy ρ d X₀ fun X => damp h (d / n) f ρ (rate h n x) (ε₀ * √(n * Real.log n)) (flip X) *
      Real.exp (-(c * guess h (d / n) f ρ (2 * ε₀ * √(n * Real.log n)) (√n * level h n x - ramp n) (flip X)))) l ε (1 / (n : ℝ) ^ A) := by
  have hh : 1 ≤ h := by have := BallsNormal.nonaffine_two hf; omega
  obtain ⟨δ, d0, T⟩ := rows_tilt l A hε
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * (1 / η) ^ h * l := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  filter_upwards [T, damp_small hh x₁ C C0 hε0 (Real.log_pos (show 1 < 1 + δ by linarith)), phi_small hh x₁ hε0 hε1, BallsTilt.size_le,
    BallsTilt.ev_log ((8 * C) ^ 2) 4 (s := 1 / 4) (by norm_num),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ), eventually_ge_atTop 1] with n T hd hp hs hl l1 n1 d d1 d2 G _ ρ hρ hn X₀ h₀ x c hx c0 c2
  simp only [Function.comp] at l1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have L0 : 0 < ε₀ * √(n * Real.log n) := by positivity
  have hB : ∀ t ≤ h, |BallsNormal.res h (d / n) f t| ≤ (1 / η) ^ h := fun t ht => BallsNormal.res_bound hη ((le_div_iff₀ n0).2 d1) ((div_le_iff₀ n0).2 d2) hf ht
  obtain ⟨m, ⟨m0, -⟩, m1, m2⟩ := hp x hx
  have := T G ρ d hρ X₀ h₀ (fun X => c * guess h (d / n) f ρ (2 * ε₀ * √(n * Real.log n)) (√n * level h n x - ramp n) (flip X))
    (fun X => damp h (d / n) f ρ (rate h n x) (ε₀ * √(n * Real.log n)) (flip X)) (fun F hF Y _ Y' hY' => ?_) (fun _ _ => Real.exp_pos _) (fun F hF X _ Y _ o => ?_)
  · unfold tiltBy
    convert this using 3
    · exact mul_comm _ _
    · exact sum_congr rfl fun _ _ => mul_comm _ _
  · obtain ⟨κ, hκ⟩ : ∃ κ, κ = BallsTilt.size n + 1 := ⟨_, rfl⟩
    have kl : (κ : ℝ) ≤ 2 * Real.log n := by rw [hκ]; push_cast; exact hs
    have one : ∀ j, |c * guess h (d / n) f ρ (2 * ε₀ * √(n * Real.log n)) (√n * level h n x - ramp n) (flip Y) -
        c * guess h (d / n) f ρ (2 * ε₀ * √(n * Real.log n)) (√n * level h n x - ramp n) (flip (Y' j))| ≤ (8 * C) * Real.log n ^ 2 * (n : ℝ) ^ (-1 + 1 / 100 : ℝ) := by
      intro j
      rw [← mul_sub, abs_mul, abs_of_nonneg c0]
      have g := guess_near hh (κ := κ) (fun g => by rw [hκ]; exact (hρ g).2) hn hF hB (hY' j).2.1 (j := j) (fun i j' hj' => ((hY' j).2.2.1 i j' hj').symm)
        (s := 2 * ε₀ * √(n * Real.log n)) (a := √n * level h n x - ramp n) (m := m) (by positivity) n1 (by linarith) m1
      have pp := (BallsGumbel.phi_pos m).le
      have pw : (n : ℝ) ^ (h - 1) * (n : ℝ) ^ (-(h : ℝ) + 1 / 2 + 1 / 100) / √n = (n : ℝ) ^ (-1 + 1 / 100 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add n0, ← Real.rpow_sub n0, Nat.cast_sub hh]
        congr 1; push_cast; ring
      calc _ ≤ 2 * ((κ * n ^ (h - 1) : ℕ) * (BallsGumbel.phi m * (2 * (1 / η) ^ h * (l * κ) / √n))) := mul_le_mul c2 g (abs_nonneg _) zero_le_two
        _ = 2 * C * κ ^ 2 * ((n : ℝ) ^ (h - 1) * BallsGumbel.phi m / √n) := by rw [hC]; push_cast; ring
        _ ≤ 2 * C * (2 * Real.log n) ^ 2 * ((n : ℝ) ^ (h - 1) * (n : ℝ) ^ (-(h : ℝ) + 1 / 2 + 1 / 100) / √n) := by gcongr
        _ = _ := by rw [pw]; ring
    calc _ ≤ ∑ _j : Fin n, ((8 * C) * Real.log n ^ 2 * (n : ℝ) ^ (-1 + 1 / 100 : ℝ)) ^ 2 := by
          refine sum_le_sum fun j _ => ?_
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (one j) 2
      _ = ((8 * C) ^ 2 * Real.log n ^ 4) * ((n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (-1 + 1 / 100 : ℝ)) ^ 2) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Real.rpow_one]; ring
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (-1 + 1 / 100 : ℝ)) ^ 2) := by gcongr
      _ = (n : ℝ) ^ (1 / 4 + (1 + (-1 + 1 / 100) * 2) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le, ← Real.rpow_add n0, ← Real.rpow_add n0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le n1' (by linarith)
  · refine (damp_near (Y := flip Y) (c := 2 * (1 / η) ^ h * (l * (BallsTilt.size n + 1 : ℕ))) (by positivity) (rate_nonneg h n x) L0 fun I => ?_).trans ?_
    · exact avg_near (fun g => (hρ g).2) hF hB (off_symm o) I
    · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [← Real.exp_log (show 0 < 1 + δ by linarith), Real.exp_le_exp]
      refine le_trans (le_of_eq ?_) (hd x hx)
      rw [hC]; ring

end BallsRows
