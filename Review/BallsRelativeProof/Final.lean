module

public import Review.BallsRelativeProof.One

@[expose] public section

/-! The relative estimate for the ball sizes. -/

noncomputable section
namespace BallsRelative
open Finset BallsWeights BallsBalance BallsLeaders
open BallsSigns (Table Minimizing errors)
open scoped Classical
open BallsRect (A Q card_A card_Q sum_A compatible P)

variable {r n : ℕ}

theorem KK_gt (hr : 1 ≤ r) : 1 < KK r := by
  unfold KK
  have h1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith

/-- Exponential terms stay small against K^(-m) when m is a small multiple of n. -/
theorem tail_rel (hr : 1 ≤ r) {x : ℝ} (x0 : 0 < x) (x1 : x < 1) : ∃ D δ : ℝ, 0 ≤ D ∧ 0 < δ ∧ ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ,
    (m : ℝ) ≤ δ * n → x ^ n * KK r ^ m ≤ D * (In (A r) n * In (Q r) n) / n := by
  have y0 : 0 < √x := Real.sqrt_pos.mpr x0
  have y1 : √x < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using x1
  obtain ⟨D, y, D0, yy0, yy1, h⟩ := tail y0 y1 r
  have K1 := KK_gt hr
  have lK := Real.log_pos K1
  have ly := Real.log_neg y0 y1
  refine ⟨D, -Real.log √x / Real.log (KK r), D0, div_pos (by linarith) lK, fun n hn m hm => ?_⟩
  have e : x ^ n = √x ^ n * √x ^ n := by rw [← mul_pow, Real.mul_self_sqrt x0.le]
  have one : √x ^ n * KK r ^ m ≤ 1 := by
    have a : √x ^ n = Real.exp (n * Real.log √x) := by rw [Real.exp_nat_mul, Real.exp_log y0]
    have b : KK r ^ m = Real.exp (m * Real.log (KK r)) := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [a, b, ← Real.exp_add, Real.exp_le_one_iff]
    rw [div_mul_eq_mul_div, le_div_iff₀ lK] at hm
    linarith
  have J0 : 0 ≤ In (A r) n * In (Q r) n := by
    obtain ⟨c, c0, l⟩ := (good_A r).lower
    obtain ⟨c', c0', l'⟩ := (good_Q r).lower
    exact (mul_pos (lt_of_lt_of_le (by positivity) (l n hn)) (lt_of_lt_of_le (by positivity) (l' n hn))).le
  calc _ = √x ^ n * (√x ^ n * KK r ^ m) := by rw [e]; ring
    _ ≤ √x ^ n * 1 := by gcongr
    _ ≤ D * (In (A r) n * In (Q r) n) * y ^ n / n := by rw [mul_one]; exact h n hn
    _ ≤ D * (In (A r) n * In (Q r) n) * 1 / n := by gcongr; exact pow_le_one₀ yy0.le yy1.le
    _ = _ := by rw [mul_one]

theorem good_low (S T : Finset (Fin r → ℕ)) (zS : 0 ∈ S) (zT : 0 ∈ T) (H : Finset (Fin n × Fin n)) (h : (#S : ℝ) * #T = KK r) :
    KK r ^ n ≤ #(good S T H) * KK r ^ matching H := by
  obtain ⟨M, sub, i1, i2, eq, cover⟩ := largest H
  have a := good_many zS zT cover
  rw [card_image_of_injOn i1, card_image_of_injOn i2, eq, ← mul_pow, h] at a
  have le : matching H ≤ n := by rw [← eq, ← card_image_of_injOn i1]; simpa using card_le_univ (M.image Prod.fst)
  have K0 : 0 ≤ KK r := by unfold KK; positivity
  calc KK r ^ n = KK r ^ (n - matching H) * KK r ^ matching H := by rw [← pow_add, Nat.sub_add_cancel le]
    _ ≤ _ := by gcongr

/-- P(H) ≥ K^(-m). -/
theorem P_low (hr : 1 ≤ r) (H : Finset (Fin n × Fin n)) : 1 ≤ P r H * KK r ^ matching H := by
  have a0 : (0 : ℝ) < #(A r) := (good_A r).card_pos
  have q0 : (0 : ℝ) < #(Q r) := (good_Q r).card_pos
  have K0 : 0 < KK r := by linarith [KK_gt hr]
  have h1 := good_low (A r) (Q r) (good_A r).zero (good_Q r).zero H (K_AQ r)
  have h2 := good_low (Q r) (A r) (good_Q r).zero (good_A r).zero H (K_QA r)
  rw [good_compat _ _ _ a0 q0, K_AQ, mul_right_comm] at h1
  rw [good_compat _ _ _ q0 a0, K_QA, mul_right_comm] at h2
  have Kn : 0 < KK r ^ n := by positivity
  have g1 : 1 ≤ compatible (A r) (Q r) H * KK r ^ matching H := le_of_mul_le_mul_right (by rw [one_mul]; exact h1) Kn
  have g2 : 1 ≤ compatible (Q r) (A r) H * KK r ^ matching H := le_of_mul_le_mul_right (by rw [one_mul]; exact h2) Kn
  unfold P; linarith

set_option maxHeartbeats 3000000 in
theorem on_scale (hr : 1 ≤ r) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ n : ℕ, 1 ≤ n → ∀ X : Table n, Half X →
    ∀ σ τ : Fin n → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) → (∀ i, τ i = 1 ∨ τ i = -1) → Minimizing X (real σ) (real τ) →
    1 ≤ matching (errors X (real σ) (real τ)) → (matching (errors X (real σ) (real τ)) : ℝ) ≤ δ * n →
    |(#(ball r X) : ℝ) - lead r * (KK r ^ n * (In (A r) n * In (Q r) n)) * P r (errors X (real σ) (real τ))| ≤
      C * (lead r * (KK r ^ n * (In (A r) n * In (Q r) n)) * P r (errors X (real σ) (real τ))) *
        ((matching (errors X (real σ) (real τ)) : ℝ) ^ 2 / n) := by
  obtain ⟨C₁, c₁, C10, c10, lab⟩ := labels hr
  obtain ⟨C₂, δ₂, C20, d2, cmp₂⟩ := relative_one hr (.inl ⟨rfl, rfl⟩ : (A r = A r ∧ Q r = Q r) ∨ (A r = Q r ∧ Q r = A r))
  obtain ⟨C₃, δ₃, C30, d3, cmp₃⟩ := relative_one hr (.inr ⟨rfl, rfl⟩ : (Q r = A r ∧ A r = Q r) ∨ (Q r = Q r ∧ A r = A r))
  have a0 : (0 : ℝ) < #(A r) := (good_A r).card_pos
  have q0' : (0 : ℝ) < #(Q r) := (good_Q r).card_pos
  set K : ℕ := #(A r) * #(Q r) with hK
  have KR : (K : ℝ) = KK r := by rw [hK]; push_cast; exact K_AQ r
  have K1 := KK_gt hr
  set q : ℝ := 1 - 1 / K with hq
  have q0 : 0 < q := by rw [hq, sub_pos, div_lt_one (by linarith)]; linarith
  have q1 : q < 1 := by
    have : 0 < 1 / (K : ℝ) := by rw [KR]; positivity
    linarith
  obtain ⟨D₁, δ₁, D10, d1, t₁⟩ := tail_rel hr (Real.exp_pos (-c₁)) (by rw [Real.exp_lt_one_iff]; linarith)
  obtain ⟨D₂, δ₄, D20, d4, t₂⟩ := tail_rel hr q0 q1
  have L0 := lead_pos r
  refine ⟨C₁ * D₁ / lead r + 2 * K * D₂ + C₂ + C₃, min (min δ₁ δ₂) (min δ₃ δ₄), by positivity, by
    simp only [lt_min_iff]; exact ⟨⟨d1, d2⟩, d3, d4⟩, fun n hn X hX σ τ hσ hτ mn mpos mδ => ?_⟩
  set H := errors X (real σ) (real τ)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m1 : (matching H : ℝ) ≤ δ₁ * n := mδ.trans (by gcongr; exact (min_le_left _ _).trans (min_le_left _ _))
  have m2 : (matching H : ℝ) ≤ δ₂ * n := mδ.trans (by gcongr; exact (min_le_left _ _).trans (min_le_right _ _))
  have m3 : (matching H : ℝ) ≤ δ₃ * n := mδ.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have m4 : (matching H : ℝ) ≤ δ₄ * n := mδ.trans (by gcongr; exact (min_le_right _ _).trans (min_le_right _ _))
  have pl := P_low hr H
  obtain ⟨M, sub, i1, i2, eq, cover⟩ := largest H
  set m := matching H
  have cR : #(M.image Prod.fst) = m := (card_image_of_injOn i1).trans eq
  have cC : #(M.image Prod.snd) = m := (card_image_of_injOn i2).trans eq
  have bτ := imbalance_cols X hX hσ hτ _ _ cR cC cover
  have bσ := imbalance_cols (fun i j => X j i) ⟨hX.2, hX.1⟩ hτ hσ _ _ cC cR
    (fun e he => (cover _ ((errors_swap X σ τ e).mp he)).symm)
  have sqb : ∀ x : ℤ, |x| ≤ 2 * m → (x : ℝ) ^ 2 ≤ 4 * (#M : ℝ) ^ 2 := by
    intro x h
    have h' : |(x : ℝ)| ≤ 2 * m := by exact_mod_cast h
    have := sq_le_sq' (abs_le.mp h').1 (abs_le.mp h').2
    rw [eq]; linarith
  have e2 := cmp₂ n hn σ τ hσ hτ H M sub i1 i2 cover (sqb _ bσ) (sqb _ bτ) (by rw [eq]; exact mpos) (by rw [eq]; exact m2)
  have e3 := cmp₃ n hn σ τ hσ hτ H M sub i1 i2 cover (sqb _ bσ) (sqb _ bτ) (by rw [eq]; exact mpos) (by rw [eq]; exact m3)
  rw [eq, good_compat _ _ _ a0 q0', K_AQ] at e2
  rw [eq, good_compat _ _ _ q0' a0, K_QA] at e3
  have o2 := miss (good_A r).zero (good_Q r).zero (H := H) (σ := σ) (τ := τ) ∅ ∅ hK _ Subset.rfl (fun p hp => fits_all hp)
  have o3 := miss (good_Q r).zero (good_A r).zero (H := H) (σ := σ) (τ := τ) ∅ ∅ (hK.trans (mul_comm _ _)) _ Subset.rfl (fun p hp => fits_all hp)
  simp only [card_empty, Nat.sub_zero] at o2 o3
  rw [← mul_pow, K_AQ] at o2; rw [← mul_pow, K_QA] at o3
  have f2 : (#(onto (A r) (Q r) H σ τ) : ℝ) ≤ #(fits (A r) (Q r) H σ τ) := by exact_mod_cast card_filter_le _ _
  have f3 : (#(onto (Q r) (A r) H σ τ) : ℝ) ≤ #(fits (Q r) (A r) H σ τ) := by exact_mod_cast card_filter_le _ _
  obtain ⟨b1, b2⟩ := lab n X σ τ hσ hτ mn
  have K0 : 0 < KK r := by linarith
  have t1 := t₁ n hn m m1
  have t2 := t₂ n hn m m4
  rw [mul_comm (In (Q r) n)] at e3
  have J0 : 0 < In (A r) n * In (Q r) n := by
    obtain ⟨c, c0, l⟩ := (good_A r).lower
    obtain ⟨c', c0', l'⟩ := (good_Q r).lower
    exact mul_pos (lt_of_lt_of_le (by positivity) (l n hn)) (lt_of_lt_of_le (by positivity) (l' n hn))
  set J := In (A r) n * In (Q r) n with hJ
  set Kn := KK r ^ n
  have Kn0 : 0 < Kn := by positivity
  set p := P r H with hp
  have p0 : 0 < p := by
    by_contra hc; push Not at hc
    have : p * KK r ^ m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
    linarith
  set W := (m : ℝ) ^ 2 / n with hW
  have mr : (1 : ℝ) ≤ m := by exact_mod_cast mpos
  have W1 : 1 / (n : ℝ) ≤ W := by rw [hW]; gcongr; exact one_le_pow₀ mr
  have W0 : 0 < W := lt_of_lt_of_le (by positivity) W1
  have small : ∀ x D : ℝ, 0 ≤ D → 0 ≤ x → x * KK r ^ m ≤ D * J / n → x ≤ D * J * p * W := fun x D D0 x0 h => by
    calc x ≤ x * (p * KK r ^ m) := le_mul_of_one_le_right x0 pl
      _ = p * (x * KK r ^ m) := by ring
      _ ≤ p * (D * J / n) := by gcongr
      _ = D * J * p * (1 / n) := by ring
      _ ≤ _ := by gcongr
  have ee : Real.exp (-c₁) ^ n = Real.exp (-(c₁ * n)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [ee] at t1
  have T1 := small _ _ D10 (Real.exp_pos _).le t1
  have T2 := small _ _ D20 (by positivity) t2
  have cA : 0 ≤ compatible (A r) (Q r) H := by unfold BallsRect.compatible; positivity
  have cQ : 0 ≤ compatible (Q r) (A r) H := by unfold BallsRect.compatible; positivity
  have pe : p = (compatible (A r) (Q r) H + compatible (Q r) (A r) H) / 2 := rfl
  set F := (#(fits (A r) (Q r) H σ τ) : ℝ)
  set F' := (#(fits (Q r) (A r) H σ τ) : ℝ)
  set O := (#(onto (A r) (Q r) H σ τ) : ℝ)
  set O' := (#(onto (Q r) (A r) H σ τ) : ℝ)
  set x := compatible (A r) (Q r) H
  set x' := compatible (Q r) (A r) H
  have E2 : |F - J * (x * Kn)| ≤ C₂ * (Kn * J * (2 * p)) * W := e2.trans (by
    calc _ = C₂ * (Kn * J * x) * W := by ring
      _ ≤ _ := by gcongr; linarith)
  have E3 : |F' - J * (x' * Kn)| ≤ C₃ * (Kn * J * (2 * p)) * W := e3.trans (by
    calc _ = C₃ * (Kn * J * x') * W := by ring
      _ ≤ _ := by gcongr; linarith)
  have O1 : 2 * (K : ℝ) * (Kn * q ^ n) ≤ 2 * K * D₂ * (Kn * J * p) * W := by
    calc _ ≤ 2 * (K : ℝ) * (Kn * (D₂ * J * p * W)) := by gcongr
      _ = _ := by ring
  have B2 : C₁ * (Kn * Real.exp (-(c₁ * n))) ≤ lead r * (C₁ * D₁ / lead r * (Kn * J * p) * W) := by
    calc _ ≤ C₁ * (Kn * (D₁ * J * p * W)) := by gcongr
      _ = _ := by field_simp
  have a2 := abs_le.mp E2; have a3 := abs_le.mp E3
  have mid : |(O + O') / 2 - Kn * J * p| ≤ (2 * K * D₂ + C₂ + C₃) * (Kn * J * p) * W := by
    have w4 : 0 ≤ 2 * K * D₂ * (Kn * J * p) * W := by positivity
    rw [pe] at *
    rw [abs_le]; constructor <;> linarith
  have m' := mul_le_mul_of_nonneg_left mid L0.le
  rw [← abs_of_pos L0, ← abs_mul, abs_of_pos L0] at m'
  have m'' := abs_le.mp m'
  have w : 0 ≤ lead r * (C₁ * D₁ / lead r * (Kn * J * p) * W) := by positivity
  have goal : (C₁ * D₁ / lead r + 2 * K * D₂ + C₂ + C₃) * (lead r * (Kn * J) * p) * W =
      lead r * (C₁ * D₁ / lead r * (Kn * J * p) * W) + lead r * ((2 * K * D₂ + C₂ + C₃) * (Kn * J * p) * W) := by ring
  rw [goal, abs_le]
  constructor <;> linarith

/-- The relative form of (4). -/
theorem relative (hr : 1 ≤ r) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ n : ℕ, 1 ≤ n → Even n → ∀ X : Table n, Half X →
    ∀ σ τ : Fin n → ℝ, Minimizing X σ τ → (matching (errors X σ τ) : ℝ) ≤ δ * n →
    |(#(ball r X) : ℝ) / #(ball r (center n)) - P r (errors X σ τ)| ≤
      C * ((matching (errors X σ τ) : ℝ) ^ 2 / n) * P r (errors X σ τ) := by
  obtain ⟨C, δ, C0, d0, h⟩ := on_scale hr
  obtain ⟨C', h'⟩ := center_size hr
  refine ⟨2 * (C + |C'|), min δ (1 / (2 * (|C'| + 1))), by positivity, lt_min d0 (by positivity), fun n hn ev X hX σ τ mn mδ => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have B0 : (0 : ℝ) < #(ball r (center n)) := by exact_mod_cast ball_pos (r := r) _
  rcases Nat.eq_zero_or_pos (matching (errors X σ τ)) with z | mpos
  · obtain ⟨s, rfl⟩ := to_bits mn.1
    obtain ⟨t, rfl⟩ := to_bits mn.2.1
    obtain ⟨M, -, -, -, eq, cover⟩ := largest (errors X (rs s) (rs t))
    have M0 : M = ∅ := card_eq_zero.mp (eq.trans z)
    have E : errors X (rs s) (rs t) = ∅ := eq_empty_of_forall_notMem fun e he => by
      have := cover e he; simp [M0] at this
    obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp ev
    obtain ⟨e, f, g⟩ := BallsConc.no_errs hX (by rw [← rs_errors]; exact E)
    have : #(ball r X) = #(ball r (center (2 * k))) := ball_same ⟨e, f, fun i j => by rw [center_blocks]; exact g i j⟩
    rw [this, E, P_empty, div_self B0.ne', matching_empty]; simp
  obtain ⟨σ, hσ, rfl⟩ := to_int mn.1
  obtain ⟨τ, hτ, rfl⟩ := to_int mn.2.1
  set H := errors X (real σ) (real τ)
  have a := h n hn X hX σ τ hσ hτ mn mpos (mδ.trans (by gcongr; exact min_le_left _ _))
  have pl := P_low hr H
  have K1 := KK_gt hr
  have m2 : (matching H : ℝ) ≤ 1 / (2 * (|C'| + 1)) * n := mδ.trans (by gcongr; exact min_le_right _ _)
  have mr : (1 : ℝ) ≤ matching H := by exact_mod_cast mpos
  set m := matching H
  set p := P r H
  have p0 : 0 < p := by
    by_contra hc; push Not at hc
    have : p * KK r ^ m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg (by linarith) _)
    linarith
  set W := (m : ℝ) ^ 2 / n with hW
  have W1 : 1 / (n : ℝ) ≤ W := by rw [hW]; gcongr; exact one_le_pow₀ mr
  have nb : 2 * (|C'| + 1) ≤ n := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at m2
    nlinarith [abs_nonneg C']
  have L0 := lead_pos r
  have G0 : 0 < lead r * (KK r ^ n * (In (A r) n * In (Q r) n)) := by
    obtain ⟨c, c0, l⟩ := (good_A r).lower
    obtain ⟨c', c0', l'⟩ := (good_Q r).lower
    have x1 : 0 < In (A r) n := lt_of_lt_of_le (by positivity) (l n hn)
    have x2 : 0 < In (Q r) n := lt_of_lt_of_le (by positivity) (l' n hn)
    have : 0 < KK r := by linarith
    positivity
  have b := h' n hn ev
  set G := lead r * (KK r ^ n * (In (A r) n * In (Q r) n))
  set b0 := (#(ball r (center n)) : ℝ)
  have b' : |b0 - G| ≤ |C'| / n * G := by
    have e : b0 - G = (b0 / G - 1) * G := by field_simp
    rw [e, abs_mul, abs_of_pos G0]
    exact mul_le_mul_of_nonneg_right (b.trans (by gcongr; exact le_abs_self _)) G0.le
  have half : G ≤ 2 * b0 := by
    have : |C'| / n ≤ 1 / 2 := by rw [div_le_iff₀ n0]; linarith
    have x1 : |C'| / n * G ≤ 1 / 2 * G := by gcongr
    have := (abs_le.mp b').1
    linarith
  have key : |(#(ball r X) : ℝ) - p * b0| ≤ (C + |C'|) * W * p * G := by
    have s : (#(ball r X) : ℝ) - p * b0 = ((#(ball r X) : ℝ) - G * p) - p * (b0 - G) := by ring
    rw [s]
    calc _ ≤ |(#(ball r X) : ℝ) - G * p| + |p * (b0 - G)| := abs_sub _ _
      _ ≤ C * (G * p) * W + p * (|C'| / n * G) := by
          rw [abs_mul, abs_of_pos p0]; gcongr
      _ = C * (G * p) * W + p * (|C'| * (1 / n) * G) := by ring
      _ ≤ C * (G * p) * W + p * (|C'| * W * G) := by gcongr
      _ = _ := by ring
  have W0 : 0 < W := lt_of_lt_of_le (by positivity) W1
  have e : (#(ball r X) : ℝ) / b0 - p = ((#(ball r X) : ℝ) - p * b0) / b0 := by field_simp
  rw [e, abs_div, abs_of_pos B0, div_le_iff₀ B0]
  refine key.trans ?_
  calc _ ≤ (C + |C'|) * W * p * (2 * b0) := by gcongr
    _ = _ := by ring

end BallsRelative
