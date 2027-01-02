module

public import Review.BallsWeightsProof.Compare
public import Review.BallsWeightsProof.Missing

@[expose] public section

/-! Theorem 3.1. -/

noncomputable section
namespace BallsWeights
open Finset BallsBalance BallsSigns
open scoped Classical
open BallsRect (A Q card_A card_Q sum_A compatible P)

variable {r n : ℕ}

theorem imbalance_cols (X : Table n) (hX : Half X) {σ τ : Fin n → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hτ : ∀ i, τ i = 1 ∨ τ i = -1)
    (R C : Finset (Fin n)) {m : ℕ} (cR : #R = m) (cC : #C = m)
    (cover : ∀ e ∈ errors X (real σ) (real τ), e.1 ∈ R ∨ e.2 ∈ C) : |∑ j, τ j| ≤ 2 * m := by
  by_cases full : R = univ
  · have : m = n := by rw [← cR, full]; simp
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_)
    · rcases hτ i with e | e <;> rw [e] <;> simp
    · simp; omega
  · obtain ⟨i, hi⟩ : ∃ i, i ∉ R := by
      by_contra c; push Not at c; exact full (eq_univ_iff_forall.mpr c)
    have row : ∑ j, signs X i j = 0 := by
      have h := hX.1 i
      have h' : (2 : ℝ) * #{j | X i j = true} = n := by exact_mod_cast h
      rw [count_real] at h'
      simp only [signs, Matrix.of_apply]
      rw [sum_sub_distrib, ← mul_sum, h']; simp
    have key : |∑ j, real τ j| ≤ 2 * m := by
      have e : ∑ j, real τ j = ∑ j, (real τ j - real σ i * signs X i j) := by
        rw [sum_sub_distrib, ← mul_sum, row, mul_zero, sub_zero]
      rw [e]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ j, (if j ∈ C then (2 : ℝ) else 0) := sum_le_sum fun j _ => by
            have a := real_signs hσ i; have b := real_signs hτ j; have c := signs_sgn X i j
            split_ifs with h
            · rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rw [a, b, c] <;> norm_num
            · have : (i, j) ∉ errors X (real σ) (real τ) := fun he => (cover _ he).elim hi h
              have e : signs X i j = real σ i * real τ j := by
                by_contra c; exact this (mem_filter.mpr ⟨mem_univ _, c⟩)
              rw [e, ← mul_assoc, Sgn.sq a, one_mul, sub_self, abs_zero]
        _ = 2 * m := by rw [sum_ite_mem, univ_inter, sum_const, cC, nsmul_eq_mul]; ring
    unfold real at key
    exact_mod_cast key

theorem errors_swap (X : Table n) (σ τ : Fin n → ℤ) (e : Fin n × Fin n) :
    e ∈ errors (fun i j => X j i) (real τ) (real σ) ↔ e.swap ∈ errors X (real σ) (real τ) := by
  simp only [errors, mem_filter, mem_univ, true_and, signs, Matrix.of_apply, Prod.fst_swap, Prod.snd_swap, mul_comm]

/-- The center with two diagonal blocks. -/
def center (n : ℕ) : Table n := fun i j => decide (i.val < n / 2 ↔ j.val < n / 2)

def side0 (n : ℕ) : Fin n → ℤ := fun i => if i.val < n / 2 then 1 else -1

theorem center_errors (n : ℕ) : errors (center n) (real (side0 n)) (real (fun j => -side0 n j)) = ∅ := by
  refine filter_eq_empty_iff.mpr fun e _ => ?_
  simp only [not_not, signs, Matrix.of_apply, center, real, side0]
  by_cases a : e.1.val < n / 2 <;> by_cases b : e.2.val < n / 2 <;> simp [a, b] <;> norm_num

theorem center_half {n : ℕ} (h : Even n) : Half (center n) := by
  obtain ⟨k, rfl⟩ := h
  have k2 : (k + k) / 2 = k := by omega
  have a : #{i : Fin (k + k) | i.val < k} = k := by
    rw [Fin.card_filter_val_lt]; omega
  have b : #{i : Fin (k + k) | ¬ i.val < k} = k := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (k + k)))) (fun i => i.val < k)
    rw [a, card_univ, Fintype.card_fin] at this; omega
  constructor <;> intro i <;> simp only [center, k2, decide_eq_true_eq] <;> by_cases c : i.val < k <;>
    simp only [c, true_iff, false_iff, iff_true, iff_false] <;> [rw [a]; rw [b]; rw [a]; rw [b]] <;> ring

theorem good_compat (S T : Finset (Fin r → ℕ)) (H : Finset (Fin n × Fin n)) (s : 0 < (#S : ℝ)) (t : 0 < (#T : ℝ)) :
    (#(good S T H) : ℝ) = compatible S T H * ((#S : ℝ) * #T) ^ n := by
  unfold compatible good; rw [mul_pow, div_mul_cancel₀ _ (by positivity)]

theorem K_AQ (r : ℕ) : (#(A r) : ℝ) * #(Q r) = KK r := by rw [card_A, card_Q, KK]; push_cast; ring
theorem K_QA (r : ℕ) : (#(Q r) : ℝ) * #(A r) = KK r := by rw [mul_comm, K_AQ]

/-- Exponential terms against the Gaussian order. -/
theorem tail {x : ℝ} (x0 : 0 < x) (x1 : x < 1) (r : ℕ) : ∃ D y : ℝ, 0 ≤ D ∧ 0 < y ∧ y < 1 ∧ ∀ n : ℕ, 1 ≤ n →
    x ^ n ≤ D * (In (A r) n * In (Q r) n) * y ^ n / n := by
  obtain ⟨c₁, c10, l₁⟩ := (good_A r).lower
  obtain ⟨c₂, c20, l₂⟩ := (good_Q r).lower
  set y := √x with hy
  have y0 : 0 < y := Real.sqrt_pos.mpr x0
  have y1 : y < 1 := by rw [hy, Real.sqrt_lt' one_pos]; simpa using x1
  obtain ⟨D, D0, hD⟩ := poly_bound (r + 1) y0 y1
  refine ⟨D / (c₁ * c₂), y, by positivity, y0, y1, fun n hn => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have I10 : 0 < In (A r) n := lt_of_lt_of_le (by positivity) (l₁ n hn)
  have J2 : c₁ * c₂ ≤ In (A r) n * In (Q r) n * (n : ℝ) ^ r := by
    have h := mul_le_mul (l₁ n hn) (l₂ n hn) (by positivity) I10.le
    have e : c₁ * (√(n : ℝ))⁻¹ ^ r * (c₂ * (√(n : ℝ))⁻¹ ^ r) = c₁ * c₂ / (n : ℝ) ^ r := by
      have : (√(n : ℝ))⁻¹ ^ r * (√(n : ℝ))⁻¹ ^ r = ((n : ℝ) ^ r)⁻¹ := by
        rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt n0.le, inv_pow]
      calc _ = c₁ * c₂ * ((√(n : ℝ))⁻¹ ^ r * (√(n : ℝ))⁻¹ ^ r) := by ring
        _ = _ := by rw [this, div_eq_mul_inv]
    rw [e, div_le_iff₀ (by positivity)] at h; exact h
  have h1 : y ^ n * (n : ℝ) ^ (r + 1) ≤ D := by
    refine le_trans ?_ (hD n); gcongr; linarith
  have J0 : 0 ≤ In (A r) n * In (Q r) n := by
    by_contra c; push Not at c
    have := mul_neg_of_neg_of_pos c (show 0 < (n : ℝ) ^ r by positivity)
    nlinarith [mul_pos c10 c20]
  have e : x ^ n = y ^ n * y ^ n := by rw [← mul_pow, hy, Real.mul_self_sqrt x0.le]
  rw [le_div_iff₀ n0, e, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc y ^ n * y ^ n * n * (c₁ * c₂) ≤ y ^ n * y ^ n * n * (In (A r) n * In (Q r) n * (n : ℝ) ^ r) := by gcongr
    _ = (y ^ n * (n : ℝ) ^ (r + 1)) * (In (A r) n * In (Q r) n) * y ^ n := by ring
    _ ≤ _ := by gcongr

theorem fits_all {S T : Finset (Fin r → ℕ)} {H : Finset (Fin n × Fin n)} {σ τ : Fin n → ℤ} {p : Lists n r}
    (hp : p ∈ fits S T H σ τ) : p.1 ∈ Fintype.piFinset (held ∅ S) ∧ p.2 ∈ Fintype.piFinset (held ∅ T) := by
  have := mem_product.mp (mem_filter.mp hp).1
  rw [Fintype.mem_piFinset, Fintype.mem_piFinset] at this ⊢
  exact ⟨fun i => by simpa [held] using this.1 i, fun i => by simpa [held] using this.2 i⟩

set_option maxHeartbeats 3000000 in
/-- The ball on the scale of the largest one. -/
theorem scale (hr : 1 ≤ r) : ∃ C s : ℝ, 0 ≤ C ∧ 0 < s ∧ s < 1 ∧ ∀ n : ℕ, 1 ≤ n → ∀ X : Table n, Half X →
    ∀ σ τ : Fin n → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) → (∀ i, τ i = 1 ∨ τ i = -1) → Minimizing X (real σ) (real τ) →
    |(#(ball r X) : ℝ) - lead r * (KK r ^ n * (In (A r) n * In (Q r) n)) * P r (errors X (real σ) (real τ))| ≤
      C * (lead r * (KK r ^ n * (In (A r) n * In (Q r) n))) * s ^ matching (errors X (real σ) (real τ)) / n ∧
    P r (errors X (real σ) (real τ)) ≤ s ^ matching (errors X (real σ) (real τ)) := by
  obtain ⟨C₁, c₁, C10, c10, lab⟩ := labels hr
  obtain ⟨C₂, s₂, C20, s20, s21, cmp₂⟩ := compare_one hr (.inl ⟨rfl, rfl⟩ : (A r = A r ∧ Q r = Q r) ∨ (A r = Q r ∧ Q r = A r))
  obtain ⟨C₃, s₃, C30, s30, s31, cmp₃⟩ := compare_one hr (.inr ⟨rfl, rfl⟩ : (Q r = A r ∧ A r = Q r) ∨ (Q r = Q r ∧ A r = A r))
  have a0 : (0 : ℝ) < #(A r) := (good_A r).card_pos
  have q0' : (0 : ℝ) < #(Q r) := (good_Q r).card_pos
  set K : ℕ := #(A r) * #(Q r) with hK
  have KR : (K : ℝ) = KK r := by rw [hK]; push_cast; exact K_AQ r
  have K2 : 2 ≤ K := by
    rw [hK, card_A, card_Q]
    calc 2 ≤ (r + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  have K2' : (2 : ℝ) ≤ K := by exact_mod_cast K2
  set q : ℝ := 1 - 1 / K with hq
  have q0 : 0 < q := by rw [hq, sub_pos, div_lt_one (by linarith)]; linarith
  have q1 : q < 1 := by linarith [show 0 < 1 / (K : ℝ) by positivity]
  obtain ⟨D₁, y₁, D10, y10, y11, t₁⟩ := tail (Real.exp_pos (-c₁)) (by rw [Real.exp_lt_one_iff]; linarith) r
  obtain ⟨D₂, y₂, D20, y20, y21, t₂⟩ := tail q0 q1 r
  have L0 := lead_pos r
  set s := max (max s₂ s₃) (max y₁ y₂) with hs
  have s0 : 0 < s := lt_of_lt_of_le s20 ((le_max_left _ _).trans (le_max_left _ _))
  have s1 : s < 1 := max_lt (max_lt s21 s31) (max_lt y11 y21)
  refine ⟨C₁ * D₁ / lead r + 2 * K * D₂ + C₂ + C₃, s, by positivity, s0, s1, fun n hn X hX σ τ hσ hτ mn => ?_⟩
  set H := errors X (real σ) (real τ)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨M, sub, i1, i2, eq, cover⟩ := largest H
  set m := matching H
  have cR : #(M.image Prod.fst) = m := (card_image_of_injOn i1).trans eq
  have cC : #(M.image Prod.snd) = m := (card_image_of_injOn i2).trans eq
  have mn' : m ≤ n := by rw [← cR]; simpa using card_le_univ (M.image Prod.fst)
  have bτ := imbalance_cols X hX hσ hτ _ _ cR cC cover
  have bσ := imbalance_cols (fun i j => X j i) ⟨hX.2, hX.1⟩ hτ hσ _ _ cC cR
    (fun e he => (cover _ ((errors_swap X σ τ e).mp he)).symm)
  have sqb : ∀ x : ℤ, |x| ≤ 2 * m → (x : ℝ) ^ 2 ≤ 4 * (#M : ℝ) ^ 2 := by
    intro x h
    have h' : |(x : ℝ)| ≤ 2 * m := by exact_mod_cast h
    have := sq_le_sq' (abs_le.mp h').1 (abs_le.mp h').2
    rw [eq]; linarith
  obtain ⟨e2, g2⟩ := cmp₂ n hn σ τ hσ hτ H M sub i1 i2 cover (sqb _ bσ) (sqb _ bτ)
  obtain ⟨e3, g3⟩ := cmp₃ n hn σ τ hσ hτ H M sub i1 i2 cover (sqb _ bσ) (sqb _ bτ)
  rw [K_AQ, eq] at e2 g2; rw [K_QA, eq] at e3 g3
  have o2 := miss (good_A r).zero (good_Q r).zero (H := H) (σ := σ) (τ := τ) ∅ ∅ hK _ Subset.rfl (fun p hp => fits_all hp)
  have o3 := miss (good_Q r).zero (good_A r).zero (H := H) (σ := σ) (τ := τ) ∅ ∅ (hK.trans (mul_comm _ _)) _ Subset.rfl (fun p hp => fits_all hp)
  simp only [card_empty, Nat.sub_zero] at o2 o3
  rw [← mul_pow, K_AQ] at o2; rw [← mul_pow, K_QA] at o3
  have f2 : (#(onto (A r) (Q r) H σ τ) : ℝ) ≤ #(fits (A r) (Q r) H σ τ) := by exact_mod_cast card_filter_le _ _
  have f3 : (#(onto (Q r) (A r) H σ τ) : ℝ) ≤ #(fits (Q r) (A r) H σ τ) := by exact_mod_cast card_filter_le _ _
  obtain ⟨b1, b2⟩ := lab n X σ τ hσ hτ mn
  have K0 : 0 < KK r := by rw [← KR]; linarith
  set Kn := KK r ^ n
  have Kn0 : 0 < Kn := by positivity
  set J := In (A r) n * In (Q r) n with hJ
  rw [mul_comm (In (Q r) n)] at e3; rw [← hJ] at e3
  have J0 : 0 < J := by
    obtain ⟨c, c0, l⟩ := (good_A r).lower
    obtain ⟨c', c0', l'⟩ := (good_Q r).lower
    exact mul_pos (lt_of_lt_of_le (by positivity) (l n hn)) (lt_of_lt_of_le (by positivity) (l' n hn))
  rw [good_compat _ _ _ a0 q0', K_AQ] at e2 g2
  rw [good_compat _ _ _ q0' a0, K_QA] at e3 g3
  have T1 : Real.exp (-(c₁ * n)) ≤ D₁ * J * s ^ m / n := by
    have h := t₁ n hn
    rw [← Real.exp_nat_mul] at h
    have e : (n : ℝ) * -c₁ = -(c₁ * n) := by ring
    rw [e] at h
    refine h.trans ?_
    have : y₁ ^ n ≤ s ^ m := (pow_le_pow_left₀ y10.le ((le_max_left _ _).trans (le_max_right _ _)) n).trans
      (pow_le_pow_of_le_one s0.le s1.le mn')
    gcongr
  have T2 : q ^ n ≤ D₂ * J * s ^ m / n := by
    refine (t₂ n hn).trans ?_
    have : y₂ ^ n ≤ s ^ m := (pow_le_pow_left₀ y20.le ((le_max_right _ _).trans (le_max_right _ _)) n).trans
      (pow_le_pow_of_le_one s0.le s1.le mn')
    gcongr
  have S2 : s₂ ^ m ≤ s ^ m := pow_le_pow_left₀ s20.le ((le_max_left _ _).trans (le_max_left _ _)) m
  have S3 : s₃ ^ m ≤ s ^ m := pow_le_pow_left₀ s30.le ((le_max_right _ _).trans (le_max_left _ _)) m
  constructor
  · set u := s ^ m / n with hu
    have u0 : 0 < u := by positivity
    have E2 : |(#(fits (A r) (Q r) H σ τ) : ℝ) - J * (compatible (A r) (Q r) H * Kn)| ≤ C₂ * (Kn * J) * u := by
      refine e2.trans ?_
      calc _ ≤ C₂ * J * Kn * s ^ m / n := by gcongr
        _ = _ := by rw [hu]; ring
    have E3 : |(#(fits (Q r) (A r) H σ τ) : ℝ) - J * (compatible (Q r) (A r) H * Kn)| ≤ C₃ * (Kn * J) * u := by
      refine e3.trans ?_
      calc _ ≤ C₃ * J * Kn * s ^ m / n := by gcongr
        _ = _ := by rw [hu]; ring
    have O : 2 * (K : ℝ) * (Kn * q ^ n) ≤ 2 * K * D₂ * (Kn * J) * u := by
      calc _ ≤ 2 * (K : ℝ) * (Kn * (D₂ * J * s ^ m / n)) := by gcongr
        _ = _ := by rw [hu]; ring
    have B2 : C₁ * (Kn * Real.exp (-(c₁ * n))) ≤ lead r * (C₁ * D₁ / lead r * (Kn * J) * u) := by
      calc _ ≤ C₁ * (Kn * (D₁ * J * s ^ m / n)) := by gcongr
        _ = _ := by rw [hu]; field_simp
    have a2 := abs_le.mp E2; have a3 := abs_le.mp E3
    set F := ((#(onto (A r) (Q r) H σ τ) : ℝ) + #(onto (Q r) (A r) H σ τ)) / 2
    have mid : |F - Kn * J * P r H| ≤ (2 * K * D₂ + C₂ + C₃) * (Kn * J) * u := by
      have ep : Kn * J * P r H = (J * (compatible (A r) (Q r) H * Kn) + J * (compatible (Q r) (A r) H * Kn)) / 2 := by
        rw [P]; ring
      have w2 : 0 ≤ C₂ * (Kn * J) * u := by positivity
      have w3 : 0 ≤ C₃ * (Kn * J) * u := by positivity
      have w4 : 0 ≤ 2 * K * D₂ * (Kn * J) * u := by positivity
      rw [ep, abs_le]; constructor <;> simp only [F] <;> linarith
    have m' := mul_le_mul_of_nonneg_left mid L0.le
    rw [← abs_of_pos L0, ← abs_mul, abs_of_pos L0] at m'
    have m'' := abs_le.mp m'
    have w : 0 ≤ lead r * (C₁ * D₁ / lead r * (Kn * J) * u) := by positivity
    have goal : (C₁ * D₁ / lead r + 2 * K * D₂ + C₂ + C₃) * (lead r * (Kn * J)) * s ^ m / n =
        lead r * (C₁ * D₁ / lead r * (Kn * J) * u) + lead r * ((2 * K * D₂ + C₂ + C₃) * (Kn * J) * u) := by rw [hu]; ring
    rw [goal, abs_le]
    constructor <;> linarith
  · have c2 : compatible (A r) (Q r) H ≤ s₂ ^ m * s₂ ^ m := le_of_mul_le_mul_right (by rw [mul_comm Kn] at g2; exact g2) Kn0
    have c3 : compatible (Q r) (A r) H ≤ s₃ ^ m * s₃ ^ m := le_of_mul_le_mul_right (by rw [mul_comm Kn] at g3; exact g3) Kn0
    have d2 : s₂ ^ m * s₂ ^ m ≤ s ^ m := (mul_le_of_le_one_right (by positivity) (pow_le_one₀ s20.le s21.le)).trans S2
    have d3 : s₃ ^ m * s₃ ^ m ≤ s ^ m := (mul_le_of_le_one_right (by positivity) (pow_le_one₀ s30.le s31.le)).trans S3
    rw [P]; linarith

end BallsWeights
