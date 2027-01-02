module

public import Review.DiagonalLogProof.Signed
public import Review.DiagonalRankProof.Rank

@[expose] public section

/-! # Proposition 4.2, the lower half of Theorem 1.1 and Corollary 4.3 -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalLog
open Finset
open DiagonalExpansion hiding R W B D
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (HansonWrightStatement)
open scoped Classical Matrix.Norms.L2Operator Nat

variable {m n d e : ℕ}

theorem Dl_nonneg (hm : 2 ≤ m) (hn : 1 ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) (h : Regular d e H) : 0 ≤ Dl d H := by
  rw [Dl, intersections hm hn hd H h]
  positivity

set_option maxHeartbeats 1000000 in
/-- (lbdet). -/
theorem lbdet {η : ℝ} (hη : 0 < η) (hw : HansonWrightStatement) : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ H : Fin m → Fin n → Bool, Regular d e H →
      0 < R d H ∧ 0 < mean m n d e (fun _ => True) (R d) ∧
      -(v m n d ^ 2 / (4 * n)) + (1 / 4 - C / n) * Dl d H - C * (m / n ^ 3) ≤ Real.log (R d H / mean m n d e (fun _ => True) (R d)) := by
  obtain ⟨B, c', B0, c0', hb⟩ := base hη hw
  obtain ⟨c, c0, hc⟩ := near_table hη
  set A := 1 / η with hA
  have A0 : 0 < A := by positivity
  set E := A + A * (2 + 4 * A) + (A ^ 2 + A ^ 2) / 4 + B with hE
  have E0 : 0 < E := by positivity
  -- the threshold
  set w := min (1 / 2) ((c / Real.exp (A ^ 2 + E)) ^ 2 / 2) with hw'
  have w0 : 0 < w := lt_min (by norm_num) (by positivity)
  have w1 : w ≤ 1 / 2 := min_le_left _ _
  have w2 : Real.sqrt (2 * w) ≤ c / Real.exp (A ^ 2 + E) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : w ≤ (c / Real.exp (A ^ 2 + E)) ^ 2 / 2 := min_le_right _ _
    linarith
  set ρ := Real.sqrt (1 - w) with hρ
  have ρ2 : ρ ^ 2 = 1 - w := Real.sq_sqrt (by linarith)
  have ρ1 : ρ < 1 := by rw [hρ, Real.sqrt_lt' one_pos]; linarith
  obtain ⟨D, D0, hD⟩ := det_form hη ρ1
  set K := |Real.log (c / Real.sqrt 2)| + E + A ^ 2 with hK
  have K0 : 0 < K := by positivity
  refine ⟨D + B + 2 * A ^ 2 * (1 + D) + K * (1 / w) ^ 3, by positivity, ?_⟩
  intro m n d e hm hmn h1 h2 H h
  have hn := hm.trans hmn
  have hd := pos_d hη h1
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm2 := two_rows hη hm hn h1 h2 H h
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have m1 : (0 : ℝ) < m - 1 := by linarith
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  obtain ⟨b1, -, -, -, -, b6⟩ := hb m n d e hm hmn h1 h2 ⟨H, h⟩
  have M0 : 0 < mean m n d e (fun _ => True) (R d) := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (lt_of_lt_of_le c0' b1)
  obtain ⟨g, nt⟩ := hc m n d e hn hmn h1 h2 H h
  have R0 : 0 < R d H := lt_of_lt_of_le (div_pos c0 (Real.sqrt_pos.mpr g)) nt
  refine ⟨R0, M0, ?_⟩
  obtain ⟨v0, v1, v2⟩ := v_bounds (m := m) hη hn hmn h1 h2
  have Δ0 := Dl_nonneg hm2 hn hd H h
  have τ2 : tau d H 2 ≤ A ^ 2 := (tau_sq hn hd H h).trans (by gcongr)
  have Δe : Dl d H = tau d H 2 - v m n d ^ 2 / (m - 1) := rfl
  have vv : 0 ≤ v m n d ^ 2 / (m - 1) := by positivity
  have Δ1 : Dl d H ≤ A ^ 2 := by rw [Δe]; linarith
  have g3 : 0 ≤ (m : ℝ) / n ^ 3 := by positivity
  have vn : v m n d ^ 2 / (m - 1) / n ≤ 2 * A ^ 2 * (m / n ^ 3) := by
    have : v m n d ^ 2 ≤ (A * (m / n)) ^ 2 := by gcongr
    calc v m n d ^ 2 / (m - 1) / n ≤ (A * (m / n)) ^ 2 / (m - 1) / n := by gcongr
      _ = A ^ 2 * (m / n ^ 3) * (m / (m - 1)) := by field_simp
      _ ≤ A ^ 2 * (m / n ^ 3) * 2 := by gcongr; rw [div_le_iff₀ m1]; linarith
      _ = _ := by ring
  set C := D + B + 2 * A ^ 2 * (1 + D) + K * (1 / w) ^ 3 with hC
  have Kw : 0 < K * (1 / w) ^ 3 := by positivity
  have CD : D ≤ C := by rw [hC]; have : 0 < 2 * A ^ 2 * (1 + D) := by positivity
                        linarith
  have CK : K * (1 / w) ^ 3 ≤ C := by rw [hC]; have : 0 < 2 * A ^ 2 * (1 + D) := by positivity
                                      linarith
  have C0 : 0 < C := by linarith
  rw [Real.log_div R0.ne' M0.ne']
  have lu := (abs_le.mp b6).2
  have CΔ : D / n * Dl d H ≤ C / n * Dl d H := by gcongr
  rcases le_or_gt ‖T d H‖ ρ with hT | hT
  · obtain ⟨-, f⟩ := hD m n d e hm hmn h1 h2 H h hT
    have f1 := (abs_le.mp f).1
    have lg : v m n d / 2 + tau d H 2 / 4 ≤ Real.log (Gt d H) := by
      have := (logG (Real.sqrt_pos.mpr (by linarith)) ρ1 hmn hn hd H h hT).2.1; linarith
    have ex : bb m n d = v m n d / 2 - v m n d * (2 + al n d + 3 * v m n d) / (12 * n) := rfl
    have k1 : D * (tau d H 2 / n) ≤ D / n * Dl d H + D * (2 * A ^ 2 * (m / n ^ 3)) := by
      have : D * (tau d H 2 / n) = D / n * Dl d H + D * (v m n d ^ 2 / (m - 1) / n) := by rw [Δe]; ring
      rw [this]; gcongr
    have k2 : C * (m / n ^ 3) ≥ (D + B + 2 * A ^ 2 * (1 + D)) * (m / n ^ 3) := by gcongr; rw [hC]; linarith
    have k3 : v m n d ^ 2 / (4 * n) = v m n d ^ 2 / n / 4 := by ring
    have k4 : 0 ≤ A ^ 2 * (m / n ^ 3) := by positivity
    rw [k3, sub_mul]
    nlinarith
  · have bu := bb_abs (m := m) hη hn hmn h1 h2
    have v2n : v m n d ^ 2 / n ≤ A ^ 2 := (div_le_self (by positivity) n1).trans (by gcongr)
    have v2m : v m n d ^ 2 / (m - 1) ≤ A ^ 2 := (div_le_self (by positivity) (by linarith)).trans (by gcongr)
    have mn3 : (m : ℝ) / n ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (n : ℝ) ≤ n ^ 3 := le_self_pow₀ n1 (by norm_num)
      linarith
    have lm : Real.log (mean m n d e (fun _ => True) (R d)) ≤ E := by
      have := (abs_le.mp bu).2
      have : B * (m / n ^ 3) ≤ B := mul_le_of_le_one_right B0.le mn3
      rw [hE]; linarith
    have rh : -(v m n d ^ 2 / (4 * n)) + (1 / 4 - C / n) * Dl d H - C * (m / n ^ 3) ≤ A ^ 2 - C * (m / n ^ 3) := by
      have a1 : 0 ≤ v m n d ^ 2 / (4 * n) := by positivity
      have a2 : 0 ≤ C / n * Dl d H := by positivity
      rw [sub_mul]; linarith [sq_nonneg A]
    refine rh.trans ?_
    rcases le_or_gt (1 / w) n with hN | hN
    · have wn : 1 / (n : ℝ) ≤ w := by rw [div_le_iff₀ n0]; rw [div_le_iff₀ w0] at hN; linarith
      have hT2 : 1 - w ≤ ‖Tp d H‖ ^ 2 := by
        rw [norm_pad hmn, ← ρ2]; have := Real.sqrt_nonneg (1 - w); gcongr
      have s1 : Real.sqrt (1 - ‖Tp d H‖ ^ 2 + 1 / n) ≤ c / Real.exp (A ^ 2 + E) := (Real.sqrt_le_sqrt (by linarith)).trans w2
      have s2 : Real.exp (A ^ 2 + E) ≤ R d H := by
        refine le_trans ?_ nt
        rw [le_div_iff₀ (Real.sqrt_pos.mpr g)]
        rw [le_div_iff₀ (Real.exp_pos _)] at s1; linarith
      have s3 := (Real.le_log_iff_exp_le R0).mpr s2
      have : 0 ≤ C * (m / n ^ 3) := by positivity
      linarith
    · have s1 : c / Real.sqrt 2 ≤ R d H := by
        refine le_trans ?_ nt
        have : 1 - ‖Tp d H‖ ^ 2 + 1 / n ≤ 2 := by
          have : (1 : ℝ) / n ≤ 1 := by rw [div_le_one (by linarith)]; exact n1
          nlinarith [sq_nonneg ‖Tp d H‖]
        have g' := Real.sqrt_pos.mpr g
        gcongr
      have s2 := Real.log_le_log (by positivity) s1
      have s3 : K ≤ C * (m / n ^ 3) := by
        have : 1 ≤ (1 / w) ^ 3 * (m / n ^ 3) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
          calc (n : ℝ) ^ 3 ≤ (1 / w) ^ 3 * 1 := by rw [mul_one]; gcongr
            _ ≤ _ := by gcongr; linarith
        calc K = K * 1 := by ring
          _ ≤ K * ((1 / w) ^ 3 * (m / n ^ 3)) := by gcongr
          _ = K * (1 / w) ^ 3 * (m / n ^ 3) := by ring
          _ ≤ _ := by gcongr
      have := neg_abs_le (Real.log (c / Real.sqrt 2))
      rw [hK] at s3; linarith

theorem mean_ratio {F : (Fin m → Fin n → Bool) → Prop} (f0 : (0 : ℝ) < #(fam m n d e F)) {E g : ℝ} (E0 : 0 < E)
    (h : ∀ H, Regular d e H → F H → g ≤ R d H / E) : g ≤ mean m n d e F (R d) / E := by
  rw [le_div_iff₀ E0]
  exact le_mean f0 fun H hH hF => by have := h H hH hF; rwa [le_div_iff₀ E0] at this

/-- (floor), in terms of R. -/
theorem floor {η : ℝ} (hη : 0 < η) (hw : HansonWrightStatement) : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ F : (Fin m → Fin n → Bool) → Prop, (∃ H, Regular d e H ∧ F H) →
      1 - v m n d ^ 2 / (4 * n) - C * (m / n ^ 3) ≤ mean m n d e F (R d) / mean m n d e (fun _ => True) (R d) := by
  obtain ⟨C, C0, h⟩ := lbdet hη hw
  set A := 1 / η with hA
  have A0 : 0 < A := by positivity
  refine ⟨C + C * A ^ 2 * (4 * C) ^ 2, by positivity, ?_⟩
  intro m n d e hm hmn h1 h2 F ⟨H0, hH0⟩
  have hn := hm.trans hmn
  have hd := pos_d hη h1
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have f0 : (0 : ℝ) < #(fam m n d e F) := by exact_mod_cast card_pos.mpr ⟨H0, mem_fam.mpr hH0⟩
  refine mean_ratio f0 (h m n d e hm hmn h1 h2 H0 hH0.1).2.1 fun H hH _ => ?_
  obtain ⟨R0, M0, l⟩ := h m n d e hm hmn h1 h2 H hH
  have Δ0 := Dl_nonneg (two_rows hη hm hn h1 h2 H hH) hn hd H hH
  have m1' : (0 : ℝ) ≤ v m n d ^ 2 / (m - 1) := by
    have : (0 : ℝ) ≤ m - 1 := by linarith
    positivity
  have Δ1 : Dl d H ≤ A ^ 2 := by
    obtain ⟨v0, v1, v2⟩ := v_bounds (m := m) hη hn hmn h1 h2
    have τ2 : tau d H 2 ≤ A ^ 2 := (tau_sq hn hd H hH).trans (by gcongr)
    rw [Dl]; linarith
  have k : -(C * A ^ 2 * (4 * C) ^ 2 * (m / n ^ 3)) ≤ (1 / 4 - C / n) * Dl d H := by
    have g : 0 ≤ C * A ^ 2 * (4 * C) ^ 2 * (m / n ^ 3) := by positivity
    rcases le_or_gt (4 * C) n with hN | hN
    · have : 0 ≤ 1 / 4 - C / n := by rw [sub_nonneg, div_le_div_iff₀ n0 (by norm_num)]; linarith
      have := mul_nonneg this Δ0; linarith
    · have a1 : C / n * Dl d H ≤ C / n * A ^ 2 := by gcongr
      have a2 : C / n * A ^ 2 ≤ C * A ^ 2 * (4 * C) ^ 2 * (m / n ^ 3) := by
        calc C / n * A ^ 2 = C * A ^ 2 * n ^ 2 * (1 / n ^ 3) := by field_simp
          _ ≤ C * A ^ 2 * (4 * C) ^ 2 * (m / n ^ 3) := by gcongr
      rw [sub_mul]; linarith
  have := Real.add_one_le_exp (Real.log (R d H / mean m n d e (fun _ => True) (R d)))
  rw [Real.exp_log (div_pos R0 M0)] at this
  rw [add_mul]; linarith

/-- rk T ≤ rk H - 1. -/
theorem rank_T (hm : 1 ≤ m) (hn : 1 ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) (h : Regular d e H) :
    (T d H).rank < (Matrix.of fun i j => if H i j then (1 : ℝ) else 0).rank := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  set M : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => if H i j then (1 : ℝ) else 0 with hM
  have M1 : M.mulVec (fun _ => 1) = fun _ => (d : ℝ) := by
    funext i
    rw [Matrix.mulVec, dotProduct]; simp [hM, h.1 i]
  have hδ : 0 < density n d := by rw [density]; positivity
  have TM : ∀ x : Fin n → ℝ, (T d H).mulVec x = M.mulVec ((density n d * n)⁻¹ • (x - fun _ => (∑ j, x j) / n)) := by
    intro x
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub]
    have : (fun _ : Fin n => (∑ j, x j) / n) = ((∑ j, x j) / n) • fun _ => (1 : ℝ) := by funext; simp
    rw [this, Matrix.mulVec_smul, M1]
    funext i
    rw [Matrix.mulVec, dotProduct]
    simp only [T_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [Matrix.mulVec, dotProduct, mul_sub, mul_sum]
    have e : ∀ j, ((if H i j then (1 : ℝ) else 0) - density n d) / (density n d * n) * x j =
        (density n d * n)⁻¹ * (M i j * x j) - (density n d * n)⁻¹ * density n d * x j := fun j => by rw [hM, Matrix.of_apply]; ring
    simp only [e, sum_sub_distrib, ← mul_sum]
    rw [density]; field_simp
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col, ← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin]
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (TM x).symm⟩
  · intro hc
    have : (fun _ : Fin m => (d : ℝ)) ∈ LinearMap.range (T d H).mulVecLin := by rw [hc]; exact ⟨fun _ => 1, M1⟩
    obtain ⟨x, hx⟩ := this
    have s : ∑ i, ((T d H).mulVec x) i = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      rw [← sum_mul, T_col hn hd H h, zero_mul]
    have hx' : (T d H).mulVec x = fun _ => (d : ℝ) := hx
    rw [hx'] at s
    simp at s
    rcases s with s | s
    · omega
    · omega

/-- Corollary 4.3, in terms of R. -/
theorem small_rank {η ε l : ℝ} (hη : 0 < η) (ε0 : 0 < ε) (ε1 : ε < 1) (l0 : 0 < l) (hw : HansonWrightStatement) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n → N ≤ n → l * n ≤ m →
    η ≤ density n d → density n d ≤ 1 - η → ∀ F : (Fin m → Fin n → Bool) → Prop, (∃ H, Regular d e H ∧ F H) →
      (∀ H, Regular d e H → F H →
        ((Matrix.of fun i j => if H i j then (1 : ℝ) else 0).rank : ℝ) - 1 ≤ (1 - ε) * ((m - 1) * n / (m - 1 + n))) →
      1 + c / n ≤ mean m n d e F (R d) / mean m n d e (fun _ => True) (R d) := by
  obtain ⟨C, C0, h⟩ := lbdet hη hw
  set A := 1 / η with hA
  have A0 : 0 < A := by positivity
  set c := (η * l) ^ 2 * ε / 8 with hc
  have c0 : 0 < c := by positivity
  set K := C * A ^ 2 / (1 - ε) + C with hK
  have ε' : 0 < 1 - ε := by linarith
  have K0 : 0 < K := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (max (4 * C) (K / c))
  refine ⟨c, N, c0, ?_⟩
  intro m n d e hm hmn hNn hl h1 h2 F ⟨H0, hH0⟩ hF
  have hn := hm.trans hmn
  have hd := pos_d hη h1
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hNn' : max (4 * C) (K / c) ≤ n := hN.trans (by exact_mod_cast hNn)
  have f0 : (0 : ℝ) < #(fam m n d e F) := by exact_mod_cast card_pos.mpr ⟨H0, mem_fam.mpr hH0⟩
  refine mean_ratio f0 (h m n d e hm hmn h1 h2 H0 hH0.1).2.1 fun H hH hFH => ?_
  obtain ⟨R0, M0, le⟩ := h m n d e hm hmn h1 h2 H hH
  have hm2 := two_rows hη hm hn h1 h2 H hH
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have m1 : (0 : ℝ) < m - 1 := by linarith
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  obtain ⟨v0, v1, v2⟩ := v_bounds (m := m) hη hn hmn h1 h2
  have vl : η * l ≤ v m n d := by
    have a1 : η ≤ al n d := by
      have d0 : 0 < density n d := by linarith
      rw [al, le_div_iff₀ d0]; nlinarith
    have a2 : l ≤ m / n := by rw [le_div_iff₀ n0]; exact hl
    calc η * l ≤ al n d * (m / n) := mul_le_mul a1 a2 l0.le (hη.le.trans a1)
      _ = _ := by rw [v_eq]; ring
  set r : ℝ := ((T d H).rank : ℝ) with hr
  have r0 : 0 ≤ r := Nat.cast_nonneg _
  have rb : r ≤ (1 - ε) * ((m - 1) * n / (m - 1 + n)) := by
    refine le_trans ?_ (hF H hH hFH)
    have := rank_T hm hn hd H hH
    have : (T d H).rank + 1 ≤ (Matrix.of fun i j => if H i j then (1 : ℝ) else 0).rank := this
    have : r + 1 ≤ ((Matrix.of fun i j => if H i j then (1 : ℝ) else 0).rank : ℝ) := by rw [hr]; exact_mod_cast this
    linarith
  have cs : v m n d ^ 2 ≤ r * tau d H 2 := by
    have herm : (T d H * (T d H).transpose).IsHermitian := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact Matrix.isHermitian_mul_conjTranspose_self _
    have t := _root_.DiagonalRank.trace_sq_le herm
    have e1 : (T d H * (T d H).transpose).rank = (T d H).rank := Matrix.rank_self_mul_transpose _
    have e2 : (T d H * (T d H).transpose).trace = v m n d := by rw [← tau_two hn hd H hH, tau, pow_one]
    rw [e1, e2, ← sq] at t; exact t
  have hτ : 0 ≤ tau d H 2 := tau_nonneg H hn hmn
  have big : v m n d ^ 2 / (1 - ε) * (1 / n + 1 / (m - 1)) ≤ tau d H 2 := by
    have : v m n d ^ 2 ≤ (1 - ε) * ((m - 1) * n / (m - 1 + n)) * tau d H 2 := cs.trans (by gcongr)
    have e : v m n d ^ 2 / (1 - ε) * (1 / n + 1 / (m - 1)) = v m n d ^ 2 / ((1 - ε) * ((m - 1) * n / (m - 1 + n))) := by
      have : (m : ℝ) - 1 + n ≠ 0 := by positivity
      field_simp
    rw [e, div_le_iff₀ (by positivity)]; linarith
  have Δb : v m n d ^ 2 / (1 - ε) / n ≤ Dl d H := by
    have k : v m n d ^ 2 / (m - 1) ≤ v m n d ^ 2 / (1 - ε) * (1 / (m - 1)) := by
      rw [mul_one_div]; gcongr; rw [le_div_iff₀ ε']; nlinarith [sq_nonneg (v m n d)]
    have e : v m n d ^ 2 / (1 - ε) * (1 / n + 1 / (m - 1)) = v m n d ^ 2 / (1 - ε) / n + v m n d ^ 2 / (1 - ε) * (1 / (m - 1)) := by ring
    rw [Dl]; linarith
  have n4 : 0 ≤ 1 / 4 - C / n := by
    rw [sub_nonneg, div_le_div_iff₀ n0 (by norm_num)]; have := (le_max_left _ _).trans hNn'; linarith
  have b1 := mul_le_mul_of_nonneg_left Δb n4
  have b2 : c / n ≤ -(v m n d ^ 2 / (4 * n)) + (1 / 4 - C / n) * (v m n d ^ 2 / (1 - ε) / n) - C * (m / n ^ 3) := by
    have q1 : 2 * c / n ≤ -(v m n d ^ 2 / (4 * n)) + 1 / 4 * (v m n d ^ 2 / (1 - ε) / n) := by
      have e : -(v m n d ^ 2 / (4 * n)) + 1 / 4 * (v m n d ^ 2 / (1 - ε) / n) = v m n d ^ 2 * (ε / (1 - ε)) / 4 / n := by field_simp; ring
      rw [e]
      have : ε ≤ ε / (1 - ε) := by rw [le_div_iff₀ ε']; nlinarith
      calc 2 * c / n = (η * l) ^ 2 * ε / 4 / n := by rw [hc]; ring
        _ ≤ _ := by gcongr
    have q2 : C / n * (v m n d ^ 2 / (1 - ε) / n) + C * (m / n ^ 3) ≤ K / n / n := by
      have a1 : C / n * (v m n d ^ 2 / (1 - ε) / n) ≤ C / n * (A ^ 2 / (1 - ε) / n) := by gcongr
      have a2 : C * ((m : ℝ) / n ^ 3) ≤ C / n / n := by
        have : (m : ℝ) / n ^ 3 ≤ n / n ^ 3 := by gcongr
        calc _ ≤ C * ((n : ℝ) / n ^ 3) := by gcongr
          _ = _ := by field_simp
      calc _ ≤ C / n * (A ^ 2 / (1 - ε) / n) + C / n / n := add_le_add a1 a2
        _ = _ := by rw [hK]; ring
    have q3 : K / n / n ≤ c / n := by
      gcongr; rw [div_le_iff₀ n0]
      have := (le_max_right _ _).trans hNn'
      rw [div_le_iff₀ c0] at this; linarith
    have e : 2 * c / n = c / n + c / n := by ring
    rw [sub_mul]; linarith
  have := Real.add_one_le_exp (Real.log (R d H / mean m n d e (fun _ => True) (R d)))
  rw [Real.exp_log (div_pos R0 M0)] at this
  linarith

end DiagonalLog
