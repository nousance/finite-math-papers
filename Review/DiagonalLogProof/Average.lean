module

public import Review.DiagonalLogProof.Point

@[expose] public section

/-! # Conditional averages -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalLog
open Finset
open DiagonalExpansion hiding R W B D
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (singularSq)
open scoped Classical Matrix.Norms.L2Operator

variable {m n d e : ℕ}

/-- The tables in F. -/
def fam (m n d e : ℕ) (F : (Fin m → Fin n → Bool) → Prop) : Finset (Fin m → Fin n → Bool) := {H | Regular d e H ∧ F H}

theorem mem_fam {F : (Fin m → Fin n → Bool) → Prop} {H : Fin m → Fin n → Bool} : H ∈ fam m n d e F ↔ Regular d e H ∧ F H := by
  rw [fam, mem_filter]; simp

theorem mean_eq (F : (Fin m → Fin n → Bool) → Prop) (X : (Fin m → Fin n → Bool) → ℝ) :
    mean m n d e F X = (∑ H ∈ fam m n d e F, X H) / #(fam m n d e F) := rfl

theorem pr_eq (F : (Fin m → Fin n → Bool) → Prop) :
    pr m n d e F = (#(fam m n d e F) : ℝ) / #{H : Fin m → Fin n → Bool | Regular d e H} := rfl

theorem fam_pos {F : (Fin m → Fin n → Bool) → Prop} {L : ℝ} (hL : pr m n d e F = Real.exp (-L)) :
    (0 : ℝ) < #(fam m n d e F) ∧ (0 : ℝ) < #{H : Fin m → Fin n → Bool | Regular d e H} ∧ 0 ≤ L := by
  rw [pr_eq] at hL
  have E := Real.exp_pos (-L)
  have f0 : (0 : ℝ) < #(fam m n d e F) := by
    rcases (Nat.cast_nonneg (α := ℝ) #(fam m n d e F)).eq_or_lt with c | c
    · rw [← c, zero_div] at hL; exact absurd hL E.ne
    · exact c
  have t0 : (0 : ℝ) < #{H : Fin m → Fin n → Bool | Regular d e H} := by
    rcases (Nat.cast_nonneg (α := ℝ) #{H : Fin m → Fin n → Bool | Regular d e H}).eq_or_lt with c | c
    · rw [← c, div_zero] at hL; exact absurd hL E.ne
    · exact c
  refine ⟨f0, t0, ?_⟩
  have : Real.exp (-L) ≤ 1 := by
    rw [← hL, div_le_one t0]
    have : fam m n d e F ⊆ univ.filter fun H => Regular d e H := fun H hH => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hH).2.1⟩
    exact_mod_cast card_le_card this
  have := Real.exp_le_one_iff.mp this; linarith

theorem mean_le {F : (Fin m → Fin n → Bool) → Prop} {X : (Fin m → Fin n → Bool) → ℝ} {g : ℝ} (g0 : 0 ≤ g)
    (h : ∀ H, Regular d e H → F H → X H ≤ g) : mean m n d e F X ≤ g := by
  rw [mean_eq]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) g0 ?_
  refine (sum_le_card_nsmul _ _ g fun H hH => ?_).trans (le_of_eq (by rw [nsmul_eq_mul, mul_comm]))
  have := (mem_filter.mp hH).2; exact h H this.1 this.2

theorem le_mean {F : (Fin m → Fin n → Bool) → Prop} {X : (Fin m → Fin n → Bool) → ℝ} {g : ℝ} (f0 : (0 : ℝ) < #(fam m n d e F))
    (h : ∀ H, Regular d e H → F H → g ≤ X H) : g ≤ mean m n d e F X := by
  rw [mean_eq, le_div_iff₀ f0]
  refine le_trans (le_of_eq (by rw [nsmul_eq_mul, mul_comm])) (card_nsmul_le_sum _ _ g fun H hH => ?_)
  have := (mem_filter.mp hH).2; exact h H this.1 this.2

/-- A bound on a good set and a crude bound elsewhere. -/
theorem mean_split {F Q : (Fin m → Fin n → Bool) → Prop} {X : (Fin m → Fin n → Bool) → ℝ} {g M β L : ℝ}
    (g0 : 0 ≤ g) (M0 : 0 ≤ M) (hL : pr m n d e F = Real.exp (-L)) (hQ : pr m n d e (fun H => ¬ Q H) ≤ β)
    (h1 : ∀ H, Regular d e H → Q H → X H ≤ g) (h2 : ∀ H, Regular d e H → X H ≤ M) :
    mean m n d e F X ≤ g + M * (β * Real.exp L) := by
  obtain ⟨f0, t0, -⟩ := fam_pos hL
  set f : ℝ := (#(fam m n d e F) : ℝ) with hf
  set N : ℝ := (#{H : Fin m → Fin n → Bool | Regular d e H} : ℝ) with hN
  rw [mean_eq, div_le_iff₀ f0]
  have b : (#(fam m n d e fun H => ¬ Q H) : ℝ) ≤ β * N := by rwa [pr_eq, div_le_iff₀ t0] at hQ
  have fe : f * Real.exp L = N := by
    rw [pr_eq, div_eq_iff t0.ne'] at hL
    rw [hf, hL, mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have s1 : ∀ H ∈ fam m n d e F, X H ≤ g + if ¬ Q H then M else 0 := by
    intro H hH
    have hr := (mem_filter.mp hH).2.1
    split_ifs with hq
    · have := h1 H hr hq; linarith
    · have := h2 H hr; linarith
  refine (sum_le_sum s1).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
  have c : (#((fam m n d e F).filter fun H => ¬ Q H) : ℝ) ≤ #(fam m n d e fun H => ¬ Q H) := by
    have : (fam m n d e F).filter (fun H => ¬ Q H) ⊆ fam m n d e fun H => ¬ Q H := by
      intro H hH
      obtain ⟨h1, h2⟩ := mem_filter.mp hH
      exact mem_fam.mpr ⟨(mem_fam.mp h1).1, h2⟩
    exact_mod_cast card_le_card this
  have c2 : (#((fam m n d e F).filter fun H => ¬ Q H) : ℝ) * M ≤ (β * N) * M := by gcongr; exact c.trans b
  calc _ ≤ f * g + β * N * M := by linarith
    _ = _ := by rw [← fe]; ring

theorem exp_cube {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 6 / x ^ 3 := by
  have h := Real.pow_div_factorial_le_exp x hx.le 3
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  norm_num [Nat.factorial] at h; linarith

theorem tame4 {η C1 L : ℝ} (hη : 0 < η) (C10 : 0 < C1) (hn : 1 ≤ n) (hm : 1 ≤ m) (h1 : η ≤ density n d) (L0 : 0 ≤ L)
    (H : Fin m → Fin n → Bool) (hH : Tame C1 ((1 / η + 1) * (n + L)) d H) :
    tau d H 2 ≤ C1 ^ 2 * (1 / η) ^ 4 * (2 + 8 * (1 / η + 1) ^ 2) * (m / n ^ 2 + L ^ 2 / n ^ 4) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have d0 : 0 < density n d := by linarith
  have dn : 1 / (density n d * n) ≤ 1 / η / n := by
    rw [div_div]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have A0 : 0 < 1 / η := by positivity
  generalize 1 / η = A at *
  obtain ⟨s2, s3⟩ := tame_tau C10 (by positivity) H hH
  have e : tau d H 2 = (∑ i, singularSq (W d H) i ^ 2) * (1 / (density n d * n)) ^ 4 := by rw [tau_sing, one_div, inv_pow]; ring
  have h5 : (n : ℝ) ^ 2 ≤ m * n ^ 2 := le_mul_of_one_le_left (by positivity) m1
  have hu2 : 4 * ((A + 1) * (n + L)) ^ 2 ≤ 8 * (A + 1) ^ 2 * (m * n ^ 2 + L ^ 2) := by
    have h6 : ((n : ℝ) + L) ^ 2 ≤ 2 * (m * n ^ 2 + L ^ 2) := by nlinarith [sq_nonneg (n - L)]
    calc _ = 4 * (A + 1) ^ 2 * (n + L) ^ 2 := by ring
      _ ≤ 4 * (A + 1) ^ 2 * (2 * (m * n ^ 2 + L ^ 2)) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  have h7 : 2 * m * (n : ℝ) ^ 2 + 4 * ((A + 1) * (n + L)) ^ 2 ≤ (2 + 8 * (A + 1) ^ 2) * (m * n ^ 2 + L ^ 2) := by
    nlinarith [sq_nonneg L]
  have h8 := s2.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
  rw [e]
  calc _ ≤ (C1 ^ 2 * ((2 + 8 * (A + 1) ^ 2) * (m * n ^ 2 + L ^ 2))) * (A / n) ^ 4 :=
        mul_le_mul h8 (pow_le_pow_left₀ (by positivity) dn 4) (by positivity) (by positivity)
    _ = _ := by field_simp

theorem tame6 {η C1 L : ℝ} (hη : 0 < η) (C10 : 0 < C1) (hn : 1 ≤ n) (hm : 1 ≤ m) (h1 : η ≤ density n d) (L0 : 0 ≤ L)
    (H : Fin m → Fin n → Bool) (hH : Tame C1 ((1 / η + 1) * (n + L)) d H) :
    tau d H 3 ≤ C1 ^ 3 * (1 / η) ^ 6 * (4 + 32 * (1 / η + 1) ^ 3) * (m / n ^ 3 + L ^ 3 / n ^ 6) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have d0 : 0 < density n d := by linarith
  have dn : 1 / (density n d * n) ≤ 1 / η / n := by
    rw [div_div]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have A0 : 0 < 1 / η := by positivity
  generalize 1 / η = A at *
  obtain ⟨s2, s3⟩ := tame_tau C10 (by positivity) H hH
  have e : tau d H 3 = (∑ i, singularSq (W d H) i ^ 3) * (1 / (density n d * n)) ^ 6 := by rw [tau_sing, one_div, inv_pow]; ring
  have h5 : (n : ℝ) ^ 3 ≤ m * n ^ 3 := le_mul_of_one_le_left (by positivity) m1
  have hu2 : 8 * ((A + 1) * (n + L)) ^ 3 ≤ 32 * (A + 1) ^ 3 * (m * n ^ 3 + L ^ 3) := by
    have h6 : ((n : ℝ) + L) ^ 3 ≤ 4 * (m * n ^ 3 + L ^ 3) := by nlinarith [mul_nonneg (add_nonneg n0.le L0) (sq_nonneg (n - L))]
    calc _ = 8 * (A + 1) ^ 3 * (n + L) ^ 3 := by ring
      _ ≤ 8 * (A + 1) ^ 3 * (4 * (m * n ^ 3 + L ^ 3)) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  have h7 : 4 * m * (n : ℝ) ^ 3 + 8 * ((A + 1) * (n + L)) ^ 3 ≤ (4 + 32 * (A + 1) ^ 3) * (m * n ^ 3 + L ^ 3) := by
    nlinarith [pow_nonneg L0 3]
  have h8 := s3.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
  rw [e]
  calc _ ≤ (C1 ^ 3 * ((4 + 32 * (A + 1) ^ 3) * (m * n ^ 3 + L ^ 3))) * (A / n) ^ 6 :=
        mul_le_mul h8 (pow_le_pow_left₀ (by positivity) dn 6) (by positivity) (by positivity)
    _ = _ := by field_simp

set_option maxHeartbeats 1000000 in
/-- The two averages. -/
theorem averages {η : ℝ} (hη : 0 < η) : ∃ κ C : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < C ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ (F : (Fin m → Fin n → Bool) → Prop) (L : ℝ), pr m n d e F = Real.exp (-L) → L ≤ κ * n ^ 2 →
      mean m n d e F (fun H => |dv d H|) ≤ C * (m / n ^ 3 + L ^ 3 / n ^ 6) ∧
      mean m n d e F (fun H => tau d H 2) ≤ C * (m / n ^ 2 + L ^ 2 / n ^ 4) := by
  obtain ⟨C1, C10, hs⟩ := FiniteMath.Verification.DiagonalFourth.singular_values
  obtain ⟨Cp, Cp0, hp⟩ := point hη
  obtain ⟨Ca, Ca0, ha⟩ := point_any hη
  set A := 1 / η with hA
  have A0 : 0 < A := by positivity
  set K4 := C1 ^ 2 * A ^ 4 * (2 + 8 * (A + 1) ^ 2) with hK4
  set K6 := C1 ^ 3 * A ^ 6 * (4 + 32 * (A + 1) ^ 3) with hK6
  have K40 : 0 < K4 := by positivity
  have K60 : 0 < K6 := by positivity
  set κ := min 1 (1 / (32 * K4 + 1)) with hκ
  have κ0 : 0 < κ := lt_min one_pos (by positivity)
  have κ1 : κ ≤ 1 := min_le_left _ _
  have κ2 : κ ^ 2 * K4 ≤ 1 / 32 := by
    have h : κ ≤ 1 / (32 * K4 + 1) := min_le_right _ _
    calc κ ^ 2 * K4 = κ * κ * K4 := by ring
      _ ≤ 1 * (1 / (32 * K4 + 1)) * K4 := by gcongr
      _ = K4 / (32 * K4 + 1) := by ring
      _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set N := 32 * K4 with hN
  have N0 : 0 < N := by positivity
  set G := Cp * (1 + 2 * K4 + K6 + 2 * K4 ^ 2) with hG
  refine ⟨κ, G + (Ca + A ^ 2) * (6 * C1) + (Ca + A ^ 2) * Real.exp (A * N) * (N ^ 3 + N ^ 2) + K4, κ0, κ1, by positivity, ?_⟩
  intro m n d e hm hmn h1 h2 F L hL hLn
  obtain ⟨f0, t0, L0⟩ := fam_pos hL
  have hn := hm.trans hmn
  have hd := pos_d hη h1
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have A1 : 1 ≤ A := by rw [hA, le_div_iff₀ hη]; linarith
  have An : A ^ n ≤ Real.exp (A * n) := by
    calc A ^ n ≤ Real.exp A ^ n := by gcongr; have := Real.add_one_le_exp A; linarith
      _ = _ := by rw [← Real.exp_nat_mul, mul_comm]
  have τb : ∀ H : Fin m → Fin n → Bool, Regular d e H → tau d H 2 ≤ A ^ 2 := fun H h =>
    (tau_sq hn hd H h).trans (by obtain ⟨v0, -, v2⟩ := v_bounds (m := m) hη hn hmn h1 h2; gcongr)
  set ε3 := (m : ℝ) / n ^ 3 + L ^ 3 / n ^ 6 with hε3
  set ε2 := (m : ℝ) / n ^ 2 + L ^ 2 / n ^ 4 with hε2
  have q3 : (m : ℝ) / n ^ 3 ≤ ε3 := by rw [hε3]; have : 0 ≤ L ^ 3 / (n : ℝ) ^ 6 := by positivity
                                       linarith
  have q2 : (m : ℝ) / n ^ 2 ≤ ε2 := by rw [hε2]; have : 0 ≤ L ^ 2 / (n : ℝ) ^ 4 := by positivity
                                       linarith
  have ε30 : 0 ≤ ε3 := by positivity
  have ε20 : 0 ≤ ε2 := by positivity
  have PG : 0 ≤ G := by positivity
  rcases le_or_gt N n with hNn | hNn
  · set u := (A + 1) * (n + L) with hu
    have u1 : 1 ≤ u := by rw [hu]; nlinarith
    have u0 : 0 ≤ u := by linarith
    have bad := hs m n d e hmn u u1
    have small : C1 * Real.exp (-u) * Real.exp L * A ^ n ≤ 6 * C1 * (m / n ^ 3) := by
      have : Real.exp (-u) * Real.exp L * A ^ n ≤ Real.exp (-n) := by
        calc _ ≤ Real.exp (-u) * Real.exp L * Real.exp (A * n) := by gcongr
          _ = Real.exp (-u + L + A * n) := by rw [Real.exp_add, Real.exp_add]
          _ ≤ _ := Real.exp_le_exp.mpr (by rw [hu]; nlinarith [mul_nonneg A0.le L0])
      calc _ = C1 * (Real.exp (-u) * Real.exp L * A ^ n) := by ring
        _ ≤ C1 * (6 / n ^ 3) := by gcongr; exact this.trans (exp_cube n0)
        _ ≤ C1 * (6 * m / n ^ 3) := by gcongr; linarith
        _ = _ := by ring
    -- good tables
    have good : ∀ H : Fin m → Fin n → Bool, Tame C1 u d H → tau d H 2 ≤ K4 * ε2 ∧ tau d H 3 ≤ K6 * ε3 := fun H hH =>
      ⟨tame4 hη C10 hn hm h1 L0 H hH, tame6 hη C10 hn hm h1 L0 H hH⟩
    have ε2b : K4 * ε2 ≤ 1 / 16 := by
      have k1 : (m : ℝ) / n ^ 2 ≤ 1 / n := by
        rw [div_le_div_iff₀ (by positivity) n0]; nlinarith
      have k2 : L ^ 2 / (n : ℝ) ^ 4 ≤ κ ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        calc L ^ 2 ≤ (κ * n ^ 2) ^ 2 := by gcongr
          _ = _ := by ring
      have k3 : K4 * (1 / n) ≤ 1 / 32 := by
        rw [mul_one_div, div_le_div_iff₀ n0 (by norm_num)]; linarith
      calc K4 * ε2 ≤ K4 * (1 / n + κ ^ 2) := mul_le_mul_of_nonneg_left (add_le_add k1 k2) K40.le
        _ = K4 * (1 / n) + κ ^ 2 * K4 := by ring
        _ ≤ _ := by linarith
    have r1 : K4 * ε2 / n ≤ 2 * K4 * ε3 := by
      have : ε2 / n ≤ 2 * ε3 := by
        have k : L ^ 2 / (n : ℝ) ^ 5 ≤ 1 / n ^ 3 + L ^ 3 / n ^ 6 := by
          have : L ^ 2 * n ≤ n ^ 3 + L ^ 3 := by
            rcases le_total L n with h | h
            · have : L ^ 2 * n ≤ n ^ 2 * n := by gcongr
              nlinarith [pow_nonneg L0 3]
            · have : L ^ 2 * n ≤ L ^ 2 * L := by gcongr
              nlinarith [pow_nonneg n0.le 3]
          calc L ^ 2 / (n : ℝ) ^ 5 = (L ^ 2 * n) / n ^ 6 := by field_simp
            _ ≤ (n ^ 3 + L ^ 3) / n ^ 6 := by gcongr
            _ = _ := by field_simp
        have k' : (1 : ℝ) / n ^ 3 ≤ m / n ^ 3 := by gcongr
        have e : ε2 / n = m / n ^ 3 + L ^ 2 / n ^ 5 := by rw [hε2]; field_simp
        rw [e, hε3]; have : 0 ≤ L ^ 3 / (n : ℝ) ^ 6 := by positivity
        linarith
      calc K4 * ε2 / n = K4 * (ε2 / n) := by ring
        _ ≤ K4 * (2 * ε3) := by gcongr
        _ = _ := by ring
    have r2 : (K4 * ε2) ^ 2 ≤ 2 * K4 ^ 2 * ε3 := by
      have k1 : ((m : ℝ) / n ^ 2) ^ 2 ≤ (m : ℝ) / n ^ 3 := by
        calc ((m : ℝ) / n ^ 2) ^ 2 = (m : ℝ) / n ^ 3 * (m / n) := by field_simp
          _ ≤ (m : ℝ) / n ^ 3 * 1 := by gcongr; rw [div_le_one n0]; exact hmn'
          _ = _ := by ring
      have k2 : (L ^ 2 / (n : ℝ) ^ 4) ^ 2 ≤ L ^ 3 / n ^ 6 := by
        calc (L ^ 2 / (n : ℝ) ^ 4) ^ 2 = L ^ 3 / n ^ 6 * (L / n ^ 2) := by field_simp
          _ ≤ L ^ 3 / n ^ 6 * 1 := by
            gcongr; rw [div_le_one (by positivity)]
            exact hLn.trans (mul_le_of_le_one_left (by positivity) κ1)
          _ = _ := by ring
      have k3 : ε2 ^ 2 ≤ 2 * ε3 := by
        rw [hε2, hε3]
        nlinarith [sq_nonneg ((m : ℝ) / n ^ 2 - L ^ 2 / n ^ 4)]
      calc (K4 * ε2) ^ 2 = K4 ^ 2 * ε2 ^ 2 := by ring
        _ ≤ K4 ^ 2 * (2 * ε3) := by gcongr
        _ = _ := by ring
    have E1 : ∀ H : Fin m → Fin n → Bool, Regular d e H → Tame C1 u d H → |dv d H| ≤ G * ε3 := by
      intro H hr hH
      obtain ⟨g2, g3⟩ := good H hH
      have t0 := tau_nonneg (d := d) H hn hmn
      have hT : ‖T d H‖ ≤ 1 / 2 := by
        have h4 : ‖T d H‖ ^ 4 ≤ (1 / 2) ^ 4 := (norm4 H).trans (g2.trans (ε2b.trans (by norm_num)))
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4
      refine (hp m n d e hm hmn h1 h2 H hr hT).trans ?_
      calc _ ≤ Cp * (ε3 + K4 * ε2 / n + K6 * ε3 + (K4 * ε2) ^ 2) := by gcongr
        _ ≤ Cp * (ε3 + 2 * K4 * ε3 + K6 * ε3 + 2 * K4 ^ 2 * ε3) := by gcongr
        _ = _ := by rw [hG]; ring
    have P1 : 0 ≤ (Ca + A ^ 2) * Real.exp (A * N) * (N ^ 3 + N ^ 2) := by positivity
    constructor
    · refine (mean_split (Q := Tame C1 u d) (β := C1 * Real.exp (-u)) (M := Ca * A ^ n) (by positivity) (by positivity) hL bad E1
        (fun H hr => ha m n d e hm hmn h1 h2 H hr)).trans ?_
      have : Ca * A ^ n * (C1 * Real.exp (-u) * Real.exp L) ≤ Ca * (6 * C1) * ε3 := by
        calc _ = Ca * (C1 * Real.exp (-u) * Real.exp L * A ^ n) := by ring
          _ ≤ Ca * (6 * C1 * (m / n ^ 3)) := by gcongr
          _ ≤ Ca * (6 * C1 * ε3) := by gcongr
          _ = _ := by ring
      have z1 : 0 ≤ A ^ 2 * (6 * C1) * ε3 := by positivity
      have z2 := mul_nonneg P1 ε30
      have z3 := mul_nonneg K40.le ε30
      linarith
    · refine (mean_split (Q := Tame C1 u d) (β := C1 * Real.exp (-u)) (M := A ^ 2) (g := K4 * ε2) (by positivity) (by positivity) hL bad
        (fun H _ hH => (good H hH).1) (fun H hr => τb H hr)).trans ?_
      have q23 : (m : ℝ) / n ^ 3 ≤ m / n ^ 2 := by gcongr; norm_num
      have : A ^ 2 * (C1 * Real.exp (-u) * Real.exp L) ≤ A ^ 2 * (6 * C1) * ε2 := by
        calc _ ≤ A ^ 2 * (C1 * Real.exp (-u) * Real.exp L * A ^ n) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := n) A1)
          _ ≤ A ^ 2 * (6 * C1 * (m / n ^ 3)) := by gcongr
          _ ≤ A ^ 2 * (6 * C1 * ε2) := by gcongr; linarith
          _ = _ := by ring
      have z1 : 0 ≤ Ca * (6 * C1) * ε2 := by positivity
      have z2 := mul_nonneg P1 ε20
      have z3 := mul_nonneg PG ε20
      linarith
  · have An' : A ^ n ≤ Real.exp (A * N) := An.trans (Real.exp_le_exp.mpr (by gcongr))
    have c3 : 1 ≤ N ^ 3 * (m / n ^ 3) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
      calc (n : ℝ) ^ 3 ≤ N ^ 3 * 1 := by rw [mul_one]; gcongr
        _ ≤ _ := by gcongr
    have c2 : 1 ≤ N ^ 2 * (m / n ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
      calc (n : ℝ) ^ 2 ≤ N ^ 2 * 1 := by rw [mul_one]; gcongr
        _ ≤ _ := by gcongr
    have X1 : 1 ≤ Real.exp (A * N) := Real.one_le_exp (by positivity)
    constructor
    · refine (mean_le (g := Ca * Real.exp (A * N)) (by positivity) fun H hr _ => (ha m n d e hm hmn h1 h2 H hr).trans (by gcongr)).trans ?_
      calc Ca * Real.exp (A * N) = Ca * Real.exp (A * N) * 1 := by ring
        _ ≤ Ca * Real.exp (A * N) * (N ^ 3 * (m / n ^ 3)) := by gcongr
        _ ≤ (Ca + A ^ 2) * Real.exp (A * N) * ((N ^ 3 + N ^ 2) * ε3) := by
            gcongr
            · linarith [sq_nonneg A]
            · linarith [sq_nonneg N]
        _ = (Ca + A ^ 2) * Real.exp (A * N) * (N ^ 3 + N ^ 2) * ε3 := by ring
        _ ≤ _ := by gcongr; have : 0 ≤ (Ca + A ^ 2) * (6 * C1) := by positivity
                    linarith
    · refine (mean_le (g := A ^ 2) (by positivity) fun H hr _ => τb H hr).trans ?_
      calc A ^ 2 = A ^ 2 * 1 * 1 := by ring
        _ ≤ (Ca + A ^ 2) * Real.exp (A * N) * (N ^ 2 * (m / n ^ 2)) := by gcongr; linarith
        _ ≤ (Ca + A ^ 2) * Real.exp (A * N) * ((N ^ 3 + N ^ 2) * ε2) := by
            gcongr
            linarith [pow_pos N0 3]
        _ = (Ca + A ^ 2) * Real.exp (A * N) * (N ^ 3 + N ^ 2) * ε2 := by ring
        _ ≤ _ := by gcongr; have : 0 ≤ (Ca + A ^ 2) * (6 * C1) := by positivity
                    linarith

end DiagonalLog
