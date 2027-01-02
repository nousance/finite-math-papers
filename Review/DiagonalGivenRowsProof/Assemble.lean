module

public import Review.DiagonalGivenRowsProof.Coupled

@[expose] public section

/-! # Lemma 6.1 from display (coupled) and the mean of Y with prescribed rows -/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000

noncomputable section
namespace DiagonalGiven
open Finset
open DiagonalLog
open DiagonalExpansion hiding R W B D
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.MarginPairs (DenseEnumeration)
open scoped Classical Matrix.Norms.L2Operator

/-- The centered row U = u - δ. -/
def centered {n : ℕ} (d : ℕ) (u : Fin n → Bool) (j : Fin n) : ℝ := (if u j then 1 else 0) - density n d

/-- The sum of ⟨U_i, U_j⟩^2 over ordered pairs of distinct prescribed rows. -/
def cross {n h : ℕ} (d : ℕ) (u : Fin h → Fin n → Bool) : ℝ := ∑ i, ∑ j with j ≠ i, (∑ l, centered d (u i) l * centered d (u j) l) ^ 2

/-- E_U Y - E Y = Σ ⟨U_i, U_j⟩^2 + o(n^2). -/
def MeanY (h : ℕ) (lam η : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ m n : ℕ,
    n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e → η ≤ density n d → density n d ≤ 1 - η →
      ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
        |mean m n d e (Given ρ u) (Y d) - mean m n d e (fun _ => True) (Y d) - cross d u| ≤ ε * n ^ 2

theorem cross_le {n h d : ℕ} (d0 : 0 ≤ density n d) (d1 : density n d ≤ 1) (u : Fin h → Fin n → Bool) : 0 ≤ cross d u ∧ cross d u ≤ h ^ 2 * n ^ 2 := by
  have c : ∀ i l, |centered d (u i) l| ≤ 1 := by
    intro i l; rw [centered, abs_le]; split_ifs <;> constructor <;> linarith
  refine ⟨sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _, ?_⟩
  have k : ∀ i j, (∑ l, centered d (u i) l * centered d (u j) l) ^ 2 ≤ (n : ℝ) ^ 2 := by
    intro i j
    rw [← sq_abs]
    gcongr
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => ?_).trans (le_of_eq (by simp : ∑ _l : Fin n, (1 : ℝ) = n)))
    rw [abs_mul]; exact mul_le_one₀ (c i l) (abs_nonneg _) (c j l)
  calc cross d u ≤ ∑ i : Fin h, ∑ j : Fin h, (n : ℝ) ^ 2 := by
        refine sum_le_sum fun i _ => (sum_le_sum fun j _ => k i j).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = _ := by simp; ring

theorem prescribed (cgm : DenseEnumeration) (h : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hY : MeanY h lam η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          (∃ H : Fin m → Fin n → Bool, Regular d e H ∧ Given ρ u H) ∧
          0 < mean m n d e (Given ρ u) (R d) ∧ 0 < mean m n d e (fun _ => True) (R d) ∧
          |mean m n d e (Given ρ u) (R d) / mean m n d e (fun _ => True) (R d) -
            (1 + 1 / (4 * density n d ^ 4 * n ^ 4) * cross d u)| ≤ ε / n ^ 2 := by
  set ε' := min (1 / 8) (ε / 16) with hε'
  have e0 : 0 < ε' := lt_min (by norm_num) (by positivity)
  have e1 : ε' ≤ 1 / 8 := min_le_left _ _
  have e2 : ε' ≤ ε / 16 := min_le_right _ _
  obtain ⟨κ, C, κ0, κ1, C0, hav⟩ := averages hη
  obtain ⟨n₁, h11, h1⟩ := dv_close cgm h hl hη e0
  obtain ⟨n₂, h2⟩ := hY (ε' * η ^ 4) (by positivity)
  set K := (h : ℝ) ^ 2 / (4 * η ^ 4) with hK
  have K0 : 0 ≤ K := by positivity
  obtain ⟨n₃, h3⟩ := exists_nat_ge (max (4 * C) (K * (2 * C) / ε'))
  refine ⟨max n₁ (max n₂ n₃), ?_⟩
  intro m n hn hm hmn d e hde g1 g2 ρ u hu
  obtain ⟨f1, f0, hdv⟩ := h1 m n ((le_max_left _ _).trans hn) hm hmn d e hde g1 g2 ρ u hu
  have hYn := h2 m n (((le_max_left _ _).trans (le_max_right _ _)).trans hn) hm hmn d e hde g1 g2 ρ u hu
  have hn3 : (n₃ : ℝ) ≤ n := by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have n4 := ((le_max_left _ _).trans h3).trans hn3
  have n5 := ((le_max_right _ _).trans h3).trans hn3
  have hn1 : 1 ≤ n := h11.trans ((le_max_left _ _).trans hn)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have n0 : (0 : ℝ) < n := by linarith
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
    exact_mod_cast this
  have d0 : 0 < density n d := by linarith
  obtain ⟨H0, hH0⟩ := card_pos.mp (by exact_mod_cast f1 : 0 < #(fam m n d e (Given ρ u)))
  have hex : ∃ H : Fin m → Fin n → Bool, Regular d e H := ⟨H0, (mem_fam.mp hH0).1⟩
  refine ⟨⟨H0, mem_fam.mp hH0⟩, ?_⟩
  obtain ⟨av1, av2⟩ := hav m n d e hm1 hmn g1 g2 (fun _ => True) 0 (pr_true hex) (by positivity)
  set β := Real.exp (-bb m n d) with hβ
  have β0 : 0 < β := Real.exp_pos _
  set M1 := mean m n d e (Given ρ u) (R d) with hM1
  set M0 := mean m n d e (fun _ => True) (R d) with hM0
  have dvm : ∀ F : (Fin m → Fin n → Bool) → Prop, (0 : ℝ) < #(fam m n d e F) →
      mean m n d e F (dv d) = β * mean m n d e F (R d) - 1 - mean m n d e F (fun H => tau d H 2) / 4 := by
    intro F f0
    have := mean_lin f0 (R d) (fun H => tau d H 2) (Real.exp (-bb m n d)) (-(1 / 4)) (-1)
    rw [show β * mean m n d e F (R d) - 1 - mean m n d e F (fun H => tau d H 2) / 4 =
      Real.exp (-bb m n d) * mean m n d e F (R d) + -(1 / 4) * mean m n d e F (fun H => tau d H 2) + -1 by rw [hβ]; ring, ← this]
    congr 1; funext H; rw [dv]; ring
  have τY : ∀ F : (Fin m → Fin n → Bool) → Prop, (0 : ℝ) < #(fam m n d e F) →
      mean m n d e F (fun H => tau d H 2) = 1 / (density n d * n) ^ 4 * mean m n d e F (Y d) := by
    intro F f0
    have := mean_lin f0 (Y d) (fun _ => 0) (1 / (density n d * n) ^ 4) 0 0
    rw [show 1 / (density n d * n) ^ 4 * mean m n d e F (Y d) = 1 / (density n d * n) ^ 4 * mean m n d e F (Y d) + 0 * mean m n d e F (fun _ => 0) + 0 by ring, ← this]
    congr 1; funext H; rw [tau_four]; ring
  rw [dvm _ f1, dvm _ f0, τY _ f1, τY _ f0] at hdv
  set S := cross d u with hS
  obtain ⟨S0, S1⟩ := cross_le (h := h) d0.le (by linarith : density n d ≤ 1) u
  set D := 1 / (4 * density n d ^ 4 * n ^ 4) * S with hD
  have Dle : D ≤ K / n ^ 2 := by
    have : 1 / (4 * density n d ^ 4 * (n : ℝ) ^ 4) ≤ 1 / (4 * η ^ 4 * n ^ 4) := by gcongr
    calc D ≤ 1 / (4 * η ^ 4 * n ^ 4) * (h ^ 2 * n ^ 2) := by rw [hD]; gcongr
      _ = _ := by rw [hK]; field_simp
  have D0 : 0 ≤ D := by positivity
  -- β (M1 - M0) = D + o(n^-2)
  have key : |β * (M1 - M0) - D| ≤ 2 * ε' / n ^ 2 := by
    set ΔY := mean m n d e (Given ρ u) (Y d) - mean m n d e (fun _ => True) (Y d) with hΔ
    have id : β * (M1 - M0) - D = (β * M1 - 1 - 1 / (density n d * n) ^ 4 * mean m n d e (Given ρ u) (Y d) / 4 -
        (β * M0 - 1 - 1 / (density n d * n) ^ 4 * mean m n d e (fun _ => True) (Y d) / 4)) + 1 / (4 * density n d ^ 4 * n ^ 4) * (ΔY - S) := by
      rw [hD, hΔ]; field_simp; ring
    rw [id]
    refine (abs_add_le _ _).trans ((add_le_add hdv ?_).trans (le_of_eq (by ring : ε' / (n : ℝ) ^ 2 + ε' / n ^ 2 = _)))
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 1 / (4 * η ^ 4 * n ^ 4) * (ε' * η ^ 4 * n ^ 2) := by gcongr
      _ = ε' / n ^ 2 / 4 := by field_simp
      _ ≤ _ := div_le_self (by positivity) (by norm_num)
  -- β M0 = 1 + O(1/n)
  have near : |β * M0 - 1| ≤ 2 * C / n := by
    have a := mean_dv (m := m) (n := n) (d := d) (e := e) f0
    rw [← hβ, ← hM0] at a
    have q : (m : ℝ) / n ^ 2 ≤ 1 / n := by
      rw [div_le_div_iff₀ (by positivity) n0]; have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      nlinarith
    have q' : (m : ℝ) / n ^ 3 ≤ m / n ^ 2 := by
      have : (n : ℝ) ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ n1 (by norm_num)
      gcongr
    have r1 := a.trans av1
    have r2 := av2
    norm_num only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at r1 r2
    have t0 : 0 ≤ mean m n d e (fun _ => True) (fun H => tau d H 2) := le_mean f0 fun H hH _ => tau_nonneg H hn1 hmn
    have w1 : C * ((m : ℝ) / n ^ 3) ≤ C * (1 / n) := mul_le_mul_of_nonneg_left (q'.trans q) C0.le
    have w2 : C * ((m : ℝ) / n ^ 2) ≤ C * (1 / n) := mul_le_mul_of_nonneg_left q C0.le
    have : 2 * C / (n : ℝ) = C * (1 / n) + C * (1 / n) := by ring
    rw [this]
    obtain ⟨z1, z2⟩ := abs_le.mp (r1.trans w1)
    rw [abs_le]; constructor <;> linarith
  have half : 2 * C / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ n0]; linarith
  obtain ⟨b1, b2⟩ := abs_le.mp (near.trans half)
  have M00 : 0 < M0 := (pos_iff_pos_of_mul_pos (by linarith : 0 < β * M0)).mp β0
  have in1 : 2 * ε' / (n : ℝ) ^ 2 ≤ 1 / 4 := by
    refine (div_le_self (by positivity) (one_le_pow₀ n1)).trans (by linarith)
  have M10 : 0 < M1 := by
    have := (abs_le.mp key).1
    refine (pos_iff_pos_of_mul_pos (by nlinarith : 0 < β * M1)).mp β0
  refine ⟨M10, M00, ?_⟩
  have id2 : M1 / M0 - (1 + D) = ((β * (M1 - M0) - D) - D * (β * M0 - 1)) / (β * M0) := by field_simp; ring
  rw [id2, abs_div, abs_of_pos (by positivity : 0 < β * M0), div_le_iff₀ (by positivity)]
  have t1 : |D * (β * M0 - 1)| ≤ ε' / n ^ 2 := by
    rw [abs_mul, abs_of_nonneg D0]
    calc _ ≤ K / n ^ 2 * (2 * C / n) := by gcongr
      _ = K * (2 * C) / n / n ^ 2 := by ring
      _ ≤ _ := by
        have : K * (2 * C) / n ≤ ε' := by rw [div_le_iff₀ n0]; rw [div_le_iff₀ e0] at n5; linarith
        gcongr
  refine (abs_sub _ _).trans ((add_le_add key t1).trans ?_)
  have z : 0 ≤ ε / (n : ℝ) ^ 2 := by positivity
  calc 2 * ε' / (n : ℝ) ^ 2 + ε' / n ^ 2 = 3 * ε' / n ^ 2 := by ring
    _ ≤ 3 * (ε / 16) / n ^ 2 := by gcongr
    _ = ε / n ^ 2 * (3 / 16) := by ring
    _ ≤ _ := by gcongr; linarith

end DiagonalGiven
