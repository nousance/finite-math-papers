module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Comparison of weights

`R` is the rank and `B = 2 ^ (R - 2)`. Only `16 ≤ R` and `1000 * R ≤ B` are used. -/

noncomputable section
namespace CorankLow

variable {R B : ℝ} {m g : ℕ}

def W1 (R B : ℝ) (m g : ℕ) : ℝ := (2*(R-1)*(B+1))^m * (B+1)^g

def W2 (R B : ℝ) (m g : ℕ) : ℝ := ((R+1)*(3*B/2))^m * (3*B/2)^g

/-- The larger of the two principal weights. -/
def Wt (R B : ℝ) (m g : ℕ) : ℝ := max (W1 R B m g) (W2 R B m g)

theorem W1_pos (hR : 16 ≤ R) (hB : 1000*R ≤ B) : 0 < W1 R B m g := by
  have : 0 < R - 1 := by linarith
  have : 0 < B + 1 := by linarith
  unfold W1; positivity

theorem W2_pos (hR : 16 ≤ R) (hB : 1000*R ≤ B) : 0 < W2 R B m g := by
  have : 0 < R + 1 := by linarith
  have : 0 < B := by linarith
  unfold W2; positivity

theorem Wt_pos (hR : 16 ≤ R) (hB : 1000*R ≤ B) : 0 < Wt R B m g :=
  (W1_pos hR hB).trans_le (le_max_left _ _)

theorem to_W1 (hR : 16 ≤ R) (hB : 1000*R ≤ B) {X Y ρ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hρ : 0 ≤ ρ) (h : X ≤ ρ * (2*(R-1)*(B+1))) (h' : Y ≤ B+1) : X^m * Y^g ≤ ρ^m * Wt R B m g := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  unfold W1
  rw [← mul_assoc, ← mul_pow]
  have : 0 ≤ B + 1 := by linarith
  have : 0 ≤ R - 1 := by linarith
  gcongr

theorem to_W2 (hR : 16 ≤ R) (hB : 1000*R ≤ B) {X Y ρ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hρ : 0 ≤ ρ) (h : X ≤ ρ * ((R+1)*(3*B/2))) (h' : Y ≤ 3*B/2) : X^m * Y^g ≤ ρ^m * Wt R B m g := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  unfold W2
  rw [← mul_assoc, ← mul_pow]
  have : 0 ≤ B := by linarith
  gcongr

theorem exp_low (x : ℝ) : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]

theorem pow_exp {ρ x : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ 1 - x) (m : ℕ) : ρ^m ≤ Real.exp (-(x*m)) := by
  refine (pow_le_pow_left₀ h0 (h.trans (exp_low x)) m).trans (le_of_eq ?_)
  rw [← Real.exp_natCast_mul]; congr 1; ring

/-- Tables of small product and at most `5/8` of the possible lines. -/
theorem light (hR : 16 ≤ R) (hB : 1000*R ≤ B) :
    ((R+1)*(3*B/2))^m * (5*B/4)^g ≤ Real.exp (-(m/25)) * Wt R B m g := by
  have b0 : 0 < B := by linarith
  have w := Wt_pos (m := m) (g := g) hR hB
  rcases le_total (2*g) m with h | h
  · have ratio : (R+1)*(3*B/2) ≤ 0.85 * (2*(R-1)*(B+1)) := by nlinarith
    have s1 : ((R+1)*(3*B/2))^m * (5*B/4)^g ≤ 0.85^m * 1.25^g * Wt R B m g := by
      have e : (5*B/4)^g = 1.25^g * B^g := by rw [← mul_pow]; congr 1; ring
      rw [e, mul_left_comm]
      have := to_W1 (m := m) (g := g) hR hB (X := (R+1)*(3*B/2)) (Y := B) (ρ := 0.85)
        (by positivity) b0.le (by norm_num) ratio (by linarith)
      calc 1.25^g * (((R+1)*(3*B/2))^m * B^g) ≤ 1.25^g * (0.85^m * Wt R B m g) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    refine s1.trans (mul_le_mul_of_nonneg_right ?_ w.le)
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    calc ((0.85:ℝ)^m * 1.25^g)^2 = 0.7225^m * 1.25^(2*g) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2, mul_comm g 2, pow_mul 0.85 2 m]; norm_num
      _ ≤ 0.7225^m * 1.25^m := by gcongr; norm_num
      _ = 0.903125^m := by rw [← mul_pow]; norm_num
      _ ≤ Real.exp (-(2/25*m)) := pow_exp (by norm_num) (by norm_num) m
      _ = Real.exp (-(m/25))^2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  · have s1 : ((R+1)*(3*B/2))^m * (5*B/4)^g ≤ (5/6)^g * Wt R B m g := by
      have e : (5*B/4)^g = (5/6)^g * (3*B/2)^g := by rw [← mul_pow]; congr 1; ring
      rw [e, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    refine s1.trans (mul_le_mul_of_nonneg_right ?_ w.le)
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    calc ((5/6:ℝ)^g)^2 = (5/6)^(2*g) := by rw [← pow_mul, mul_comm]
      _ ≤ (5/6)^m := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      _ ≤ Real.exp (-(2/25*m)) := pow_exp (by norm_num) (by norm_num) m
      _ = Real.exp (-(m/25))^2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring

/-- Graphs with at least two vertices in the clique part. -/
theorem later (hR : 16 ≤ R) (hB : 1000*R ≤ B) {k X Y : ℝ} (hk : 0 ≤ k) (hk' : k ≤ R - 1)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : X ≤ (R - 1 - k/4) * (2*B)) (h' : Y ≤ B) :
    X^m * Y^g ≤ Real.exp (-(k*m/(4*R))) * Wt R B m g := by
  have r0 : 0 < R := by linarith
  have q1 : k/(4*R) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have := to_W1 (m := m) (g := g) hR hB (X := X) (Y := Y) (ρ := 1 - k/(4*R)) hX hY (by linarith)
    (h.trans ?_) (by linarith)
  · refine this.trans (mul_le_mul_of_nonneg_right ?_ (Wt_pos hR hB).le)
    refine (pow_exp (x := k/(4*R)) (by linarith) le_rfl m).trans (le_of_eq ?_)
    congr 1; ring
  · have a : R - 1 - k/4 ≤ (1 - k/(4*R)) * (R-1) := by
      have : k/(4*R) * (R-1) ≤ k/4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have b0 : 0 ≤ (1 - k/(4*R)) * (R-1) := mul_nonneg (by linarith) (by linarith)
    calc (R - 1 - k/4) * (2*B) ≤ ((1 - k/(4*R)) * (R-1)) * (2*(B+1)) :=
          mul_le_mul a (by linarith) (by linarith) b0
      _ = _ := by ring

/-- One vertex in the clique part, not joined to all others. -/
theorem single (hR : 16 ≤ R) (hB : 1000*R ≤ B) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h1 : X ≤ 2*(R-1)*(B+1)) (h2 : X ≤ (2*(R-1) - 1) * ((B+1)*(1 + 1/(8*R))))
    (h3 : Y ≤ (B+1)*(1 + 1/(8*R))) :
    X^m * Y^g ≤ Real.exp (-(m/(4*R))) * Wt R B m g := by
  have r0 : 0 < R := by linarith
  have b0 : 0 < B := by linarith
  have w := Wt_pos (m := m) (g := g) hR hB
  have e8 : 1/(8*R) ≤ 1/128 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have p8 : 0 < 1/(8*R) := by positivity
  rcases le_total g m with h | h
  · have c0 : 0 ≤ 1 - 1/(2*R) := by
      have : 1/(2*R) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have s : X ≤ ((1 - 1/(2*R)) * (1 + 1/(8*R))) * (2*(R-1)*(B+1)) := by
      refine h2.trans ?_
      have : 2*(R-1) - 1 ≤ (1 - 1/(2*R)) * (2*(R-1)) := by
        have : 1/(2*R) * (2*(R-1)) ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
        linarith
      calc (2*(R-1) - 1) * ((B+1)*(1 + 1/(8*R)))
          ≤ ((1 - 1/(2*R)) * (2*(R-1))) * ((B+1)*(1 + 1/(8*R))) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    have t := to_W1 (m := m) (g := g) hR hB (X := X) (Y := Y/(1 + 1/(8*R)))
      (ρ := (1 - 1/(2*R)) * (1 + 1/(8*R))) hX (by positivity) (by positivity) s
      (by rw [div_le_iff₀ (by positivity)]; exact h3)
    have e : Y^g = (1 + 1/(8*R))^g * (Y/(1 + 1/(8*R)))^g := by
      rw [← mul_pow]; congr 1; field_simp
    have pg : (1 + 1/(8*R))^g ≤ (1 + 1/(8*R))^m := pow_le_pow_right₀ (by linarith) h
    calc X^m * Y^g = (1 + 1/(8*R))^g * (X^m * (Y/(1 + 1/(8*R)))^g) := by rw [e]; ring
      _ ≤ (1 + 1/(8*R))^m * (((1 - 1/(2*R)) * (1 + 1/(8*R)))^m * Wt R B m g) :=
          mul_le_mul pg t (by positivity) (by positivity)
      _ = ((1 + 1/(8*R)) * ((1 - 1/(2*R)) * (1 + 1/(8*R))))^m * Wt R B m g := by
          rw [mul_pow (1 + 1/(8*R))]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ w.le
          have a : 1 + 1/(8*R) ≤ Real.exp (1/(8*R)) := by linarith [Real.add_one_le_exp (1/(8*R))]
          have b := exp_low (1/(2*R))
          calc ((1 + 1/(8*R)) * ((1 - 1/(2*R)) * (1 + 1/(8*R))))^m
              ≤ (Real.exp (1/(8*R)) * (Real.exp (-(1/(2*R))) * Real.exp (1/(8*R))))^m := by gcongr
            _ = Real.exp (-(m/(4*R))) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul]
              congr 1; field_simp; ring
  · have t := to_W2 (m := m) (g := g) hR hB (X := X) (Y := Y/0.69) (ρ := 4/3) hX (by positivity)
      (by norm_num) (h1.trans (by nlinarith)) (by
        rw [div_le_iff₀ (by norm_num)]
        refine h3.trans ?_
        have : (B+1)*(1 + 1/(8*R)) ≤ (B+1)*(1 + 1/128) := by gcongr
        nlinarith)
    have e : Y^g = 0.69^g * (Y/0.69)^g := by rw [← mul_pow]; congr 1; field_simp
    calc X^m * Y^g = 0.69^g * (X^m * (Y/0.69)^g) := by rw [e]; ring
      _ ≤ 0.69^m * ((4/3)^m * Wt R B m g) :=
          mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) t (by positivity)
            (by positivity)
      _ = (0.92:ℝ)^m * Wt R B m g := by rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ w.le
          have : 1/(4*R) ≤ 1/64 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          refine (pow_exp (x := 1/(4*R)) (by norm_num) (by linarith) m).trans (le_of_eq ?_)
          congr 1; ring

end CorankLow
