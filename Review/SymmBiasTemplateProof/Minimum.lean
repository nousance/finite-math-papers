module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Minimising `A h + B / h` over the integers `1 ≤ h ≤ t` -/

noncomputable section
namespace FiniteMath.SymmBias

/-- The minimum is `Q + 2 √(A B)` up to a constant times `n`. -/
theorem min_bound (K L a₁ a₂ b₂ : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (ha : 0 < a₁) (hb : 0 ≤ b₂)
    (ha2 : 0 ≤ a₂) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (n t : ℕ) (Q A B I : ℝ) (c : ℕ → ℝ), 1 ≤ t → t ≤ n → n ≤ 2*t →
      a₁*n ≤ A → A ≤ a₂*n → 0 ≤ B → B ≤ b₂*n^2 →
      (∀ h : ℕ, 1 ≤ h → h ≤ t → Q + A*h + B/h - K*n - L*h^2 ≤ c h) →
      (∀ h : ℕ, 1 ≤ h → h ≤ t → Q + A/2*h - K*n ≤ c h) →
      (∀ h : ℕ, 1 ≤ h → h ≤ t → c h ≤ Q + A*h + B/h + K*n + L*h^2) →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ t ∧ c h = I) → (∀ h : ℕ, 1 ≤ h → h ≤ t → I ≤ c h) →
      |I - (Q + 2*√(A*B))| ≤ K'*n := by
  let β : ℝ := √(b₂/a₁)
  let H : ℝ := 4*√(a₂*b₂)/a₁
  let m : ℝ := 4*(β+1)^2
  have β0 : 0 ≤ β := Real.sqrt_nonneg _
  have H0 : 0 ≤ H := by positivity
  have m0 : 0 ≤ m := by positivity
  let K' : ℝ := K + L*H^2 + (a₂ + K + L*(β+1)^2) + (a₂ + b₂*m + K + L)
  refine ⟨K', by positivity, ?_⟩
  intro n t Q A B I c ht htn hnt hA1 hA2 hB1 hB2 lo1 lo2 up hI hmin
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast ht.trans htn
  have n0 : (0:ℝ) < n := by linarith
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have sn : √(n:ℝ)^2 = n := Real.sq_sqrt n0.le
  have sn1 : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.2 n1
  have sAB : √(A*B) ≤ √(a₂*b₂)*(n*√n) := by
    have : √(a₂*b₂)*(n*√(n:ℝ)) = √((a₂*b₂)*(n^2*n)) := by
      rw [Real.sqrt_mul (show 0 ≤ a₂*b₂ by positivity) ((n:ℝ)^2*n),
        Real.sqrt_mul (show (0:ℝ) ≤ (n:ℝ)^2 by positivity), Real.sqrt_sq n0.le]
    rw [this]
    refine Real.sqrt_le_sqrt ?_
    calc A*B ≤ (a₂*n)*(b₂*n^2) := mul_le_mul hA2 hB2 hB1 (by positivity)
      _ = _ := by ring
  have pn : 0 ≤ (n:ℝ) := n0.le
  have parts : K'*n = K*n + L*H^2*n + (a₂ + K + L*(β+1)^2)*n + (a₂ + b₂*m + K + L)*n := by
    simp only [K']; ring
  have q1 : 0 ≤ L*H^2*n := by positivity
  have q2 : 0 ≤ (a₂ + K + L*(β+1)^2)*n := by positivity
  have q3 : 0 ≤ (a₂ + b₂*m + K + L)*n := by positivity
  have q4 : 0 ≤ K*n := by positivity
  rw [abs_le]
  constructor
  · obtain ⟨h, h1, h2, rfl⟩ := hI
    have hh : (1:ℝ) ≤ h := by exact_mod_cast h1
    have hh0 : (0:ℝ) < h := by linarith
    by_cases hs : (h:ℝ) ≤ H*√n
    · have l := lo1 h h1 h2
      have amgm : 2*√(A*B) ≤ A*h + B/h := by
        have e : √(A*B) = √(A*h)*√(B/h) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
        have e1 := Real.sq_sqrt (by positivity : 0 ≤ A*h)
        have e2 := Real.sq_sqrt (by positivity : 0 ≤ B/h)
        rw [e]
        nlinarith [sq_nonneg (√(A*h) - √(B/h))]
      have : L*(h:ℝ)^2 ≤ L*H^2*n := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hL
        calc (h:ℝ)^2 ≤ (H*√n)^2 := pow_le_pow_left₀ hh0.le hs 2
          _ = _ := by rw [mul_pow, sn]
      linarith
    · push Not at hs
      have l := lo2 h h1 h2
      have : 2*√(A*B) ≤ A/2*h := by
        have e1 : a₁*n/2*(H*√n) ≤ A/2*h := by
          refine mul_le_mul (by linarith) hs.le (by positivity) (by positivity)
        have e2 : a₁*n/2*(H*√n) = 2*(√(a₂*b₂)*(n*√n)) := by
          simp only [H]; field_simp; ring
        linarith
      linarith
  · by_cases big : m ≤ n
    · let x : ℝ := √(B/A)
      have x0 : 0 ≤ x := Real.sqrt_nonneg _
      have hx : x ≤ β*√n := by
        simp only [x, β]
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        rw [div_le_iff₀ A0]
        calc B ≤ b₂*n^2 := hB2
          _ = b₂/a₁*n*(a₁*n) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hA1 (by positivity)
      let h : ℕ := ⌊x⌋₊ + 1
      have hl : x ≤ h := by simp only [h]; push_cast; exact (Nat.lt_floor_add_one x).le
      have hu : (h:ℝ) ≤ x + 1 := by simp only [h]; push_cast; linarith [Nat.floor_le x0]
      have hh0 : (0:ℝ) < h := by simp only [h]; positivity
      have hu2 : (h:ℝ) ≤ (β+1)*√n := by nlinarith
      have hht : h ≤ t := by
        have e1 : 2*(β+1) ≤ √(n:ℝ) := by
          refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) big); simp only [m]; ring
        have e2 : 2*((β+1)*√n) ≤ (n:ℝ) := by
          calc 2*((β+1)*√n) = (2*(β+1))*√n := by ring
            _ ≤ √n*√n := mul_le_mul_of_nonneg_right e1 (by positivity)
            _ = n := by rw [← sq, sn]
        have e3 : (n:ℝ) ≤ 2*t := by exact_mod_cast hnt
        have : (h:ℝ) ≤ t := by linarith
        exact_mod_cast this
      have u := (hmin h (Nat.le_add_left _ _) hht).trans (up h (Nat.le_add_left _ _) hht)
      have Ax : A*x = √(A*B) := by
        have : A*x = √(A^2*(B/A)) := by
          rw [Real.sqrt_mul (show 0 ≤ A^2 by positivity), Real.sqrt_sq A0.le]
        rw [this]; congr 1; field_simp
      have e1 : A*h ≤ √(A*B) + a₂*n := by nlinarith
      have e2 : B/h ≤ √(A*B) := by
        rw [div_le_iff₀ hh0]
        have : √(A*B)*x = B := by
          rw [← Ax]
          have : x*x = B/A := Real.mul_self_sqrt (by positivity)
          rw [mul_assoc, this]; field_simp
        calc B = √(A*B)*x := this.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)
      have e3 : L*(h:ℝ)^2 ≤ L*(β+1)^2*n := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hL
        calc (h:ℝ)^2 ≤ ((β+1)*√n)^2 := pow_le_pow_left₀ hh0.le hu2 2
          _ = _ := by rw [mul_pow, sn]
      have : (a₂ + K + L*(β+1)^2)*n = a₂*n + K*n + L*(β+1)^2*n := by ring
      linarith
    · push Not at big
      have u := (hmin 1 le_rfl ht).trans (up 1 le_rfl ht)
      have s0 := Real.sqrt_nonneg (A*B)
      have e1 : B ≤ b₂*m*n := by
        calc B ≤ b₂*n^2 := hB2
          _ = b₂*n*n := by ring
          _ ≤ b₂*m*n := by gcongr
      have : (a₂ + b₂*m + K + L)*n = a₂*n + b₂*m*n + K*n + L*n := by ring
      have : L ≤ L*n := by nlinarith
      norm_num at u
      linarith

end FiniteMath.SymmBias
