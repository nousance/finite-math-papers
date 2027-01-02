module

public import Review.ExpansionSecondProof.Removal
public import Review.ExpansionSecondProof.RectRows
public import Review.ExpansionSecondProof.Distance

@[expose] public section

/-! # Constants for the rectangular test and the estimate at small orders -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Filter Topology
open scoped Classical Nat
open FiniteMath.Verification.ExpansionSwitch (mass weight)

/-- The cost of one rectangular test is small for large L and then large D. -/
theorem exists_rect_cost {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ D₀ : ℕ, ∀ D ≥ D₀,
    2 ≤ D ∧ L ! * 2 ^ L ≤ D ∧ rectCost a D L ≤ c := by
  let x := 16 / (a * c^2)
  have hx : 0 < x := by positivity
  refine ⟨⌈x⌉₊, fun L hL => ⟨max 2 (max (L ! * 2 ^ L) ⌈2/c⌉₊), fun D hD => ?_⟩⟩
  have h₁ : 2 ≤ D := (le_max_left _ _).trans hD
  have h₂ : L ! * 2 ^ L ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans hD)
  have h₃ : ⌈2/c⌉₊ ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans hD)
  refine ⟨h₁, h₂, ?_⟩
  have hD₀ : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have h₄ : 2/c ≤ D := (Nat.le_ceil _).trans (by exact_mod_cast h₃)
  have h₅ : 1/(D:ℝ) ≤ c/2 := by
    rw [div_le_iff₀ hc] at h₄
    rw [div_le_iff₀ hD₀]; linarith
  have h₆ : x ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hL)
  have h₇ : 4/c ≤ Real.sqrt (a * (L + 1 : ℕ)) := by
    apply Real.le_sqrt_of_sq_le
    have : 16 / (a*c^2) * a ≤ (L:ℝ) * a := mul_le_mul_of_nonneg_right h₆ ha.le
    have e : 16 / (a*c^2) * a = (4/c)^2 := by field_simp; norm_num
    rw [e] at this
    push_cast
    nlinarith
  have h₈ : 2 / Real.sqrt (a * (L + 1 : ℕ)) ≤ c/2 := by
    have hs : 0 < Real.sqrt (a * (L + 1 : ℕ)) := lt_of_lt_of_le (by positivity) h₇
    rw [div_le_iff₀ hc] at h₇
    rw [div_le_iff₀ hs]
    nlinarith
  unfold rectCost
  linarith

/-- The two estimates at small orders at one size. -/
theorem small_order_step {a G R β τ b : ℝ} {k L D m : ℕ} (hG2 : 2 ≤ G) (hG : G = Real.exp 20)
    (hk : 16 * G ≤ k) (hR : 1 ≤ R) (hβ : 0 < β) (hβ₁ : β ≤ 1/2) (hβa : 4 * β ≤ a)
    (hβ₂ : 2 * β * (k * R) ^ 2 ≤ Real.log 2) (h4G : 4 * G ≤ Real.exp (a * R ^ 2 / 2))
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hb₁ : b ≤ 1/100) (hb₂ : b ≤ β/100)
    (hLW : (k * R) ^ 2 < (L : ℝ) / 2) (hD2 : 2 ≤ D) (hDL : L ! * 2 ^ L ≤ D)
    (hnear : nearCost D τ ≤ Real.exp (-9)) (hnear₀ : 0 ≤ nearCost D τ) (hm : 100 ≤ m)
    {l : Fin (m+1) → Fin 5 → ℝ} (hl : ∀ j, Law (l j)) (hmild : ∀ j, Mild a (l j))
    {X : ℕ} (hX1 : 1 ≤ X) (hX : (X:ℝ) ≤ Real.exp (b * m)) :
    mass (weight fun _ : Fin m => weight l) (fun B => NoShort L B ∧ Near D X τ B) ≤
        Real.exp (-(4*m)) ∧
      mass (weight fun _ : Fin m => weight l) (fun B => NoShort L B ∧ BigAtom l D X B) ≤
        Real.exp (-(6*m)) := by
  have hl2 := log_two_gt
  have hl2' := log_two_lt
  have hG₀ : 0 < G := by linarith
  have hm100 : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith
  let r := m / 20
  have hrm : r ≤ m := Nat.div_le_self _ _
  have hr₁ : (m : ℝ) / 20 < r + 1 := by
    have : m < 20 * (m/20 + 1) := by omega
    have h : (m : ℝ) < 20 * ((m/20 : ℕ) + 1) := by exact_mod_cast this
    change (m : ℝ)/20 < ((m/20 : ℕ) : ℝ) + 1
    linarith
  have hr₂ : (r : ℝ) ≤ m/20 := Nat.cast_div_le
  have hX₀ : (0:ℝ) < X := by exact_mod_cast hX1
  have hrX : Real.log X < (r+1) * (β/4) := by
    have h₁ : Real.log X ≤ b * m := (Real.log_le_iff_le_exp hX₀).mpr hX
    have h₃ : (m : ℝ)/20 * (β/4) < (r+1) * (β/4) := mul_lt_mul_of_pos_right hr₁ (by positivity)
    have h₄ : b*m ≤ β/100 * m := mul_le_mul_of_nonneg_right hb₂ hm₀.le
    nlinarith [mul_pos hβ hm₀]
  have hX2 : (X : ℝ) ≤ Real.exp (1/100*m) :=
    hX.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb₁ hm₀.le))
  have hXpow (n : ℕ) : (X : ℝ)^n ≤ Real.exp (n * (1/100*m)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hX₀.le hX2 n
  have hpow2 (n : ℕ) (x : ℝ) (hx : (n : ℝ) * Real.log 2 ≤ x) : (2 : ℝ)^n ≤ Real.exp x := by
    rw [← Real.exp_log (show (0:ℝ) < 2^n by positivity), Real.log_pow]
    exact Real.exp_le_exp.mpr hx
  have hfirst : (X:ℝ)^3 * 2^(2*m+1) * (32^r * (2/G)^(m-r)) ≤ Real.exp (-(7*m)) := by
    have e₀ := hXpow 3
    have e₁ : (2 : ℝ)^(2*m+1) ≤ Real.exp (1.41*m) := by
      apply hpow2; push_cast; nlinarith
    have e₂ : (32 : ℝ)^r ≤ Real.exp (0.18*m) := by
      rw [show (32:ℝ) = 2^5 by norm_num, ← pow_mul]
      apply hpow2; push_cast; nlinarith
    have e₃ : (2/G)^(m-r) ≤ Real.exp (-(18*m)) := by
      have h₁ : 2/G = Real.exp (Real.log 2 - 20) := by
        rw [Real.exp_sub, Real.exp_log (by norm_num), hG]
      rw [h₁, ← Real.exp_natCast_mul]
      apply Real.exp_le_exp.mpr
      have h₂ : ((m - r : ℕ) : ℝ) = m - r := Nat.cast_sub hrm
      rw [h₂]
      nlinarith
    calc _ ≤ Real.exp ((3:ℕ) * (1/100*m)) * Real.exp (1.41*m) *
          (Real.exp (0.18*m) * Real.exp (-(18*m))) := by gcongr
      _ = Real.exp ((3:ℕ) * (1/100*m) + 1.41*m + (0.18*m + -(18*m))) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]
      _ ≤ _ := by apply Real.exp_le_exp.mpr; push_cast; linarith
  have hsecond : 3 * (X:ℝ)^2 * nearCost D τ ^ m ≤ 3 * Real.exp (-(8*m)) := by
    have e₀ := hXpow 2
    have e₁ : nearCost D τ ^ m ≤ Real.exp (-(9*m)) := by
      calc _ ≤ Real.exp (-9) ^ m := pow_le_pow_left₀ hnear₀ hnear m
        _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
    calc _ ≤ 3 * Real.exp ((2:ℕ) * (1/100*m)) * Real.exp (-(9*m)) := by gcongr
      _ = 3 * Real.exp ((2:ℕ) * (1/100*m) + -(9*m)) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr; push_cast; linarith
  constructor
  · refine (mass_small_order hG2 (by linarith) hβ hβ₁ h4G hk hβa hβ₂ hLW hD2 hDL hl hmild hrm hrX
      hτ hτ1).trans ((add_le_add hfirst hsecond).trans ?_)
    have h₁ : 4 * Real.exp (-(7*m)) ≤ Real.exp (-(4*m)) := by
      have : (4:ℝ) ≤ Real.exp (3*m) := by linarith [Real.add_one_le_exp (3*(m:ℝ))]
      calc 4 * Real.exp (-(7*m)) ≤ Real.exp (3*m) * Real.exp (-(7*m)) :=
            mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have h₂ : Real.exp (-(8*m)) ≤ Real.exp (-(7*m)) := Real.exp_le_exp.mpr (by linarith)
    linarith
  · exact (mass_bigAtom hG2 (by linarith) hβ hβ₁ h4G hk hβa hβ₂ hLW hD2 hDL hl hmild hrm hrX).trans
      (hfirst.trans (Real.exp_le_exp.mpr (by linarith)))

/-- The two estimates at small orders with constants depending on a only. -/
theorem small_order_window {a : ℝ} (ha : 0 < a) : ∃ τ > 0, ∃ b₀ > 0, ∃ L D : ℕ, 2 ≤ D ∧
    ∀ᶠ m : ℕ in atTop, ∀ l : Fin (m+1) → Fin 5 → ℝ, (∀ j, Law (l j)) → (∀ j, Mild a (l j)) →
      ∀ X : ℕ, 1 ≤ X → (X:ℝ) ≤ Real.exp (b₀ * m) →
        mass (weight fun _ : Fin m => weight l) (fun B => NoShort L B ∧ Near D X τ B) ≤
          Real.exp (-(4*m)) ∧
        mass (weight fun _ : Fin m => weight l) (fun B => NoShort L B ∧ BigAtom l D X B) ≤
          Real.exp (-(6*m)) := by
  have hl2 := log_two_gt
  have hl2' := log_two_lt
  set G := Real.exp 20 with hG
  have hG2 : 2 ≤ G := by linarith [Real.add_one_le_exp (20 : ℝ)]
  have hG₀ : 0 < G := by linarith
  let k := ⌈16 * G⌉₊
  have hk : 16 * G ≤ k := Nat.le_ceil _
  have hk₀ : (0 : ℝ) < k := by linarith
  let R : ℝ := 1 + 44/a
  have hR : 1 ≤ R := by have : 0 < 44/a := by positivity
                        linarith
  let W : ℝ := (k * R) ^ 2
  have hW : 0 < W := by positivity
  let β := min (1/2) (min (a/4) (Real.log 2 / (2 * W)))
  have hβ : 0 < β := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hβ₁ : β ≤ 1/2 := min_le_left _ _
  have hβa : 4 * β ≤ a := by
    have : β ≤ a/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hβ₂ : 2 * β * (k * R) ^ 2 ≤ Real.log 2 := by
    have h : β ≤ Real.log 2 / (2 * W) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    change 2 * β * W ≤ _
    linarith
  have h4G : 4 * G ≤ Real.exp (a * R ^ 2 / 2) := by
    have h₁ : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith
    have h₂ : 44 ≤ a * R := by
      have : a * (44/a) = 44 := by field_simp
      simp only [R]; nlinarith
    have h₃ : 22 ≤ a * R^2 / 2 := by nlinarith
    calc 4 * G ≤ Real.exp 2 * Real.exp 20 := mul_le_mul_of_nonneg_right h₁ hG₀.le
      _ = Real.exp 22 := by rw [← Real.exp_add]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr h₃
  let s := Real.exp (-10) / 128
  have hs : 0 < s := by positivity
  let τ := s ^ 2
  have hτ : 0 < τ := by positivity
  have hsτ : Real.sqrt τ = s := Real.sqrt_sq hs.le
  have hs1 : s ≤ 1 := by
    have : Real.exp (-10) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    simp only [s]; linarith
  have hτ1 : τ ≤ 1 := pow_le_one₀ hs.le hs1
  let b := min (1/100) (β/100)
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hb₁ : b ≤ 1/100 := min_le_left _ _
  have hb₂ : b ≤ β/100 := min_le_right _ _
  let L := ⌈2 * W⌉₊ + 1
  have hLW : (k * R) ^ 2 < (L : ℝ) / 2 := by
    have h₁ : 2 * W ≤ ⌈2 * W⌉₊ := Nat.le_ceil _
    have h₃ : (L : ℝ) = (⌈2 * W⌉₊ : ℝ) + 1 := by simp [L]
    change W < _
    rw [h₃]; linarith
  let D := max 2 (max (L ! * 2 ^ L) ⌈128 * Real.exp 10⌉₊)
  have hD2 : 2 ≤ D := le_max_left _ _
  have hDL : L ! * 2 ^ L ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD10 : 128 * Real.exp 10 ≤ D := by
    have h : ⌈128 * Real.exp 10⌉₊ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h)
  have hD₀ : (0 : ℝ) < D := by linarith [Real.exp_pos 10]
  have hnear : nearCost D τ ≤ Real.exp (-9) := by
    unfold nearCost
    rw [hsτ]
    have h₁ : 1 / (D : ℝ) ≤ s := by
      rw [div_le_iff₀ hD₀]
      have : s * (128 * Real.exp 10) = 1 := by
        simp only [s]; rw [Real.exp_neg]; field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_left hD10 hs.le
    calc 16 * Real.exp 1 * (1/D + 2 * s) ≤ 16 * Real.exp 1 * (3 * s) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = 48/128 * (Real.exp 1 * Real.exp (-10)) := by simp only [s]; ring
      _ = 48/128 * Real.exp (-9) := by rw [← Real.exp_add]; norm_num
      _ ≤ _ := by linarith [Real.exp_pos (-9)]
  have hnear₀ : 0 ≤ nearCost D τ := by unfold nearCost; positivity
  refine ⟨τ, hτ, b, hb, L, D, hD2, ?_⟩
  filter_upwards [eventually_ge_atTop 100] with m hm l hl hmild X hX1 hX
  exact small_order_step hG2 hG hk hR hβ hβ₁ hβa hβ₂ h4G hτ hτ1 hb₁ hb₂ hLW hD2 hDL hnear hnear₀
    hm hl hmild hX1 hX

/-- The rectangular test with constants. -/
theorem rect_window {a ξ A : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hξ' : ξ < 1) (hA : 0 < A) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ J : ℕ, ∀ᶠ m : ℕ in atTop, ∀ M N : ℕ,
      M ≤ m+J → m ≤ M+J → N ≤ m+J → ∀ l : Fin M → Fin N → Fin 5 → ℝ, (∀ i j, Law (l i j)) →
        (∀ i j, Mild a (l i j)) →
        mass (weight fun i : Fin M => weight (l i))
          (fun B => NoShort L B ∧ Narrow D ⌊(1-ξ)*m⌋₊ B) ≤ Real.exp (-(A*m)) := by
  let c := Real.exp (-((A+4)/ξ))
  obtain ⟨L₀, h⟩ := exists_rect_cost ha (show 0 < c from Real.exp_pos _)
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨D₀, h⟩ := h L hL
  refine ⟨D₀, fun D hD J => ?_⟩
  obtain ⟨hD2, hDL, hcost⟩ := h D hD
  have hc₀ := rectCost_nonneg a D L
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by have : 0 < (A+4)/ξ := by positivity
                                                  linarith)
  let E := Real.exp ((A+4)/ξ * J)
  filter_upwards [eventually_poly_le (2^(2*J) * (4*(J+1)^3) * E) 3 (show (0:ℝ) < 1 by norm_num)]
    with m hpoly M N h₁ h₂ h₃ l hl hm
  have hm₀ : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hJ₀ : (0:ℝ) ≤ J := Nat.cast_nonneg J
  refine (rect_test' ha hl hm (K := ⌊(1-ξ)*m⌋₊) hD2 hDL (hcost.trans hc1)).trans ?_
  have hK : (⌊(1-ξ)*m⌋₊ : ℝ) ≤ (1-ξ)*m := Nat.floor_le (mul_nonneg (by linarith) hm₀)
  have hMr : (m:ℝ) ≤ M + J := by exact_mod_cast h₂
  have hMr' : (M:ℝ) ≤ m + J := by exact_mod_cast h₁
  have hNr' : (N:ℝ) ≤ m + J := by exact_mod_cast h₃
  have g₁ : rectCost a D L ^ (M - ⌊(1-ξ)*m⌋₊) ≤ E * Real.exp (-((A+4)*m)) := by
    calc _ ≤ c ^ (M - ⌊(1-ξ)*m⌋₊) := pow_le_pow_left₀ hc₀ hcost _
      _ = Real.exp (((M - ⌊(1-ξ)*m⌋₊ : ℕ) : ℝ) * -((A+4)/ξ)) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp ((A+4)/ξ * J + -((A+4)*m)) := by
          apply Real.exp_le_exp.mpr
          have h₄ : ξ*m - J ≤ ((M - ⌊(1-ξ)*m⌋₊ : ℕ) : ℝ) := by
            have : ((M:ℝ) - (⌊(1-ξ)*m⌋₊:ℝ)) ≤ ((M - ⌊(1-ξ)*m⌋₊ : ℕ) : ℝ) := by
              rw [sub_le_iff_le_add]
              have h₇ : M ≤ (M - ⌊(1-ξ)*m⌋₊) + ⌊(1-ξ)*m⌋₊ := by omega
              exact_mod_cast h₇
            linarith
          have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (A+4)/ξ by positivity)
          have h₆ : (A+4)/ξ * (ξ*m - J) = (A+4)*m - (A+4)/ξ*J := by field_simp
          linarith
      _ = _ := Real.exp_add _ _
  have g₂ : (2:ℝ)^N * 2^M ≤ 2^(2*J) * Real.exp (2*m) := by
    calc (2:ℝ)^N * 2^M ≤ 2^(m+J) * 2^(m+J) := by
          apply mul_le_mul (pow_le_pow_right₀ (by norm_num) h₃)
            (pow_le_pow_right₀ (by norm_num) h₁) (by positivity) (by positivity)
      _ = 2^(2*J) * (2^m * 2^m) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h2 : (2:ℝ)^m ≤ Real.exp m := by
            calc (2:ℝ)^m ≤ Real.exp 1 ^ m := pow_le_pow_left₀ (by norm_num)
                  (by linarith [Real.add_one_le_exp (1:ℝ)]) m
              _ = _ := by rw [← Real.exp_natCast_mul, mul_one]
          calc (2:ℝ)^m * 2^m ≤ Real.exp m * Real.exp m := by gcongr
            _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have g₃ : 1 + (M:ℝ) * ((2 * N^2 : ℕ) : ℝ) ≤ 4*(J+1)^3 * ((m:ℝ)+1)^3 := by
    push_cast
    have hY : (1:ℝ) ≤ (J+1)*(m+1) := by nlinarith
    have hMY : (M:ℝ) ≤ (J+1)*(m+1) := by nlinarith [mul_nonneg hJ₀ hm₀]
    have hNY : (N:ℝ) ≤ (J+1)*(m+1) := by nlinarith [mul_nonneg hJ₀ hm₀]
    have h₄ : (N:ℝ)^2 ≤ ((J+1)*(m+1))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNY 2
    have h₅ : (M:ℝ) * (2 * N^2) ≤ ((J+1)*(m+1)) * (2 * ((J+1)*(m+1))^2) :=
      mul_le_mul hMY (by linarith) (by positivity) (by linarith)
    have h₆ : (1:ℝ) ≤ ((J+1)*(m+1))^3 := one_le_pow₀ hY
    calc _ ≤ ((J+1)*(m+1):ℝ)^3 + ((J+1)*(m+1)) * (2 * ((J+1)*(m+1))^2) := add_le_add h₆ h₅
      _ = 3 * ((J+1)*(m+1):ℝ)^3 := by ring
      _ ≤ 4 * ((J+1)*(m+1):ℝ)^3 := by nlinarith
      _ = _ := by ring
  rw [one_mul] at hpoly
  calc _ ≤ (2^(2*J) * Real.exp (2*m)) * (4*(J+1)^3 * ((m:ℝ)+1)^3) * (E * Real.exp (-((A+4)*m))) := by
        apply mul_le_mul (mul_le_mul g₂ g₃ (by positivity) (by positivity)) g₁
          (pow_nonneg hc₀ _) (by positivity)
    _ = (2^(2*J) * (4*(J+1)^3) * E * ((m:ℝ)+1)^3) * (Real.exp (2*m) * Real.exp (-((A+4)*m))) := by
        ring
    _ ≤ Real.exp m * (Real.exp (2*m) * Real.exp (-((A+4)*m))) :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = Real.exp (m + (2*m + -((A+4)*m))) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end FiniteMath.SecondTerm
end
