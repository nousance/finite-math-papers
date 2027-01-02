module

public import Review.SquaresFarProof.Fresh
public import Review.SquaresMainProof.Core

@[expose] public section

/-! # A fresh row is far from its share of the groups -/

noncomputable section
namespace SquaresFar
open Finset SquaresAt
open scoped Classical

/-- A row is far from another at threshold z. -/
def farLo (n : ℕ) (p z : ℝ) : ℝ := 2 * (p * (1 - p)) * n + 2 * z * (p * (1 - p)) * Real.sqrt (n * Real.log n)

lemma ham_update {n : ℕ} (x y : Fin n → Bool) (j : Fin n) (b : Bool) : ham (Function.update x j b) y ≤ ham x y + 1 ∧ ham x y ≤ ham (Function.update x j b) y + 1 := by
  have key : ∀ x' x'' : Fin n → Bool, (∀ i, i ≠ j → x' i = x'' i) → ham x' y ≤ ham x'' y + 1 := by
    intro x' x'' h
    unfold ham
    refine (card_le_card (t := insert j (univ.filter fun i => x'' i ≠ y i)) fun i hi => ?_).trans (card_insert_le _ _)
    by_cases e : i = j
    · rw [e]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, by rw [← h i e]; exact (mem_filter.1 hi).2⟩)
  exact ⟨key _ _ fun i hi => Function.update_of_ne hi _ _, key _ _ fun i hi => (Function.update_of_ne hi _ _).symm⟩

/-- The exponent of the likelihood ratio. -/
lemma expo {b n l r s κ Z ε η q z : ℝ} (b0 : 0 < b) (s0 : 0 < s) (l0 : 0 < l) (r0 : 0 < r) (z0 : 0 < z) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (η0 : 0 < η) (hs : η / 2 ≤ s)
    (hr : r ^ 2 * n = l) (hκ : κ = z + ε) (hZ : Z = z + 1) (hq : b * z ^ 2 / 2 + ε * (2 * b * Z + Z ^ 2 + 1) ≤ q)
    (sm : Z ^ 2 * b ^ 2 / (2 * l ^ 2) + 2 * (2 * Z * b / η) ^ 3 * r ≤ ε) :
    κ * r / s * b * (κ * r * s * n + ε / 4 * s * r * n) - (κ * r / s) ^ 2 / 2 * (s * (b * (s * n) - b * b * (s * n / l ^ 2)) - ε * s ^ 2 * n) + 2 * (n * (κ * r / s * b) ^ 3) ≤ q * l := by
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κZ : κ ≤ Z := by rw [hκ, hZ]; linarith
  have Z0 : 0 < Z := κ0.trans_le κZ
  have e : κ * r / s * b * (κ * r * s * n + ε / 4 * s * r * n) - (κ * r / s) ^ 2 / 2 * (s * (b * (s * n) - b * b * (s * n / l ^ 2)) - ε * s ^ 2 * n) + 2 * (n * (κ * r / s * b) ^ 3)
      = (r ^ 2 * n) * (b * κ ^ 2 / 2 + b * κ * ε / 4 + κ ^ 2 / 2 * (b ^ 2 / l ^ 2 + ε) + 2 * (κ * b / s) ^ 3 * r) := by
    field_simp; ring
  rw [e, hr, mul_comm q l]
  refine mul_le_mul_of_nonneg_left ?_ l0.le
  have a1 : b * κ ^ 2 / 2 ≤ b * z ^ 2 / 2 + ε * (b * Z) := by
    have : κ ^ 2 ≤ z ^ 2 + 2 * (ε * Z) := by rw [hκ, hZ]; nlinarith
    nlinarith
  have a2 : b * κ * ε / 4 ≤ ε * (b * Z) := by
    have : b * κ * ε ≤ b * Z * ε := by gcongr
    have : 0 < b * Z * ε := by positivity
    linarith
  have a3 : κ ^ 2 / 2 * (b ^ 2 / l ^ 2 + ε) ≤ Z ^ 2 * b ^ 2 / (2 * l ^ 2) + ε * Z ^ 2 := by
    calc _ ≤ Z ^ 2 / 2 * (b ^ 2 / l ^ 2 + ε) := by gcongr
      _ = Z ^ 2 * b ^ 2 / (2 * l ^ 2) + ε * Z ^ 2 / 2 := by field_simp
      _ ≤ _ := by have : 0 < ε * Z ^ 2 := by positivity
                  linarith
  have a4 : 2 * (κ * b / s) ^ 3 * r ≤ 2 * (2 * Z * b / η) ^ 3 * r := by
    have : κ * b / s ≤ 2 * Z * b / η := by
      calc _ ≤ Z * b / (η / 2) := by gcongr
        _ = _ := by field_simp
    gcongr
  linarith

set_option maxHeartbeats 1000000 in
/-- All numbers of the tilt. -/
lemma scales {η z q δ₂ : ℝ} {b : ℕ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (z0 : 0 < z) (b0 : 0 < b) (hq : b * z ^ 2 / 2 < q) (d0 : 0 < δ₂) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∃ (lam c w ν : ℝ) (T : ℕ), 0 < lam ∧ lam * b ≤ 1 / 2 ∧ 0 < w ∧ 0 < ν ∧
      c = lam * (p * (1 - p)) * (p * (1 - p) * n) ∧ lam * (p * (1 - p)) * (b * (p * (1 - p) * n / Real.log n ^ 2)) ≤ w / 2 ∧ lam * b ^ 3 * n ≤ ν / 2 ∧
      (b + 1) * (n / (w / 2) ^ 2) + n / (ν / (2 * b ^ 2)) ^ 2 ≤ δ₂ ∧
      lam * b * (c + w) - lam ^ 2 / 2 * (p * (1 - p) * (b * (p * (1 - p) * n) - b * b * (p * (1 - p) * n / Real.log n ^ 2)) - ν) + 2 * (n * (lam * b) ^ 3) ≤ q * Real.log n ∧
      p * (1 - p) * (lam ^ 2 * (b * b * (p * (1 - p) * n / Real.log n ^ 2))) ≤ δ₂ ∧ 4 * (n : ℝ) ≤ (T : ℝ) ^ 2 ∧ 0 < T ∧ 0 < p * (1 - p) * n / Real.log n ^ 2 ∧
      farLo n p z + T ≤ 2 * (p * (1 - p)) * n + 2 * c - 3 * w ∧ 2 * (p * (1 - p)) * n + 2 * c + 3 * w + T ≤ farLo n p (z + 2) := by
  have br : (1 : ℝ) ≤ b := by exact_mod_cast b0
  have bp : (0 : ℝ) < b := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = z + 1 := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; linarith
  have C0 : 0 < 2 * b * Z + Z ^ 2 + 1 := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 ((q - b * z ^ 2 / 2) / (2 * b * Z + Z ^ 2 + 1)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; exact lt_min one_pos (div_pos (by linarith) C0)
  have ε1 : ε ≤ 1 := hε ▸ min_le_left _ _
  have ε2 : b * z ^ 2 / 2 + ε * (2 * b * Z + Z ^ 2 + 1) ≤ q := by
    have : ε ≤ (q - b * z ^ 2 / 2) / (2 * b * Z + Z ^ 2 + 1) := hε ▸ min_le_right _ _
    rw [le_div_iff₀ C0] at this; linarith
  -- the small bound for r
  obtain ⟨a, ha⟩ : ∃ a, a = min (η / (4 * Z * b)) (min (ε * η ^ 3 / (16 * Z * b ^ 3)) (ε / (4 * (2 * Z * b / η) ^ 3))) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  -- the large bound for l
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + 8 * b * Z / ε + Z ^ 2 * b ^ 2 / ε + Z ^ 2 * b ^ 2 / δ₂ + 512 * (b + 1) / (ε ^ 2 * η ^ 2 * δ₂) + 128 * b ^ 4 / (ε ^ 2 * η ^ 4 * δ₂) + 36 / (ε ^ 2 * η ^ 2) := ⟨_, rfl⟩
  obtain ⟨n₁, H1⟩ := MarginGood.log_small (show 0 < a ^ 2 by positivity)
  refine ⟨max n₁ ⌈Real.exp A⌉₊, fun n hn p p1 p2 => ?_⟩
  have nA : Real.exp A ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have nr : (0 : ℝ) < n := (Real.exp_pos _).trans_le nA
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  have lA : A ≤ l := by rw [hl, Real.le_log_iff_exp_le nr]; exact nA
  have ln : l ≤ n := by rw [hl]; linarith [Real.log_le_sub_one_of_pos nr]
  have lr : l ≤ a ^ 2 * n := by rw [hl]; linarith [H1 n ((le_max_left _ _).trans hn)]
  have q1 : 0 < 8 * b * Z / ε := by positivity
  have q2 : 0 < Z ^ 2 * b ^ 2 / ε := by positivity
  have q3 : 0 < Z ^ 2 * b ^ 2 / δ₂ := by positivity
  have q4 : 0 < 512 * (b + 1) / (ε ^ 2 * η ^ 2 * δ₂) := by positivity
  have q5 : 0 < 128 * b ^ 4 / (ε ^ 2 * η ^ 4 * δ₂) := by positivity
  have q6 : 0 < 36 / (ε ^ 2 * η ^ 2) := by positivity
  have l1 : 1 ≤ l := by linarith
  have l2 : 8 * b * Z / ε ≤ l := by linarith
  have l3 : Z ^ 2 * b ^ 2 / ε ≤ l := by linarith
  have l4 : Z ^ 2 * b ^ 2 / δ₂ ≤ l := by linarith
  have l5 : 512 * (b + 1) / (ε ^ 2 * η ^ 2 * δ₂) ≤ l := by linarith
  have l6 : 128 * b ^ 4 / (ε ^ 2 * η ^ 4 * δ₂) ≤ n := by linarith
  have l7 : 36 / (ε ^ 2 * η ^ 2) ≤ l := by linarith
  have l0 : 0 < l := by linarith
  have ll : l ≤ l ^ 2 := by nlinarith
  clear lA nA hA q1 q2 q3 q4 q5 q6
  unfold farLo
  rw [← hl]
  have p0 : 0 < p := by linarith
  have p3 : p < 1 := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = p * (1 - p) := ⟨_, rfl⟩
  have sη : η / 2 ≤ s := by rw [hs]; nlinarith
  have s0 : 0 < s := by linarith
  have s1 : s ≤ 1 := by rw [hs]; nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (l / n) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have r2 : r ^ 2 * n = l := by rw [hr, Real.sq_sqrt (by positivity)]; field_simp
  have ra : r ≤ a := by
    rw [hr, Real.sqrt_le_left a0.le, div_le_iff₀ nr]; exact lr
  have ra1 := ra.trans (ha ▸ min_le_left _ _)
  have ra2 := ra.trans (ha ▸ (min_le_right _ _).trans (min_le_left _ _))
  have ra3 := ra.trans (ha ▸ (min_le_right _ _).trans (min_le_right _ _))
  have R : Real.sqrt (n * l) = r * n := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    rw [← r2]; ring
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = z + ε := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κZ : κ ≤ Z := by rw [hκ, hZ]; linarith
  obtain ⟨lam, hlam⟩ : ∃ x, x = κ * r / s := ⟨_, rfl⟩
  have lam0 : 0 < lam := by rw [hlam]; positivity
  have lamZ : lam ≤ 2 * Z * r / η := by
    rw [hlam]
    calc _ ≤ Z * r / (η / 2) := by gcongr
      _ = _ := by field_simp
  have lb : lam * b ≤ 1 / 2 := by
    calc _ ≤ 2 * Z * r / η * b := by gcongr
      _ ≤ 2 * Z * (η / (4 * Z * b)) / η * b := by gcongr
      _ = _ := by field_simp; norm_num
  obtain ⟨c, hc⟩ : ∃ c, c = κ * r * s * n := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ε / 4 * s * r * n := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = ε * s ^ 2 * n := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = s * n / l ^ 2 := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have ν0 : 0 < ν := by rw [hν]; positivity
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have num1 : lam * s * (b * ρ) ≤ w / 2 := by
    have e : lam * s * (b * ρ) = (κ * b / l ^ 2) * (s * r * n) := by rw [hlam, hρ]; field_simp
    have : κ * b / l ^ 2 ≤ ε / 8 := by
      rw [div_le_iff₀ ε0] at l2
      rw [div_le_iff₀ (by positivity)]
      calc κ * b ≤ Z * b := by gcongr
        _ ≤ ε / 8 * l := by linarith
        _ ≤ _ := by gcongr
    rw [e, hw]
    calc _ ≤ ε / 8 * (s * r * n) := by gcongr
      _ = _ := by ring
  have num2 : lam * b ^ 3 * n ≤ ν / 2 := by
    rw [hν]
    have : lam * b ^ 3 ≤ ε * s ^ 2 / 2 := by
      calc _ ≤ 2 * Z * r / η * b ^ 3 := by gcongr
        _ ≤ 2 * Z * (ε * η ^ 3 / (16 * Z * b ^ 3)) / η * b ^ 3 := by gcongr
        _ = ε * (η / 2) ^ 2 / 2 := by field_simp; norm_num
        _ ≤ _ := by gcongr
    calc _ ≤ ε * s ^ 2 / 2 * n := by gcongr
      _ = _ := by ring
  have num3 : (b + 1) * (n / (w / 2) ^ 2) + n / (ν / (2 * b ^ 2)) ^ 2 ≤ δ₂ := by
    have e1 : (b + 1) * (n / (w / 2) ^ 2) = 64 * (b + 1) / (ε ^ 2 * s ^ 2 * l) := by rw [hw, ← r2]; field_simp; norm_num
    have e2 : n / (ν / (2 * b ^ 2)) ^ 2 = 4 * b ^ 4 / (ε ^ 2 * s ^ 4 * n) := by rw [hν]; field_simp; norm_num
    have b1 : 64 * (b + 1) / (ε ^ 2 * s ^ 2 * l) ≤ δ₂ / 2 := by
      rw [div_le_iff₀ (by positivity)] at l5 ⊢
      calc 64 * ((b : ℝ) + 1) ≤ l * (ε ^ 2 * η ^ 2 * δ₂) / 8 := by linarith
        _ = δ₂ / 2 * (ε ^ 2 * (η / 2) ^ 2 * l) := by ring
        _ ≤ _ := by gcongr
    have b2 : 4 * b ^ 4 / (ε ^ 2 * s ^ 4 * n) ≤ δ₂ / 2 := by
      rw [div_le_iff₀ (by positivity)] at l6 ⊢
      calc 4 * (b : ℝ) ^ 4 ≤ n * (ε ^ 2 * η ^ 4 * δ₂) / 32 := by linarith
        _ = δ₂ / 2 * (ε ^ 2 * (η / 2) ^ 4 * n) := by ring
        _ ≤ _ := by gcongr
    rw [e1, e2]; linarith
  have num4 : lam * b * (c + w) - lam ^ 2 / 2 * (s * (b * (s * n) - b * b * ρ) - ν) + 2 * (n * (lam * b) ^ 3) ≤ q * l := by
    rw [hlam, hc, hw, hν, hρ]
    refine expo (Z := Z) (η := η) (z := z) (ε := ε) bp s0 l0 r0 z0 ε0 ε1 hη sη r2 hκ hZ ε2 ?_
    have a1 : Z ^ 2 * b ^ 2 / (2 * l ^ 2) ≤ ε / 2 := by
      rw [div_le_iff₀ ε0] at l3
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ l * ε := l3
        _ ≤ l ^ 2 * ε := by gcongr
        _ = _ := by ring
    have a2 : 2 * (2 * Z * b / η) ^ 3 * r ≤ ε / 2 := by
      have t0 : 0 < (2 * Z * b / η) ^ 3 := by positivity
      rw [le_div_iff₀ (by positivity)] at ra3
      linarith
    linarith
  have num5 : s * (lam ^ 2 * (b * b * ρ)) ≤ δ₂ := by
    have e : s * (lam ^ 2 * (b * b * ρ)) = κ ^ 2 * b ^ 2 / l * ((r ^ 2 * n) / l) := by rw [hlam, hρ]; field_simp
    rw [e, r2, div_self l0.ne', mul_one, div_le_iff₀ l0]
    rw [div_le_iff₀ d0] at l4
    calc _ ≤ Z ^ 2 * b ^ 2 := by gcongr
      _ ≤ _ := by linarith
  -- the steps between the weights
  obtain ⟨T, hT⟩ : ∃ T, T = ⌈2 * Real.sqrt n⌉₊ := ⟨_, rfl⟩
  have n1 : (1 : ℝ) ≤ n := l1.trans ln
  have sn1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 n1
  have T1 : 2 * Real.sqrt n ≤ T := hT ▸ Nat.le_ceil _
  have T2 : (T : ℝ) ≤ 3 * Real.sqrt n := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.sqrt n by positivity)
    rw [← hT] at this; linarith
  have rn : r * n = Real.sqrt l * Real.sqrt n := by rw [← R, mul_comm, Real.sqrt_mul l0.le]
  have big : 6 ≤ ε * η * Real.sqrt l := by
    have : 36 ≤ l * (ε ^ 2 * η ^ 2) := by rwa [div_le_iff₀ (by positivity)] at l7
    have h := Real.sqrt_le_sqrt this
    rw [Real.sqrt_mul l0.le, show ε ^ 2 * η ^ 2 = (ε * η) ^ 2 by ring, Real.sqrt_sq (by positivity), show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    linarith
  have T3 : (T : ℝ) ≤ ε * (s * r * n) := by
    calc (T : ℝ) ≤ 3 * Real.sqrt n := T2
      _ ≤ (ε * η * Real.sqrt l) / 2 * Real.sqrt n := by gcongr; linarith
      _ = ε * (η / 2 * (r * n)) := by rw [rn]; ring
      _ ≤ ε * (s * (r * n)) := by gcongr
      _ = _ := by ring
  have srn : 0 < s * r * n := by positivity
  rw [← hs, R, ← hρ]
  have c1 : c = z * (s * r * n) + ε * (s * r * n) := by rw [hc, hκ]; ring
  have w1 : w = ε * (s * r * n) / 4 := by rw [hw]; ring
  have εs : ε * (s * r * n) ≤ s * r * n := mul_le_of_le_one_left srn.le ε1
  have e1 : 2 * z * s * (r * n) = 2 * (z * (s * r * n)) := by ring
  have e2 : 2 * (z + 2) * s * (r * n) = 2 * (z * (s * r * n)) + 4 * (s * r * n) := by ring
  refine ⟨lam, c, w, ν, T, lam0, lb, w0, ν0, by rw [hc, hlam]; field_simp, num1, num2, num3, num4, num5, ?_, ?_, ρ0, ?_, ?_⟩
  · have := Real.sq_sqrt nr.le
    calc 4 * (n : ℝ) = (2 * Real.sqrt n) ^ 2 := by rw [mul_pow, this]; norm_num
      _ ≤ _ := by gcongr
  · have : (0 : ℝ) < T := by linarith
    exact_mod_cast this
  · rw [e1]; linarith
  · rw [e2]; linarith

theorem fresh_rare {η z q δ : ℝ} {b : ℕ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (z0 : 0 < z) (b0 : 0 < b) (hq : b * z ^ 2 / 2 < q) (δ0 : 0 < δ) :
    ∃ δ₁ > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ d : ℕ, (d : ℝ) = p * n → ∀ (G : Type) [Fintype G] (y : G → Fin b → Fin n → Bool) (K : ℝ),
      0 < Fintype.card G → (∀ g i, ones (y g i) = d) → (∀ g i i', i ≠ i' → |inn p (y g i) (y g i')| ≤ p * (1 - p) * n / Real.log n ^ 2) →
      (∀ g, (#{g' | ∃ i i', p * (1 - p) * n / Real.log n ^ 2 < |inn p (y g i) (y g' i')|} : ℝ) ≤ K) → K * Real.exp (q * Real.log n) ≤ δ₁ * Fintype.card G →
      frac d (fun x => (#{g | ∀ i, farLo n p z ≤ ham x (y g i) ∧ ham x (y g i) ≤ farLo n p (z + 2)} : ℝ) < Fintype.card G / (2 * Real.exp (q * Real.log n))) ≤ δ := by
  obtain ⟨δ₂, hδ₂⟩ : ∃ x, x = min 1 (δ / 40) := ⟨_, rfl⟩
  have d0 : 0 < δ₂ := by rw [hδ₂]; positivity
  have d1 : δ₂ ≤ 1 := hδ₂ ▸ min_le_left _ _
  have d2 : δ₂ ≤ δ / 40 := hδ₂ ▸ min_le_right _ _
  obtain ⟨n₀, H⟩ := scales (δ₂ := δ₂) hη hη1 z0 b0 hq d0
  refine ⟨δ₂, d0, n₀, fun n hn p p1 p2 d hd G _ y K hG wy corr hK hKe => ?_⟩
  obtain ⟨lam, c, w, ν, T, lam0, lb, w0, ν0, hc, num1, num2, num3, num4, num5, T1, T0, ρ0, f1, f2⟩ := H n hn p p1 p2
  clear H
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = p * (1 - p) * n / Real.log n ^ 2 := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.exp (q * Real.log n) := ⟨_, rfl⟩
  obtain ⟨lo, hlo⟩ : ∃ x, x = farLo n p z := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ x, x = farLo n p (z + 2) := ⟨_, rfl⟩
  rw [← hρ] at corr num1 num4 num5 ρ0
  simp only [← hρ] at hK
  rw [← hΛ] at hKe ⊢
  rw [← hlo] at f1 ⊢
  rw [← hhi] at f2 ⊢
  have p0 : 0 < p := by linarith
  have p3 : p < 1 := by linarith
  have wy' : ∀ g i, (ones (y g i) : ℝ) = p * n := fun g i => by rw [wy, hd]
  have s0 : 0 < p * (1 - p) := mul_pos p0 (by linarith)
  -- independent bits
  have sh := share (G := G) (n := n) p0.le p3.le (fun g j => lam * V p (y g) j) (fun g j => by
      rw [abs_mul, abs_of_pos lam0]
      exact (mul_le_mul_of_nonneg_left (V_le p0.le p3.le (y g) j) lam0.le).trans (by linarith)) (fun g => Hit p (y g) c w ν)
    (δ := δ₂) (Λ := Λ) (K := K) d0.le d1 (hΛ ▸ Real.exp_pos _) hG
    (fun g => (miss (b := b) p0.le p3.le lam0.le (by linarith) (wy' g) ρ0.le (corr g) w0 ν0 b0 hc num1 num2).trans num3)
    (fun g x hx => (hit_Lr p0.le p3.le lam0.le lb (wy' g) ρ0.le (corr g) hx).trans (hΛ ▸ Real.exp_le_exp.2 num4))
    (fun g => le_trans (Nat.cast_le.2 (card_le_card fun g' hg' => mem_filter.2 ⟨mem_univ _, ?_⟩)) (hK g)) hKe
  swap
  · have hg' := (mem_filter.1 hg').2
    by_contra hno
    push Not at hno
    refine hg' ?_
    refine le_trans ?_ num5
    have e : ∑ j, lam * V p (y g) j * (lam * V p (y g') j) = lam ^ 2 * ∑ i, ∑ i', inn p (y g i) (y g' i') := by
      rw [← V_V, mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [e]
    have : ∑ i, ∑ i', inn p (y g i) (y g' i') ≤ b * b * ρ := by
      calc _ ≤ ∑ _i : Fin b, ∑ _i' : Fin b, ρ := sum_le_sum fun i _ => sum_le_sum fun i' _ => (le_abs_self _).trans (hno i i')
        _ = _ := by simp; ring
    gcongr
  have sl := slice (n := n) p0 p3 (d := d) (T := T) hd T1 T0
    (fun t x => (#{g | ∀ i, lo + t ≤ ham x (y g i) ∧ ham x (y g i) + t ≤ hi} : ℝ) < Fintype.card G / (2 * Λ))
    (fun t x j b' h => lt_of_le_of_lt (Nat.cast_le.2 (card_le_card fun g hg => mem_filter.2 ⟨mem_univ _, fun i => by
      obtain ⟨h1, h2⟩ := (mem_filter.1 hg).2 i
      obtain ⟨u1, u2⟩ := ham_update x (y g i) j b'
      have u1 : (ham (Function.update x j b') (y g i) : ℝ) ≤ ham x (y g i) + 1 := by exact_mod_cast u1
      have u2 : (ham x (y g i) : ℝ) ≤ ham (Function.update x j b') (y g i) + 1 := by exact_mod_cast u2
      push_cast at h1 h2
      exact ⟨by linarith, by linarith⟩⟩)) h)
    (fun t x h => lt_of_le_of_lt (Nat.cast_le.2 (card_le_card fun g hg => mem_filter.2 ⟨mem_univ _, fun i => by
      obtain ⟨h1, h2⟩ := (mem_filter.1 hg).2 i
      push_cast at h1 h2
      exact ⟨by linarith, by linarith⟩⟩)) h)
  simp only [Nat.cast_zero, add_zero] at sl
  refine sl.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun x _ => ?_) sh) (by norm_num)) (by linarith : 2 * (20 * δ₂) ≤ δ)
  have wt0 := wt_nonneg p0.le p3.le x
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    refine h2 (lt_of_le_of_lt (Nat.cast_le.2 (card_le_card fun g hg => mem_filter.2 ⟨mem_univ _, fun i => ?_⟩)) h1)
    obtain ⟨g1, g2, -⟩ := (mem_filter.1 hg).2
    have g1 := abs_le.1 (g1 i)
    have hh := ham_eq p x (y g i)
    rw [sum_xi p (y g i), wy', sub_self, add_zero] at hh
    have g3 : |(1 - 2 * p) * ∑ j, xi p (x j)| ≤ w := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)).trans g2
    have g3 := abs_le.1 g3
    constructor <;> linarith [g1.1, g1.2, g3.1, g3.2]
  · exact wt0
  · exact le_rfl

end SquaresFar
