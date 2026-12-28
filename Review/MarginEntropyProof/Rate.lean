module

public import Review.MarginEntropyProof.Thick
public import Review.MarginLowRankProof.Answer
public import Review.MarginCostProof.Local
public import Review.MarginCostProof.Exact

@[expose] public section

/-! # The rate theorem at proportional deficiency

Paper 8, Section 11, after Theorem 11.1: the upper bound of Theorem 1.1 for k at least a
fixed fraction of m. -/

noncomputable section
namespace MarginEntropy
open Finset
open scoped Classical

/-- One ordered line with density p has probability exp(-nH). -/
lemma line_weight {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {n a : ℕ} (an : a ≤ n) (ha : (a : ℝ) = p * n) :
    p ^ a * (1 - p) ^ (n - a) = Real.exp (-(n * Real.binEntropy p)) := by
  have q0 : 0 < 1 - p := by linarith
  rw [← Real.exp_log (pow_pos p0 a), ← Real.exp_log (pow_pos q0 (n - a)), ← Real.exp_add, Real.log_pow, Real.log_pow,
    Nat.cast_sub an, entropy_eq, ha]
  congr 1; ring

lemma central_eq {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {n a : ℕ} (n0 : 0 < n) (an : a ≤ n) (ha : (a : ℝ) = p * n) :
    MarginCost.central n a = n.choose a * Real.exp (-(n * Real.binEntropy p)) := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have e1 : (a : ℝ) / n = p := by rw [ha]; field_simp
  have e2 : ((n - a : ℕ) : ℝ) / n = 1 - p := by rw [Nat.cast_sub an, ha]; field_simp
  unfold MarginCost.central
  rw [e1, e2, mul_assoc, line_weight p0 p1 an ha]

lemma central_crude {η : ℝ} (hη : 0 < η) : ∃ N₀ : ℕ, ∀ n a : ℕ, N₀ ≤ n → 1 ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → (a : ℝ) = p * n →
    Real.exp (-(1 + 2 * √n)) ≤ MarginCost.central n a := by
  obtain ⟨N₀, h0⟩ := MarginCost.central_rate hη one_pos
  refine ⟨N₀, fun n a hn n1 p p1 p2 ha => ?_⟩
  have nr : (0 : ℝ) < n := by exact_mod_cast n1
  have C := h0 n a hn (by rw [ha]; gcongr) (by rw [ha]; gcongr)
  have pe : (a : ℝ) / n = p := by rw [ha]; field_simp
  rw [pe] at C
  refine le_trans ?_ C
  have W := MarginCost.width_pos hη p1 p2 n1
  have Wle : MarginCost.width p n ≤ Real.exp (2 * √n) := by
    have h1 : MarginCost.width p n ≤ 2 * √n := by
      unfold MarginCost.width
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt nr.le]
      have : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      have hπ := Real.pi_le_four
      have h2 : Real.pi * (p * (1 - p)) ≤ 4 * (1 / 4) := mul_le_mul hπ this (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      nlinarith
    linarith [Real.add_one_le_exp (2 * √(n : ℝ))]
  rw [neg_add, Real.exp_add, Real.exp_neg (2 * √(n : ℝ))]
  gcongr

theorem rate_large {η ε c₁ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) (hc : 0 < c₁) :
    ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ k : ℕ, 1 ≤ k → k ≤ m → c₁ * m ≤ k →
        MarginLowRank.Answer.pr m n a c (fun Y => k ≤ MarginLowRank.Answer.deficiency Y) ≤
          (n.choose a : ℝ) ^ (-((1 - ε) * k)) := by
  set e₁ : ℝ := min ε 1 with he₁
  have e0 : 0 < e₁ := by positivity
  set ε₃ : ℝ := e₁ * c₁ * (2 * η ^ 2) with hε₃
  have ε30 : 0 < ε₃ := by positivity
  obtain ⟨ν, ν0, m₁, H⟩ := entropy hη hη1 (half_pos ε30)
  obtain ⟨m₂, hc2⟩ := central_crude hη
  obtain ⟨m₃, hm₃⟩ := exists_nat_ge ((12 / ε₃) ^ 2)
  refine ⟨max (max m₁ m₂) (max m₃ 1), fun m n hm mn p p1 p2 a c ha hc' k k1 km ck => ?_⟩
  have m1 : 1 ≤ m := by omega
  have p0 : 0 < p := by linarith
  have p1' : p < 1 := by linarith
  have mr : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have mnr : (m : ℝ) ≤ n := by exact_mod_cast mn
  have nr : (1 : ℝ) ≤ n := mr.trans mnr
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have an : a < n := by
    have : (a : ℝ) < n := by rw [ha]; nlinarith
    exact_mod_cast this
  have a0 : 0 < a := by
    have : (0 : ℝ) < a := by rw [ha]; positivity
    exact_mod_cast this
  have cm : c < m := by
    have : (c : ℝ) < m := by rw [hc']; nlinarith
    exact_mod_cast this
  set h := Real.binEntropy p with hh
  have h0 := entropy_lower hη p1 p2
  -- the number of regular tables
  have R₀ : ∀ Y : Fin m → Fin n → Bool, MarginCost.HasSums Y (fun _ => a) (fun _ => c) ↔ MarginLowRank.Answer.Regular a c Y := by
    intro Y
    have t : ∀ x : Bool, x.toNat = if x = true then 1 else 0 := by decide
    unfold MarginCost.HasSums MarginLowRank.Answer.Regular
    simp only [t, sum_boole, Nat.cast_id]
  have cnt : MarginCost.count m a (fun _ : Fin n => c) =
      #{Y : Fin m → Fin n → Bool | MarginLowRank.Answer.Regular a c Y} := by
    unfold MarginCost.count
    simp only [R₀]
    rw [sum_boole]
  have L := MarginCost.count_lower a0 an m (fun _ : Fin n => c) (fun _ => cm.le) (by
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have : ((n * c : ℕ) : ℝ) = (a * m : ℕ) := by push_cast; rw [ha, hc']; ring
    exact_mod_cast this)
  rw [cnt, prod_const, card_univ, Fintype.card_fin] at L
  have C1 := hc2 n a (by omega) (by omega) p p1 p2 ha
  have C2 := hc2 m c (by omega) m1 p p1 p2 hc'
  have ch : ((m.choose c : ℕ) : ℝ) = MarginCost.central m c * Real.exp (m * h) := by
    rw [central_eq p0 p1' m1 cm.le hc', mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have low : Real.exp (m * n * h - ε₃ / 2 * m * n) ≤
      #{Y : Fin m → Fin n → Bool | MarginLowRank.Answer.Regular a c Y} := by
    refine le_trans ?_ L
    calc _ ≤ Real.exp (-(1 + 2 * √n)) ^ m * (Real.exp (-(1 + 2 * √m)) * Real.exp (m * h)) ^ n := by
          rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
          apply Real.exp_le_exp.2
          have s1 : 1 ≤ √(m : ℝ) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
          have s2 : √(m : ℝ) ≤ √n := Real.sqrt_le_sqrt mnr
          have sm : √(m : ℝ) * √m = m := Real.mul_self_sqrt (by linarith)
          have sn : √(n : ℝ) * √n = n := Real.mul_self_sqrt (by linarith)
          have big : 12 / ε₃ ≤ √(m : ℝ) := by
            apply Real.le_sqrt_of_sq_le
            exact hm₃.trans (by exact_mod_cast (by omega : m₃ ≤ m))
          rw [div_le_iff₀ ε30] at big
          have b1 : m * (1 + 2 * √(n : ℝ)) ≤ ε₃ / 4 * m * n := by
            have : 1 + 2 * √(n : ℝ) ≤ ε₃ / 4 * n := by
              have : 12 ≤ √(n : ℝ) * ε₃ := big.trans (by gcongr)
              have := mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg n)
              rw [mul_right_comm, sn] at this
              linarith
            calc _ ≤ m * (ε₃ / 4 * n) := by gcongr
              _ = _ := by ring
          have b2 : n * (1 + 2 * √(m : ℝ)) ≤ ε₃ / 4 * m * n := by
            have : 1 + 2 * √(m : ℝ) ≤ ε₃ / 4 * m := by
              have := mul_le_mul_of_nonneg_right big (Real.sqrt_nonneg m)
              rw [mul_right_comm, sm] at this
              linarith
            calc _ ≤ n * (ε₃ / 4 * m) := by gcongr
              _ = _ := by ring
          linarith
      _ ≤ _ := by
          rw [ch]
          have q1 := (Real.exp_pos _).le.trans C1
          have q2 := (Real.exp_pos _).le.trans C2
          exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le C1 _) (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right C2 (Real.exp_pos _).le) _) (by positivity) (pow_nonneg q1 _)
  have up : (#{Y : Fin m → Fin n → Bool | MarginLowRank.Answer.Regular a c Y ∧ k ≤ MarginLowRank.Answer.deficiency Y} : ℝ) ≤
      Real.exp (n * (m - k) * h + ε₃ / 2 * m * n) := by
    have := H m n (by omega) mn p p1 p2 (m - k)
    rw [Nat.cast_sub km] at this
    refine le_trans ?_ this
    norm_cast
    apply card_le_card
    intro Y hY
    obtain ⟨-, ⟨r1, r2⟩, r3⟩ := mem_filter.1 hY
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · have z : deviation p Y = 0 := by
        unfold deviation
        simp only [r1, r2, ha, hc', sub_self, abs_zero, sum_const_zero, add_zero]
      rw [z]; positivity
    · change m - (realMat Y).rank ≥ k at r3
      omega
  have N0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an.le
  have Nle : Real.log (n.choose a) ≤ n * h := by
    rw [Real.log_le_iff_le_exp N0]
    have := string_count (δ := 0) hη hη1 p1 p2 (univ : Finset (Fin n))
    rw [mul_zero, add_zero, card_univ, Fintype.card_fin] at this
    refine le_trans ?_ this
    norm_cast
    rw [show n.choose a = #(powersetCard a (univ : Finset (Fin n))) by simp]
    apply card_le_card
    intro S hS
    refine mem_filter.2 ⟨mem_powerset.2 (subset_univ _), ?_⟩
    rw [(mem_powersetCard.1 hS).2, ha]; simp
  have Nl0 : 0 ≤ Real.log (n.choose a) := Real.log_nonneg (by exact_mod_cast Nat.choose_pos an.le)
  unfold MarginLowRank.Answer.pr
  have regpos := (Real.exp_pos _).trans_le low
  rw [div_le_iff₀ regpos]
  beta_reduce
  refine le_trans (le_of_eq (by congr!)) (up.trans (le_trans ?_ (mul_le_mul_of_nonneg_left low (Real.rpow_nonneg N0.le _))))
  rw [Real.rpow_def_of_pos N0, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have err : ε₃ * m * n ≤ e₁ * (k * (n * h)) := by
    calc ε₃ * m * n = e₁ * ((c₁ * m) * (n * (2 * η ^ 2))) := by rw [hε₃]; ring
      _ ≤ _ := by gcongr
  have fin : (1 - ε) * k * Real.log (n.choose a) ≤ (1 - e₁) * (k * (n * h)) := by
    calc (1 - ε) * k * Real.log (n.choose a) = (1 - ε) * (k * Real.log (n.choose a)) := by ring
      _ ≤ (1 - e₁) * (k * Real.log (n.choose a)) := by
          gcongr; exact min_le_left _ _
      _ ≤ _ := by
          have : 0 ≤ 1 - e₁ := by linarith [min_le_right ε 1]
          gcongr
  linarith

end MarginEntropy
