module

public import Review.MarginLowerProof.Reduce
public import Review.MarginGoodProof.SmallK
public import Review.MarginEntropyProof.Rate

@[expose] public section

/-! # The upper bound of Theorem 1.1 -/

noncomputable section
namespace MarginLower
open Finset MarginCost MarginLowRank MarginLowRank.Answer
open scoped Classical

lemma choose_le_exp {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {n a : ℕ} (ha : (a : ℝ) = p * n) :
    (n.choose a : ℝ) ≤ Real.exp (n * Real.binEntropy p) := by
  have h := MarginGood.row_total p0.le p1.le n a
  rw [MarginGood.weight_exp p0 p1 ha, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h
  exact h

/-- Small deficiencies. -/
theorem rate_small {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ c₁ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ c₁ * m →
        pr m n a c (fun Y => k ≤ deficiency Y) ≤ (n.choose a : ℝ) ^ (-((1 - ε) * k)) := by
  obtain ⟨e, he⟩ : ∃ x, x = min ε (1 / 2) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ ε := by rw [he]; exact min_le_left _ _
  have e2 : e ≤ 1 / 2 := by rw [he]; exact min_le_right _ _
  obtain ⟨c₁, c0, m₀, H⟩ := MarginGood.small_count hη hη1 (δ := e / 8) (ε := e * η / 56) (by positivity) (by linarith) (by positivity)
  refine ⟨c₁, c0, max m₀ 1, fun m n hm hmn p p1 p2 a c ha hc k k1 kc => ?_⟩
  have p0 : 0 < p := by linarith
  have p3 : p < 1 := by linarith
  have h := H m n (by omega) hmn p p1 p2 a c ha hc k k1 kc
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) p3.le
    exact_mod_cast this
  have N1 : (1 : ℝ) ≤ n.choose a := by exact_mod_cast Nat.choose_pos an
  have N0 : (0 : ℝ) < n.choose a := by linarith
  have lN : Real.log (n.choose a) ≤ n * Real.binEntropy p := by
    rw [Real.log_le_iff_le_exp N0]; exact choose_le_exp p0 p3 ha
  have H0 := MarginGood.entropy_lower hη p1 p2
  have same : pr m n a c (fun Y => k ≤ deficiency Y) =
      (#{X : Table m n | Reg a c X ∧ k ≤ m - (MarginGood.tab ℝ X).rank} : ℝ) / #{X : Table m n | Reg a c X} := by
    unfold pr
    simp only [reg_same]
    rfl
  rw [same]
  have goal : Real.exp (-((1 - 2 * (e / 8)) * n * k * Real.binEntropy p) + 14 * (e * η / 56) * n * k) ≤
      (n.choose a : ℝ) ^ (-((1 - ε) * k)) := by
    calc _ ≤ Real.exp (-((1 - e) * k * (n * Real.binEntropy p))) := by
          apply Real.exp_le_exp.2
          have : (e * n * k) * η ≤ (e * n * k) * Real.binEntropy p := by gcongr
          have : 0 ≤ (e * n * k) * Real.binEntropy p := by
            have : 0 ≤ Real.binEntropy p := by linarith
            positivity
          linarith
      _ ≤ Real.exp (-((1 - e) * k * Real.log (n.choose a))) := by
          apply Real.exp_le_exp.2
          apply neg_le_neg
          have : 0 ≤ (1 - e) * k := mul_nonneg (by linarith) (Nat.cast_nonneg _)
          gcongr
      _ = (n.choose a : ℝ) ^ (-((1 - e) * k)) := by
          rw [Real.rpow_def_of_pos N0]; congr 1; ring
      _ ≤ _ := by
          apply Real.rpow_le_rpow_of_exponent_le N1
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          nlinarith
  apply div_le_of_le_mul₀ (Nat.cast_nonneg _) (Real.rpow_nonneg N0.le _)
  rw [mul_comm]
  exact h.trans (by gcongr)

/-- The upper bound in the whole attainable range. -/
theorem upper_rate {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : UpperRate η := by
  intro ε hε
  obtain ⟨c₁, c0, m₁, h1⟩ := rate_small hη hη1 hε
  obtain ⟨m₂, h2⟩ := MarginEntropy.rate_large hη hη1 hε c0
  refine ⟨max m₁ m₂, fun m n hm hmn p p1 p2 a c ha hc k k1 hk => ?_⟩
  by_cases h : (k : ℝ) ≤ c₁ * m
  · exact h1 m n (by omega) hmn p p1 p2 a c ha hc k k1 h
  · exact h2 m n (by omega) hmn p p1 p2 a c ha hc k k1 (by omega) (not_le.1 h).le

end MarginLower
