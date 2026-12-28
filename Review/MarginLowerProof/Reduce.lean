module

public import Review.MarginLowerProof.Forced

@[expose] public section

/-! # The rate theorem follows from its upper bound

This is the part of Sections 8 and 12 that combines the tail with the upper
bound at twice the deficiency. -/

noncomputable section
namespace MarginLower
open Finset Filter MarginLowRank MarginLowRank.Answer
open scoped Real Topology Classical

/-- The uniform upper bound of the rate theorem for one lower limit η of the densities. -/
def UpperRate (η : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
    ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
      ∀ k : ℕ, 1 ≤ k → k ≤ m - minRank m n a c →
        pr m n a c (fun Y => k ≤ deficiency Y) ≤ (n.choose a : ℝ) ^ (-((1 - ε) * k))

lemma tail_zero {m n a c l : ℕ} (h : m - minRank m n a c < l) :
    pr m n a c (fun Y => l ≤ deficiency Y) = 0 := by
  have none : ∀ Y : Fin m → Fin n → Bool, ¬ (Regular a c Y ∧ l ≤ deficiency Y) := by
    rintro Y ⟨h1, h2⟩
    have h3 := minRank_le_rank (m := m) (n := n) Y ((reg_same _ _ _).1 h1)
    have h4 : deficiency Y = m - (real Y).rank := rfl
    omega
  unfold pr; simp [none]

theorem exact_small {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) (up : UpperRate η) :
    ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ k : ℕ, 1 ≤ k → k ≤ m - minRank m n a c →
        (n.choose a : ℝ) ^ (-((1 + ε) * k)) ≤ pr m n a c (fun Y => deficiency Y = k) := by
  set d := min (ε / 2) (1 / 8) with hd
  have d0 : 0 < d := by positivity
  have d1 : d ≤ ε / 2 := min_le_left _ _
  have d2 : d ≤ 1 / 8 := min_le_right _ _
  obtain ⟨κ, κ0, n₀, hκ⟩ := choose_growth hη hη1
  obtain ⟨m₁, h1⟩ := tail_all hη hη1 d0
  obtain ⟨m₂, h2⟩ := up d d0
  have e6 : Tendsto (fun N : ℕ => κ * d / 16 * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  obtain ⟨m₃, h3⟩ := eventually_atTop.1
    ((MarginCost.eventually_sqrt_le_exp (show 0 < κ * d / 16 by positivity) one_pos).and
      (e6.eventually_ge_atTop 2))
  refine ⟨max (max m₁ m₂) (max m₃ (max n₀ 5)), fun m n hm hmn p p1 p2 a c ha hc k k1 hk => ?_⟩
  have m0 : 0 < m := by omega
  have mr : (0 : ℝ) < m := by exact_mod_cast m0
  have nr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have T := h1 m n (by omega) hmn p p1 p2 a c ha hc k k1 hk
  have E := exact_from_tail (k := k) (show 0 < p by linarith) (show p < 1 by linarith) m0 hmn ha hc
    (by omega) (by rintro ⟨h, -⟩; omega)
  have G := hκ n a (by omega) p p1 p2 ha
  obtain ⟨g1, g2⟩ := h3 n (by omega)
  set C : ℝ := (n.choose a : ℝ) with hC
  have C0 : 0 < C := (Real.exp_pos _).trans_le G
  have C1 : 1 ≤ C := (Real.one_le_exp (by positivity)).trans G
  have U : pr m n a c (fun Y => 2 * k ≤ deficiency Y) ≤ C ^ (-((1 - d) * (2 * k))) := by
    by_cases h : 2 * k ≤ m - minRank m n a c
    · have := h2 m n (by omega) hmn p p1 p2 a c ha hc (2 * k) (by omega) h
      push_cast at this; exact this
    · rw [tail_zero (by omega)]; exact Real.rpow_nonneg C0.le _
  -- a power of the main quantity exceeds every polynomial loss
  have big : Real.exp (κ * d * n * k) ≤ C ^ (d * k) := by
    calc Real.exp (κ * d * n * k) = Real.exp (κ * n) ^ (d * k) := by
          rw [← Real.exp_mul]; congr 1; ring
      _ ≤ _ := by gcongr
  have two : 2 ≤ C ^ (d * k) := by
    refine le_trans ?_ big
    have : 2 ≤ κ * d * n * k := by
      have : κ * d / 16 * n ≤ κ * d * n * k := by
        have : 0 ≤ κ * d * n := by positivity
        nlinarith
      linarith
    linarith [Real.add_one_le_exp (κ * d * n * k)]
  have half : C ^ (-((1 - d) * (2 * k))) ≤ C ^ (-((1 + d) * k)) / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    calc C ^ (-((1 - d) * (2 * k))) * 2 ≤ C ^ (-((1 - d) * (2 * k))) * C ^ (d * k) := by gcongr
      _ = C ^ (-((1 - d) * (2 * k)) + d * k) := (Real.rpow_add C0 _ _).symm
      _ ≤ _ := by
          apply Real.rpow_le_rpow_of_exponent_le C1
          nlinarith
  have poly : 2 * ((k : ℝ) * (m * n) ^ (2 * k)) ≤ C ^ (d * k) := by
    refine le_trans ?_ big
    have s1 : (n : ℝ) ≤ Real.exp (κ * d / 16 * n) ^ 2 := by
      rw [one_mul] at g1
      calc (n : ℝ) ≤ 2 * n := by linarith
        _ = Real.sqrt (2 * n) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ _ := by gcongr
    have s2 : ((m : ℝ) * n) ^ (2 * k) ≤ Real.exp (κ * d / 16 * n) ^ (8 * k) := by
      calc _ ≤ ((n : ℝ) * n) ^ (2 * k) := by gcongr
        _ ≤ (Real.exp (κ * d / 16 * n) ^ 2 * Real.exp (κ * d / 16 * n) ^ 2) ^ (2 * k) := by gcongr
        _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; ring
    have e2 : 2 ≤ Real.exp (κ * d / 16 * n) := by linarith [Real.add_one_le_exp (κ * d / 16 * n)]
    have s3 : 2 * (k : ℝ) ≤ Real.exp (κ * d / 16 * n) ^ k := by
      have : 2 * k ≤ 2 ^ k := by
        clear * - k1
        induction k, k1 using Nat.le_induction with
        | base => norm_num
        | succ k hk ih => rw [pow_succ]; omega
      calc 2 * (k : ℝ) ≤ 2 ^ k := by exact_mod_cast this
        _ ≤ _ := by gcongr
    calc 2 * ((k : ℝ) * (m * n) ^ (2 * k)) = (2 * k) * (m * n) ^ (2 * k) := by ring
      _ ≤ Real.exp (κ * d / 16 * n) ^ k * Real.exp (κ * d / 16 * n) ^ (8 * k) := by gcongr
      _ = Real.exp (κ * d / 16 * n * (9 * k)) := by
          rw [← pow_add, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have : 0 ≤ κ * d * n * k := by positivity
          linarith
  refine le_trans ?_ E
  rw [le_div_iff₀ (by positivity)]
  have split : C ^ (-((1 + ε) * k)) ≤ C ^ (-((1 + d) * k)) * (C ^ (d * k))⁻¹ := by
    rw [← Real.rpow_neg C0.le, ← Real.rpow_add C0]
    apply Real.rpow_le_rpow_of_exponent_le C1
    nlinarith
  have q0 : 0 ≤ C ^ (-((1 + d) * k)) := Real.rpow_nonneg C0.le _
  have p0 : 0 < C ^ (d * k) := Real.rpow_pos_of_pos C0 _
  calc C ^ (-((1 + ε) * k)) * (k * (m * n) ^ (2 * k))
      ≤ (C ^ (-((1 + d) * k)) * (C ^ (d * k))⁻¹) * (C ^ (d * k) / 2) := by
        apply mul_le_mul split (by linarith) (by positivity) (by positivity)
    _ = C ^ (-((1 + d) * k)) / 2 := by field_simp
    _ ≤ _ := by linarith

end MarginLower
