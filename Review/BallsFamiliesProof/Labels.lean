module

public import Review.BallsLeadersProof.Same

@[expose] public section

/-! Display (5) with the probability of U and V. -/

noncomputable section
namespace BallsFamilies
open Finset BallsWeights BallsLeaders BallsBalance
open BallsSigns (Table Minimizing errors)
open scoped Classical
open BallsRect (A Q card_A card_Q)

variable {r n : ℕ}

/-- The probability of U and V in one orientation. -/
def joint (S T : Finset (Fin r → ℕ)) (H : Finset (Fin n × Fin n)) (σ τ : Fin n → ℝ) : ℝ :=
  (#{p ∈ Fintype.piFinset (fun _ : Fin n => S) ×ˢ Fintype.piFinset (fun _ : Fin n => T) |
      (∀ a, ∑ i, σ i * (p.1 i a : ℝ) = 0) ∧ (∀ a, ∑ j, τ j * (p.2 j a : ℝ) = 0) ∧
        ∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0} : ℝ) / ((#S : ℝ) ^ n * (#T : ℝ) ^ n)

theorem joint_real (S T : Finset (Fin r → ℕ)) (H : Finset (Fin n × Fin n)) (σ τ : Fin n → ℤ) :
    joint S T H (real σ) (real τ) = #(fits S T H σ τ) / ((#S : ℝ) ^ n * (#T : ℝ) ^ n) := by
  unfold joint fits
  congr 3
  ext p
  rw [mem_filter, mem_filter]
  have e (ρ : Fin n → ℤ) (x : Fin n → Fin r → ℕ) (a : Fin r) : ∑ i, real ρ i * (x i a : ℝ) = 0 ↔ ∑ i, ρ i * (x i a : ℤ) = 0 := by
    unfold real; exact_mod_cast Iff.rfl
  simp only [e]

theorem display (hr : 1 ≤ r) : ∃ C c : ℝ, 0 < c ∧ ∀ (n : ℕ) (X : Table n) (σ τ : Fin n → ℝ), Minimizing X σ τ →
    |(#(ball r X) : ℝ) - lead r * KK r ^ n * ((joint (A r) (Q r) (errors X σ τ) σ τ + joint (Q r) (A r) (errors X σ τ) σ τ) / 2)| ≤
      lead r * KK r ^ n * (C * Real.exp (-(c * n))) := by
  obtain ⟨C₁, c₁, C10, c10, lab⟩ := labels hr
  have a0 : (0 : ℝ) < #(A r) := (good_A r).card_pos
  have q0' : (0 : ℝ) < #(Q r) := (good_Q r).card_pos
  set K : ℕ := #(A r) * #(Q r) with hK
  have KR : (K : ℝ) = KK r := by rw [hK]; push_cast; exact K_AQ r
  have K2 : 2 ≤ K := by
    rw [hK, card_A, card_Q]
    calc 2 ≤ (r + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  have K2' : (2 : ℝ) ≤ K := by exact_mod_cast K2
  set q : ℝ := 1 - 1 / K with hq
  have q0 : 0 < q := by rw [hq, sub_pos, div_lt_one (by linarith)]; linarith
  have q1 : q < 1 := by linarith [show 0 < 1 / (K : ℝ) by positivity]
  have L0 := lead_pos r
  set c₂ := -Real.log q with hc₂
  have c20 : 0 < c₂ := by have := Real.log_neg q0 q1; linarith
  have qe (n : ℕ) : q ^ n = Real.exp (-(c₂ * n)) := by
    conv_lhs => rw [show q = Real.exp (-c₂) by rw [hc₂, neg_neg, Real.exp_log q0]]
    rw [← Real.exp_nat_mul]; congr 1; ring
  refine ⟨C₁ / lead r + 2 * K, min c₁ c₂, lt_min c10 c20, fun n X σ τ mn => ?_⟩
  obtain ⟨σ, hσ, rfl⟩ := to_int mn.1
  obtain ⟨τ, hτ, rfl⟩ := to_int mn.2.1
  obtain ⟨b1, b2⟩ := lab n X σ τ hσ hτ mn
  set H := errors X (real σ) (real τ)
  have o2 := miss (good_A r).zero (good_Q r).zero (H := H) (σ := σ) (τ := τ) ∅ ∅ hK _ Subset.rfl (fun p hp => fits_all hp)
  have o3 := miss (good_Q r).zero (good_A r).zero (H := H) (σ := σ) (τ := τ) ∅ ∅ (hK.trans (mul_comm _ _)) _ Subset.rfl (fun p hp => fits_all hp)
  simp only [card_empty, Nat.sub_zero] at o2 o3
  rw [← mul_pow, K_AQ] at o2; rw [← mul_pow, K_QA] at o3
  have f2 : (#(onto (A r) (Q r) H σ τ) : ℝ) ≤ #(fits (A r) (Q r) H σ τ) := by exact_mod_cast card_filter_le _ _
  have f3 : (#(onto (Q r) (A r) H σ τ) : ℝ) ≤ #(fits (Q r) (A r) H σ τ) := by exact_mod_cast card_filter_le _ _
  have K0 : 0 < KK r := by rw [← KR]; linarith
  set Kn := KK r ^ n
  have Kn0 : 0 < Kn := by positivity
  have T1 : Real.exp (-(c₁ * n)) ≤ Real.exp (-(min c₁ c₂ * n)) := Real.exp_le_exp.mpr (neg_le_neg (by gcongr; exact min_le_left _ _))
  have T2 : q ^ n ≤ Real.exp (-(min c₁ c₂ * n)) := by
    rw [qe]; exact Real.exp_le_exp.mpr (neg_le_neg (by gcongr; exact min_le_right _ _))
  rw [joint_real, joint_real, ← mul_pow, ← mul_pow, K_AQ, K_QA]
  set y := Real.exp (-(min c₁ c₂ * n))
  set F := (#(fits (A r) (Q r) H σ τ) : ℝ)
  set F' := (#(fits (Q r) (A r) H σ τ) : ℝ)
  set O := (#(onto (A r) (Q r) H σ τ) : ℝ)
  set O' := (#(onto (Q r) (A r) H σ τ) : ℝ)
  have e : lead r * Kn * ((F / Kn + F' / Kn) / 2) = lead r * ((F + F') / 2) := by field_simp
  rw [e]
  have Z : 2 * (K : ℝ) * (Kn * q ^ n) ≤ 2 * K * (Kn * y) := by gcongr
  have Z1 : C₁ * (Kn * Real.exp (-(c₁ * n))) ≤ C₁ * (Kn * y) := by gcongr
  have g : lead r * Kn * ((C₁ / lead r + 2 * K) * y) = C₁ * (Kn * y) + lead r * (2 * K * (Kn * y)) := by field_simp
  rw [g]
  have p1 : lead r * ((F + F') / 2) ≤ lead r * ((O + O') / 2 + 2 * K * (Kn * y)) := by gcongr; linarith
  have p2 : lead r * ((O + O') / 2) ≤ lead r * ((F + F') / 2) := by gcongr
  have p3 : 0 ≤ C₁ * (Kn * y) := by positivity
  have p4 : 0 ≤ lead r * (2 * K * (Kn * y)) := by positivity
  rw [mul_add] at p1
  rw [abs_le]; constructor <;> linarith

end BallsFamilies
