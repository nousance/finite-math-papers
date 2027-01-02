module

public import Review.SymmLawsLossProof.Loss

@[expose] public section

/-! # The lower bound of the companion paper -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset
open scoped Classical

theorem gain_le {x f : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ f) : gain x (f-x) ≤ f := by
  refine (gibbs h0 (by linarith) one_pos one_pos).trans (le_of_eq ?_)
  have : lg (((1:ℝ)+1)/1) = 1 := by
    rw [div_one, one_add_one_eq_two]; exact Real.logb_self_eq_one one_lt_two
  rw [this]; ring

theorem to_pow {N : ℕ} {E L : ℝ} (hN : 0 < N) (h : E ≤ lg N + L) : (2:ℝ)^(E - L) ≤ N :=
  (Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast hN)).1 (by unfold lg at h; linarith)

theorem loss {η : ℝ} (η0 : 0 < η) (η1 : η < 1/2) : ∃ (t₀ : ℕ) (C : ℝ), 0 ≤ C ∧ 8 ≤ t₀ ∧
    (∀ n m t : ℕ, t₀ ≤ t → t ≤ n → η * (n.choose 2 : ℕ) ≤ m → (m:ℝ) ≤ (1-η) * (n.choose 2 : ℕ) →
      0 < count n m t true ∧
      (bits n m t ≤ lg (count n m t true) + C*n ∨
        (η*n/2 ≤ t ∧ bits n m t ≤ lg (count n m t true) + C*(n + ((n:ℝ)-t)*Real.sqrt n))) ∧
      ((m:ℝ) ≤ (n.choose 2 : ℕ) - free n t/2 → bits n m t ≤ lg (count n m t true) + C*(n + ((n:ℝ)-t)^(4/3:ℝ))) ∧
      ((m:ℝ) ≤ free n t/2 → bits n m t ≤ lg (count n m t true) + C*n)) ∧
    ∀ τ : ℝ, 0 < τ → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n m t : ℕ, t₀ ≤ t → t ≤ n → η * (n.choose 2 : ℕ) ≤ m →
      (m:ℝ) ≤ (1-η) * (n.choose 2 : ℕ) → (m:ℝ) ≤ (n.choose 2 : ℕ) - free n t/2 - τ * (n.choose 2 : ℕ) →
      bits n m t ≤ lg (count n m t true) + C'*n := by
  obtain ⟨t₁, C₁, hC1, ht8, H1⟩ := linear η0 η1 (half_pos η0)
  obtain ⟨n₂, C₂, hC2, H2⟩ := curved η0 η1
  have pos : ∀ {n t : ℕ}, max t₁ n₂ ≤ t → t ≤ n → 0 < free n t := by
    intro n t ht htn
    have : t₁ ≤ t := (le_max_left _ _).trans ht
    refine lt_of_lt_of_le ?_ (free_ge (n := n) (by omega) htn)
    have h1 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have h2 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have main : ∀ n m t : ℕ, max t₁ n₂ ≤ t → t ≤ n → η * (n.choose 2 : ℕ) ≤ m → (m:ℝ) ≤ (1-η) * (n.choose 2 : ℕ) →
      0 < count n m t true ∧
      (bits n m t ≤ lg (count n m t true) + (C₁+C₂)*n ∨
        (η*n/2 ≤ t ∧ bits n m t ≤ lg (count n m t true) + (C₁+C₂)*(n + ((n:ℝ)-t)*Real.sqrt n))) ∧
      ((m:ℝ) ≤ (n.choose 2 : ℕ) - free n t/2 → bits n m t ≤ lg (count n m t true) + (C₁+C₂)*(n + ((n:ℝ)-t)^(4/3:ℝ))) ∧
      ((m:ℝ) ≤ free n t/2 → bits n m t ≤ lg (count n m t true) + (C₁+C₂)*n) := by
    intro n m t ht htn hm1 hm2
    have f0 := pos ht htn
    have ta := (le_max_left _ _).trans ht
    have tb := ((le_max_right _ _).trans ht).trans htn
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have d0 : (0:ℝ) ≤ (n:ℝ)-t := sub_nonneg.2 (by exact_mod_cast htn)
    have u0 : (0:ℝ) ≤ ((n:ℝ)-t)^(4/3:ℝ) := Real.rpow_nonneg d0 _
    have w0 : (0:ℝ) ≤ ((n:ℝ)-t)*Real.sqrt n := by positivity
    have c1 : C₁*(n:ℝ) ≤ (C₁+C₂)*n := by nlinarith
    have c2 : C₁*(n:ℝ) ≤ (C₁+C₂)*(n + ((n:ℝ)-t)^(4/3:ℝ)) := by nlinarith [mul_nonneg hC1 u0, mul_nonneg hC2 u0]
    obtain ⟨x, hE, a1, a2, a3, a4, a5, a6, a7⟩ := alloc η0 η1 f0 hm1 hm2
    rw [hE]
    have low : (m:ℝ) ≤ free n t/2 → 0 < count n m t true ∧ gain x (free n t - x) ≤ lg (count n m t true) + C₁*n :=
      fun h => H1 n m t x ta htn a3 a1 a2 (Or.inl (a5 h).symm)
    by_cases hc : η * (n.choose 2 : ℕ) ≤ free n t
    · obtain ⟨N0, B1, B2⟩ := H2 n m t x tb htn hc a3 a1 a2 a4
      refine ⟨N0, Or.inr ⟨?_, B1.trans ?_⟩, fun h => ?_, fun h => (low h).2.trans (by linarith)⟩
      · have M1 := choose_ge (n := n) (by omega)
        have h1 := hc.trans (free_upper htn)
        have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have h2 : (n:ℝ)*(η*n/2) ≤ n*t := by nlinarith
        exact le_of_mul_le_mul_left h2 np
      · have : 0 ≤ C₁*((n:ℝ) + ((n:ℝ)-t)*Real.sqrt n) := by positivity
        linarith
      · rcases le_total (m:ℝ) (free n t/2) with h1 | h1
        · exact (low h1).2.trans (by linarith)
        · have hx := a6 h1 h
          have := B2 hx
          rw [hx, gain_half f0]
          have : 0 ≤ C₁*((n:ℝ) + ((n:ℝ)-t)^(4/3:ℝ)) := by positivity
          linarith
    · push Not at hc
      have hx : x = free n t/2 := a6 (by linarith) (by linarith)
      obtain ⟨N0, B⟩ := H1 n m t x ta htn a3 a1 a2 (Or.inr (by rw [hx]; linarith))
      exact ⟨N0, Or.inl (by linarith), fun _ => by linarith, fun _ => by linarith⟩
  refine ⟨max t₁ n₂, C₁+C₂, by positivity, ht8.trans (le_max_left _ _), main, ?_⟩
  intro τ τ0
  obtain ⟨t₃, C₃, hC3, -, H3⟩ := linear η0 η1 τ0
  refine ⟨C₃ + t₃/2, by positivity, ?_⟩
  intro n m t ht htn hm1 hm2 hm3
  have f0 := pos ht htn
  have N0 := (main n m t ht htn hm1 hm2).1
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨x, hE, a1, a2, a3, a4, a5, a6, a7⟩ := alloc η0 η1 f0 hm1 hm2
  rw [hE]
  rcases Nat.lt_or_ge t t₃ with h | h
  · have l0 : 0 ≤ lg (count n m t true) := Real.logb_nonneg one_lt_two (by exact_mod_cast N0)
    have h1 := gain_le (x := x) (f := free n t) (le_trans (by positivity) a1) (by nlinarith)
    have h2 := free_upper htn
    have h3 : (n:ℝ)*t ≤ n*t₃ := by gcongr
    have : 0 ≤ C₃*(n:ℝ) := by positivity
    linarith
  · have B := (H3 n m t x h htn a3 a1 a2 (by
      rcases le_total (m:ℝ) (free n t/2) with h1 | h1
      · exact Or.inl (a5 h1).symm
      · right
        have : 0 ≤ τ*(n.choose 2 : ℕ) := by positivity
        rw [a6 h1 (by linarith)]; linarith)).2
    have : 0 ≤ (t₃:ℝ)/2*n := by positivity
    linarith

end FiniteMath.SymmLaws
