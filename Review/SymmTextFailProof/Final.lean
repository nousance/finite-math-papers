module

public import Review.SymmTextFailProof.High
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! # Section 9.10: both statements with constants -/

noncomputable section
namespace FiniteMath.SymmText
open Finset Matrix FiniteMath.SymmCount FiniteMath.SymmBlockRank
open scoped Classical

theorem square_small : ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → 8*(t:ℝ)^2*(3/4)^(t-4) ≤ 1/2 := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (3/4:ℝ)) (by rw [abs_of_pos] <;> norm_num)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 (h.eventually (ge_mem_nhds (show (0:ℝ) < 1/64 by norm_num)))
  refine ⟨max a 4, fun t ht => ?_⟩
  have h1 := ha t ((le_max_left _ _).trans ht)
  have h2 : 4 ≤ t := (le_max_right _ _).trans ht
  have h3 : (3/4:ℝ)^t = (3/4)^(t-4) * (3/4)^4 := by rw [← pow_add]; congr 1; omega
  rw [h3] at h1
  have h4 : 0 ≤ (t:ℝ)^2*(3/4)^(t-4) := by positivity
  nlinarith

theorem twins_fail {κ₀ κ₁ : ℝ} (h₀ : 4/5 < κ₀) (h₁ : κ₁ < 1) :
    ∃ c A : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ), n₀ ≤ n → κ₀ ≤ (t:ℝ)/n → (t:ℝ)/n ≤ κ₁ →
      (2:ℝ)^(lead n t - A*n) ≤ ((family n t true false).filter fun X =>
        ∀ Y : Board n, Good Y true → FewTwinClasses Y t → c*(n:ℝ)^2 ≤ edits X Y).card := by
  obtain ⟨t₀, ht₀⟩ := square_small
  refine ⟨(1-κ₁)/128, 4, by linarith, max (2*t₀) 40, fun n t hn h1 h2 => ?_⟩
  have g1 := (le_max_left _ _).trans hn
  have g2 := (le_max_right _ _).trans hn
  have n40 : (40:ℝ) ≤ n := by exact_mod_cast g2
  have n0 : (0:ℝ) < n := by linarith
  rw [le_div_iff₀ n0] at h1
  rw [div_le_iff₀ n0] at h2
  have a1 : 4*(n:ℝ) ≤ 5*t := by nlinarith
  have a1' : 4*n ≤ 5*t := by exact_mod_cast a1
  have a2 : (t:ℝ) ≤ n := by nlinarith
  have a2' : t ≤ n := by exact_mod_cast a2
  refine (high_graphs a1' a2' (by omega) true (ht₀ t (by omega))).trans (Nat.cast_le.2 (card_le_card fun X hX => ?_))
  obtain ⟨b1, b2⟩ := mem_filter.1 hX
  refine mem_filter.2 ⟨b1, fun Y gY hY => ?_⟩
  have key : ((n:ℝ)-t)*(t-20) ≤ 32*edits X Y := by
    have := b2 Y gY hY
    have h3 : (((n-t)*(t-20) : ℕ) : ℝ) ≤ ((32*edits X Y : ℕ) : ℝ) := Nat.cast_le.2 this
    rw [Nat.cast_mul, Nat.cast_sub a2', Nat.cast_sub (by omega)] at h3
    exact_mod_cast h3
  have k1 : (1-κ₁)*n*(n/4) ≤ ((n:ℝ)-t)*(t-20) := by
    apply mul_le_mul
    · linarith
    · linarith
    · positivity
    · linarith
  nlinarith

theorem blocks_fail {κ₀ κ₁ : ℝ} (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) :
    ∃ c A : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ), n₀ ≤ n → κ₀ ≤ (t:ℝ)/n → (t:ℝ)/n ≤ κ₁ →
      (2:ℝ)^(lead n t - A*n) ≤ ((family n t true false).filter fun X =>
        ∀ Y : Board n, Good Y true → EmptyBlock Y (n - t/2) → c*(n:ℝ)^2 ≤ edits X Y).card := by
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (3/κ₀)
  refine ⟨1/2400, 4, by norm_num, max n₁ 4000, fun n t hn h1 h2 => ?_⟩
  have g1 := (le_max_left _ _).trans hn
  have g2 := (le_max_right _ _).trans hn
  have n40 : (4000:ℝ) ≤ n := by exact_mod_cast g2
  have n0 : (0:ℝ) < n := by linarith
  rw [le_div_iff₀ n0] at h1
  rw [div_le_iff₀ n0] at h2
  have t3 : 3 ≤ t := by
    have : 3/κ₀ ≤ n := hn₁.trans (by exact_mod_cast g1)
    rw [div_le_iff₀' h₀] at this
    exact_mod_cast this.trans h1
  refine (low_graphs g2 t3 (by nlinarith) true).trans (Nat.cast_le.2 (card_le_card fun X hX => ?_))
  obtain ⟨b1, b2⟩ := mem_filter.1 hX
  exact mem_filter.2 ⟨b1, fun Y _ hY => b2 Y hY⟩

end FiniteMath.SymmText
