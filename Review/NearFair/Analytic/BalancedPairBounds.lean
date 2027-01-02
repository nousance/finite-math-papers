module

public import Review.NearFair.Analytic.BalancedPairCertificate
public import Review.NearFair.Analytic.BalancedPairNormalForm

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov
open _root_.NearFair

theorem pairFiber_card (N : Fin 3 → ℕ) (t : ℕ) :
    Fintype.card (PairFiber N t) = N 0 + N 1 + N 2 + t := by
  simp only [PairFiber, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  change N 0 + (N 1 + (N 2 + 0)) + t = _
  omega

theorem fiber_44_classify (N : Fin 3 → ℕ) (t : ℕ)
    (h1 : N 0 + N 1 + N 2 = 4) (h2 : N 0 + N 2 + t = 4) (hz : 0 < N 1) :
    ((((univ : Finset (PairFiber N t → Bool)).filter (fiberPairPattern N t)).card : ℝ) ≤
      (9 / 64 : ℝ) * 2 ^ Fintype.card (PairFiber N t)) ∨
      ForcesSignedPair (fiberPairPattern N t) ∨ ForcesTheta (fiberPairPattern N t) := by
  have ht : t = N 1 := by omega
  subst t
  have hN : N = ![N 0, N 1, N 2] := by ext i; fin_cases i <;> rfl
  have hc := fiber_44_bound (N 0) (N 1) (N 2) h1 hz
  rw [← hN] at hc
  rcases hc with hc | hc
  · left
    have hr : 4 * ((((univ : Finset (PairFiber N (N 1) → Bool)).filter
        (fiberPairPattern N (N 1))).card : ℝ)) ≤ 9 * (2 : ℝ) ^ N 1 := by
      exact_mod_cast hc
    rw [pairFiber_card, h1, pow_add]
    norm_num
    linarith
  · exact Or.inr hc

theorem fiber_46_classify (N : Fin 3 → ℕ) (t : ℕ)
    (h1 : N 0 + N 1 + N 2 = 4) (h2 : N 0 + N 2 + t = 6) :
    ((((univ : Finset (PairFiber N t → Bool)).filter (fiberPairPattern N t)).card : ℝ) ≤
      (9 / 64 : ℝ) * 2 ^ Fintype.card (PairFiber N t)) ∨
      ForcesSignedPair (fiberPairPattern N t) := by
  have ht : t = 2 + N 1 := by omega
  subst t
  have hN : N = ![N 0, N 1, N 2] := by ext i; fin_cases i <;> rfl
  have hc := fiber_46_bound (N 0) (N 1) (N 2) h1
  rw [← hN] at hc
  rcases hc with hc | hc
  · left
    have hr : ((((univ : Finset (PairFiber N (2 + N 1) → Bool)).filter
        (fiberPairPattern N (2 + N 1))).card : ℝ)) ≤ 9 * (2 : ℝ) ^ N 1 := by
      exact_mod_cast hc
    rw [pairFiber_card, h1]
    have he : 4 + (2 + N 1) = 6 + N 1 := by omega
    rw [he, pow_add]
    norm_num
    linarith
  · exact Or.inr hc

theorem fiber_66_classify (N : Fin 3 → ℕ) (t : ℕ)
    (h1 : N 0 + N 1 + N 2 = 6) (h2 : N 0 + N 2 + t = 6) (hz : 0 < N 1) :
    ((((univ : Finset (PairFiber N t → Bool)).filter (fiberPairPattern N t)).card : ℝ) ≤
      (1 / 8 : ℝ) * 2 ^ Fintype.card (PairFiber N t)) ∨
      ForcesSignedPair (fiberPairPattern N t) := by
  have ht : t = N 1 := by omega
  subst t
  have hN : N = ![N 0, N 1, N 2] := by ext i; fin_cases i <;> rfl
  have hc := fiber_66_bound (N 0) (N 1) (N 2) h1 hz
  rw [← hN] at hc
  rcases hc with hc | hc
  · left
    have hr : ((((univ : Finset (PairFiber N (N 1) → Bool)).filter
        (fiberPairPattern N (N 1))).card : ℝ)) ≤ (2 : ℝ) ^ (3 + N 1) := by
      exact_mod_cast hc
    rw [pairFiber_card, h1, pow_add]
    rw [pow_add] at hr
    norm_num at hr ⊢
    linarith
  · exact Or.inr hc

end FiniteMath.NearFair.Analytic
