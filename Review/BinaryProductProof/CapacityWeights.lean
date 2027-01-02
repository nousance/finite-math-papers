module

public import Review.BinaryProductProof.CapacityCoefficients
public import Review.BinaryProductProof.CapacityExpansion
public import Review.BinaryProductProof.CapacityThreshold

@[expose] public section

/-! # Leading terms of four sequences of Whitney numbers -/

noncomputable section
namespace SignProjection.Spanning

open Finset Polynomial
open scoped Classical Nat Polynomial.Bivariate

variable {r a t : ℕ}

theorem inner_zero {n b : ℕ} (hr : 1 ≤ r) (ha : a ∈ Icc 1 (n+1)) (hb : 1 ≤ b) {q : ℕ}
    (h : J (r-1) a b q ≠ 0) : r ≤ b ∧ b ≤ q ∧ b ≤ 2^n := by
  have ha := mem_Icc.mp ha
  obtain ⟨h1, h2, h3⟩ := support hr ha.1 hb h
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show a-1 ≤ n by omega)
  exact ⟨h1, h2, by omega⟩

/-- Resonance, first kind. -/
theorem resonance_first (hr : 2 ≤ r) (t : ℕ) {μ : ∀ n, Submodule ℝ (Fin n → ℝ) → ℤ}
    (hμ : ∀ n, Mobius (μ n)) :
    ∃ c, Expansion (fun n => ((∑ᶠ V ∈ flats n (r-1) (r+t), |μ n V| : ℤ) : ℚ)) c ∧
      ∀ x, 15*2^(r-1) ≤ 32*x → c x = x / (2^(r-1) * r !) *
        (r * (Lt r x t).eval (-1) - (derivative (Lt r x t)).eval (-1)) := by
  obtain ⟨K, hK⟩ := exists_start r
  let V : ℕ → ℚ := fun a => ∑ u ∈ range (t+1),
    (-1)^(r+u+(r-1+1)) * (J (r-1) a (r+u) (r+t) : ℚ) / (r+u-1)!
  let ℓ : ℕ → ℚ := fun x => (r * (Lt r x t).eval (-1) - (derivative (Lt r x t)).eval (-1)) / (2^(r-1) * r !)
  have big : ∀ a, K ≤ a → V a = a ! * ∑ x ∈ Ico K (2^(r-1)+1), (x.choose a : ℚ) * ℓ x := by
    intro a ha
    have term : ∀ u ∈ range (t+1), (-1)^(r+u+(r-1+1)) * (J (r-1) a (r+u) (r+t) : ℚ) / (r+u-1)! =
        a ! * ∑ x ∈ Ico K (2^(r-1)+1), (x.choose a : ℚ) *
          ((-1)^u * (r+u) * ((Lt r x t).coeff u / (2^(r-1) * r !))) := by
      intro u hu
      have e := entries (t := t) hK hr ha (Nat.lt_succ_iff.mp (mem_range.mp hu))
      have f : ((r+u)! : ℚ) = (r+u) * (r+u-1)! := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : r+u ≠ 0)).symm
      have sign : (-1 : ℚ)^(r+u+(r-1+1)) = (-1)^u := by
        rw [show r+u+(r-1+1) = 2*r+u by omega, pow_add, pow_mul]; norm_num
      have nz : ((r+u-1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have nz' : (r+u : ℚ) ≠ 0 := by positivity
      have g : (J (r-1) a (r+u) (r+t) : ℚ) / (r+u-1)! = (r+u) * ((J (r-1) a (r+u) (r+t) : ℚ) / (r+u)!) := by
        rw [f]; field_simp
      rw [sign, mul_div_assoc, g, e]
      simp only [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    simp only [V, ℓ]
    rw [sum_congr rfl term, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    have e : (r : ℚ) * ∑ u ∈ range (t+1), (-1)^u * (Lt r x t).coeff u +
        ∑ u ∈ range (t+1), (-1)^u * u * (Lt r x t).coeff u =
        ∑ u ∈ range (t+1), (-1)^u * (r+u) * (Lt r x t).coeff u := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by ring
    rw [← mul_sum, Lt_eval, Lt_derivative, sub_neg_eq_add, e, sum_div]
    congr 1
    exact sum_congr rfl fun u _ => by ring
  have small : ∀ x, 2^(r-1)+1 ≤ x → ℓ x = 0 := by
    intro x hx
    simp only [ℓ]
    rw [Lt_large (by omega) hx]
    simp
  obtain ⟨c, h1, h2⟩ := large_bases big small
  refine ⟨c, ⟨h1.1, fun n => ?_⟩, fun x hx => ?_⟩
  · rw [← h1.2 n]
    change ((∑ᶠ V ∈ flats n (r-1) (r+t), |μ n V| : ℤ) : ℚ) = ∑ a ∈ Icc 1 (n+1), (Nat.stirlingSecond (n+1) a : ℚ) * V a
    rw [first_stratum (hμ n) (by omega)]
    refine sum_congr rfl fun a ha => ?_
    rw [← mul_sum]
    congr 1
    refine collapse (g := fun b => (-1)^(b+(r-1+1)) * (J (r-1) a b (r+t) : ℚ) / (b-1)!) (by omega) fun b hb nz => ?_
    exact inner_zero (by omega) ha hb fun z => nz (by simp only [z]; simp)
  · rw [h2 x ((hK x).mpr hx)]
    simp only [ℓ]
    ring

/-- Resonance, second kind. -/
theorem resonance_second (hr : 2 ≤ r) (t : ℕ) :
    ∃ c, Expansion (fun n => ((flats n (r-1) (r+t)).ncard : ℚ)) c ∧
      ∀ x, 15*2^(r-1) ≤ 32*x → c x = (r+t) * x / (2^(r-1) * r !) * (Lt r x t).coeff t := by
  obtain ⟨K, hK⟩ := exists_start r
  let ℓ : ℕ → ℚ := fun x => (r+t) * ((Lt r x t).coeff t / (2^(r-1) * r !))
  have big : ∀ a, K ≤ a → (J (r-1) a (r+t) (r+t) : ℚ) / (r+t-1)! =
      a ! * ∑ x ∈ Ico K (2^(r-1)+1), (x.choose a : ℚ) * ℓ x := by
    intro a ha
    have e := entries (t := t) hK hr ha (le_refl t)
    have f : ((r+t)! : ℚ) = (r+t) * (r+t-1)! := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : r+t ≠ 0)).symm
    have nz : ((r+t-1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have nz' : (r+t : ℚ) ≠ 0 := by positivity
    have g : (J (r-1) a (r+t) (r+t) : ℚ) / (r+t-1)! = (r+t) * ((J (r-1) a (r+t) (r+t) : ℚ) / (r+t)!) := by
      rw [f]; field_simp
    simp only [ℓ]
    rw [g, e]
    simp only [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have small : ∀ x, 2^(r-1)+1 ≤ x → ℓ x = 0 := by
    intro x hx
    simp only [ℓ]
    rw [Lt_large (by omega) hx]
    simp
  obtain ⟨c, h1, h2⟩ := large_bases big small
  refine ⟨c, ⟨h1.1, fun n => ?_⟩, fun x hx => ?_⟩
  · rw [← h1.2 n]
    exact second_stratum (by omega)
  · rw [h2 x ((hK x).mpr hx)]
    simp only [ℓ]
    ring

/-! ## The threshold arrangement -/

theorem threshold_card (n : ℕ) : #(half (n+1)) = 2^n := by rw [half_card (by omega), Nat.add_sub_cancel]

/-- Threshold, first kind. -/
theorem threshold_first (hr : 2 ≤ r) (t : ℕ) {μ : ∀ n, Submodule ℝ (Fin (n+1) → ℝ) → ℤ}
    (hμ : ∀ n, Arrangement.Mobius (half (n+1) : Set (Fin (n+1) → ℝ)) (μ n)) :
    ∃ c, Expansion (fun n => ((∑ᶠ V ∈ Arrangement.stratum (half (n+1) : Set (Fin (n+1) → ℝ)) r (r+t),
        |μ n V| : ℤ) : ℚ) / 2^n) c ∧
      ∀ x, 15*2^(r-1) ≤ 32*x → c x = x / (2^(r-1) * r !) * (Lt r x t).eval (-1) := by
  obtain ⟨K, hK⟩ := exists_start r
  let V : ℕ → ℚ := fun a => ∑ u ∈ range (t+1), (-1)^(r+u+r) * ((J (r-1) a (r+u) (r+t) : ℚ) / (r+u)!)
  let ℓ : ℕ → ℚ := fun x => (Lt r x t).eval (-1) / (2^(r-1) * r !)
  have big : ∀ a, K ≤ a → V a = a ! * ∑ x ∈ Ico K (2^(r-1)+1), (x.choose a : ℚ) * ℓ x := by
    intro a ha
    have term : ∀ u ∈ range (t+1), (-1)^(r+u+r) * ((J (r-1) a (r+u) (r+t) : ℚ) / (r+u)!) =
        a ! * ∑ x ∈ Ico K (2^(r-1)+1), (x.choose a : ℚ) *
          ((-1)^u * ((Lt r x t).coeff u / (2^(r-1) * r !))) := by
      intro u hu
      have e := entries (t := t) hK hr ha (Nat.lt_succ_iff.mp (mem_range.mp hu))
      have sign : (-1 : ℚ)^(r+u+r) = (-1)^u := by
        rw [show r+u+r = 2*r+u by omega, pow_add, pow_mul]; norm_num
      rw [sign, e]
      simp only [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    simp only [V, ℓ]
    rw [sum_congr rfl term, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, Lt_eval, sum_div]
    congr 1
    exact sum_congr rfl fun u _ => by ring
  have small : ∀ x, 2^(r-1)+1 ≤ x → ℓ x = 0 := by
    intro x hx
    simp only [ℓ]
    rw [Lt_large (by omega) hx]
    simp
  obtain ⟨c, h1, h2⟩ := large_bases big small
  refine ⟨c, ⟨h1.1, fun n => ?_⟩, fun x hx => ?_⟩
  · rw [← h1.2 n]
    change ((∑ᶠ V ∈ Arrangement.stratum (half (n+1) : Set (Fin (n+1) → ℝ)) r (r+t), |μ n V| : ℤ) : ℚ) / 2^n =
      ∑ a ∈ Icc 1 (n+1), (Nat.stirlingSecond (n+1) a : ℚ) * V a
    rw [Arrangement.first_kind (half_ne_zero (by omega)) (hμ n) (threshold_card n).le]
    have empty : #(Arrangement.sets (half (n+1)) r 0 (r+t)) = 0 := by
      rw [card_eq_zero, Arrangement.sets, powersetCard_zero]
      refine filter_eq_empty_iff.mpr fun B hB h => ?_
      have h1 := h.1
      rw [mem_singleton.mp hB, Arrangement.spanSet, coe_empty, Submodule.span_empty, finrank_bot] at h1
      omega
    rw [sum_range_succ', empty]
    push_cast
    rw [mul_zero, add_zero, sum_from_one (fun b => (-1 : ℚ)^(b+r) *
      (#(Arrangement.sets (half (n+1)) r b (r+t)) : ℚ)), sum_div]
    have each : ∀ b ∈ Icc 1 (2^n), (-1 : ℚ)^(b+r) * (#(Arrangement.sets (half (n+1)) r b (r+t)) : ℚ) / 2^n =
        ∑ a ∈ Icc 1 (n+1), (Nat.stirlingSecond (n+1) a : ℚ) *
          ((-1)^(b+r) * ((J (r-1) a b (r+t) : ℚ) / b !)) := by
      intro b hb
      rw [mul_div_assoc, threshold_sets (by omega) (mem_Icc.mp hb).1, mul_sum]
      exact sum_congr rfl fun a _ => by ring
    rw [sum_congr rfl each, sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [← mul_sum]
    congr 1
    refine collapse (g := fun b => (-1)^(b+r) * ((J (r-1) a b (r+t) : ℚ) / b !)) (by omega) fun b hb nz => ?_
    exact inner_zero (by omega) ha hb fun z => nz (by simp only [z]; simp)
  · rw [h2 x ((hK x).mpr hx)]
    simp only [ℓ]
    ring

/-- Threshold, second kind. -/
theorem threshold_second (hr : 2 ≤ r) (t : ℕ) :
    ∃ c, Expansion (fun n =>
        ((Arrangement.stratum (half (n+1) : Set (Fin (n+1) → ℝ)) r (r+t)).ncard : ℚ) / 2^n) c ∧
      ∀ x, 15*2^(r-1) ≤ 32*x → c x = x / (2^(r-1) * r !) * (Lt r x t).coeff t := by
  obtain ⟨K, hK⟩ := exists_start r
  let ℓ : ℕ → ℚ := fun x => (Lt r x t).coeff t / (2^(r-1) * r !)
  have big : ∀ a, K ≤ a → (J (r-1) a (r+t) (r+t) : ℚ) / (r+t)! =
      a ! * ∑ x ∈ Ico K (2^(r-1)+1), (x.choose a : ℚ) * ℓ x :=
    fun a ha => entries (t := t) hK hr ha (le_refl t)
  have small : ∀ x, 2^(r-1)+1 ≤ x → ℓ x = 0 := by
    intro x hx
    simp only [ℓ]
    rw [Lt_large (by omega) hx]
    simp
  obtain ⟨c, h1, h2⟩ := large_bases big small
  refine ⟨c, ⟨h1.1, fun n => ?_⟩, fun x hx => ?_⟩
  · rw [← h1.2 n]
    change ((Arrangement.stratum (half (n+1) : Set (Fin (n+1) → ℝ)) r (r+t)).ncard : ℚ) / 2^n = _
    rw [Arrangement.second_kind]
    exact threshold_sets (by omega) (by omega) n (r+t)
  · rw [h2 x ((hK x).mpr hx)]
    simp only [ℓ]
    ring

end SignProjection.Spanning
