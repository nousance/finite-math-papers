module

public import Review.DiagonalExpansionProof.Phase

@[expose] public section

/-! # The Gram bound integrated, and mixed products -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset MeasureTheory
open scoped Nat Classical

variable {n : ℕ} {Λ : Type} [Fintype Λ]

/-- t^a e^(-ct) for t > 0. -/
def hh (c : ℝ) (a : ℕ) : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator fun t => t ^ a * Real.exp (-(c * t))

theorem hh_int {c : ℝ} (hc : 0 < c) (a : ℕ) : ∫ t, hh c a t = (1 / c) ^ (a + 1) * a ! := by
  rw [hh, integral_indicator measurableSet_Ioi]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (a : ℝ) + 1) (r := c) (by positivity) hc
  rw [Real.Gamma_nat_eq_factorial] at h
  rw [show ((1 / c) ^ (a + 1) : ℝ) = (1 / c) ^ ((a : ℝ) + 1) by rw [← Real.rpow_natCast]; push_cast; rfl, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp [Real.rpow_natCast]

theorem hh_integrable {c : ℝ} (hc : 0 < c) (a : ℕ) : Integrable (hh c a) := by
  by_contra h
  have h1 := hh_int hc a
  rw [integral_undef h] at h1
  have : 0 < (1 / c) ^ (a + 1) * (a ! : ℝ) := by positivity
  linarith

/-- Σ_φ Σ_σ c(φ) c(φσ) ≤ (e η)^(-n) ∏ (1 - η σ_l)^(-1). -/
theorem gram_le (X : Fin n → Λ → ℝ) (s : Λ → ℝ) (hX : ∀ a b, ∑ i, X i a * X i b = if a = b then s a else 0) {η : ℝ} (hη : 0 < η)
    (hs : ∀ a, η * s a < 1) :
    ∑ f : Fin n → Λ, ∑ g : Equiv.Perm (Fin n), word X f * word X (f ∘ g) ≤ (η * Real.exp 1)⁻¹ ^ n * ∏ a, 1 / (1 - η * s a) := by
  have h1 : ∀ f : Fin n → Λ, ∑ g : Equiv.Perm (Fin n), word X f * word X (f ∘ g) =
      ∑ g : Fin n → Λ, if cnt f = cnt g then word X f * word X g * ∏ b, ((cnt f b)! : ℝ) else 0 := by
    intro f
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun g : Equiv.Perm (Fin n) => f ∘ g) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_congr rfl (g := fun _ => word X f * word X g) (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, count f g]
    split_ifs with h
    · rw [nsmul_eq_mul]; push_cast; ring
    · simp
  have pt : ∀ t : Λ → ℝ, (∑ f : Fin n → Λ, ∑ g : Fin n → Λ, if cnt f = cnt g then word X f * word X g * ∏ b, hh 1 (cnt f b) (t b) else 0) ≤
      (η * Real.exp 1)⁻¹ ^ n * ∏ b, hh (1 - η * s b) 0 (t b) := by
    intro t
    by_cases ht : ∀ b, 0 < t b
    · have h2 := pointwise X s hX hη t fun b => (ht b).le
      have e1 : ∀ f : Fin n → Λ, ∏ b, hh 1 (cnt f b) (t b) = (∏ b, t b ^ cnt f b) * Real.exp (-∑ b, t b) := by
        intro f
        rw [← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib]
        refine prod_congr rfl fun b _ => ?_
        rw [hh, Set.indicator_of_mem (show t b ∈ Set.Ioi (0 : ℝ) from ht b), one_mul]
      have e2 : ∏ b, hh (1 - η * s b) 0 (t b) = Real.exp (η * ∑ b, s b * t b) * Real.exp (-∑ b, t b) := by
        rw [← Real.exp_add, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, Real.exp_sum]
        refine prod_congr rfl fun b _ => ?_
        rw [hh, Set.indicator_of_mem (show t b ∈ Set.Ioi (0 : ℝ) from ht b), pow_zero, one_mul]
        congr 1; ring
      have e3 : (∑ f : Fin n → Λ, ∑ g : Fin n → Λ, if cnt f = cnt g then word X f * word X g * ∏ b, hh 1 (cnt f b) (t b) else 0) =
          (∑ f : Fin n → Λ, ∑ g : Fin n → Λ, if cnt f = cnt g then word X f * word X g * ∏ b, t b ^ cnt f b else 0) * Real.exp (-∑ b, t b) := by
        rw [sum_mul]; refine sum_congr rfl fun f _ => ?_
        rw [sum_mul]; refine sum_congr rfl fun g _ => ?_
        rw [e1]; split_ifs <;> ring
      rw [e3, e2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    · push Not at ht
      obtain ⟨b, hb⟩ := ht
      have z : ∀ c a, hh c a (t b) = 0 := fun c a => Set.indicator_of_notMem (by simpa using hb) _
      rw [prod_eq_zero (mem_univ b) (z _ _), mul_zero]
      refine le_of_eq (sum_eq_zero fun f _ => sum_eq_zero fun g _ => ?_)
      rw [prod_eq_zero (mem_univ b) (z _ _)]; simp
  have c0 : ∀ b, 0 < 1 - η * s b := fun b => by linarith [hs b]
  have i1 : ∀ f : Fin n → Λ, Integrable fun t : Λ → ℝ => ∏ b, hh 1 (cnt f b) (t b) := fun f =>
    Integrable.fintype_prod fun b => hh_integrable one_pos _
  have i2 : Integrable fun t : Λ → ℝ => ∏ b, hh (1 - η * s b) 0 (t b) := Integrable.fintype_prod fun b => hh_integrable (c0 b) _
  have i3 : ∀ f g : Fin n → Λ, Integrable fun t : Λ → ℝ => if cnt f = cnt g then word X f * word X g * ∏ b, hh 1 (cnt f b) (t b) else 0 := by
    intro f g; split_ifs
    · exact (i1 f).const_mul _
    · exact integrable_zero _ _ _
  have h3 := integral_mono (integrable_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ => i3 f g) (i2.const_mul _) pt
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod, integral_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ => i3 f g] at h3
  rw [sum_congr rfl fun f _ => h1 f]
  have e4 : ∀ b, ∫ t, hh (1 - η * s b) 0 t = 1 / (1 - η * s b) := fun b => by rw [hh_int (c0 b)]; simp
  rw [prod_congr rfl fun b _ => e4 b] at h3
  refine le_trans (le_of_eq ?_) h3
  refine sum_congr rfl fun f _ => ?_
  rw [integral_finsetSum _ fun g _ => i3 f g]
  refine sum_congr rfl fun g _ => ?_
  split_ifs
  · rw [integral_const_mul, integral_fintype_prod_volume_eq_prod]
    congr 1
    exact prod_congr rfl fun b _ => by rw [hh_int one_pos]; simp
  · simp

/-- The sum over rearrangements. -/
def sym (X : Fin n → Λ → ℝ) (f : Fin n → Λ) : ℝ := ∑ g : Equiv.Perm (Fin n), word X (f ∘ g)

theorem sym_comp (X : Fin n → Λ → ℝ) (f : Fin n → Λ) (s : Equiv.Perm (Fin n)) : sym X (f ∘ s) = sym X f := by
  rw [sym, sym]
  exact Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun g => rfl

/-- On a set of words that is closed under rearrangement the mixed form is a Gram form. -/
theorem polar (X Y : Fin n → Λ → ℝ) (p : (Λ → ℕ) → Prop) :
    (n ! : ℝ) * ∑ f : Fin n → Λ with p (cnt f), word X f * sym Y f = ∑ f : Fin n → Λ with p (cnt f), sym X f * sym Y f := by
  have h : ∀ s : Equiv.Perm (Fin n), ∑ f : Fin n → Λ with p (cnt f), word X (f ∘ s) * sym Y f =
      ∑ f : Fin n → Λ with p (cnt f), word X f * sym Y f := by
    intro s
    refine sum_bij' (fun f _ => f ∘ s) (fun f _ => f ∘ s.symm) ?_ ?_ ?_ ?_ ?_
    · intro f hf; simp only [mem_filter, mem_univ, true_and] at hf ⊢; rw [cnt_comp]; exact hf
    · intro f hf; simp only [mem_filter, mem_univ, true_and] at hf ⊢; rw [cnt_comp]; exact hf
    · intro f _; ext i; simp
    · intro f _; ext i; simp
    · intro f _; rw [sym_comp]
  have h2 : ∑ f : Fin n → Λ with p (cnt f), sym X f * sym Y f =
      ∑ s : Equiv.Perm (Fin n), ∑ f : Fin n → Λ with p (cnt f), word X (f ∘ s) * sym Y f := by
    rw [sum_comm]; exact sum_congr rfl fun f _ => by rw [sym, sum_mul]
  rw [h2, sum_congr rfl fun s _ => h s, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem mixed (X Y : Fin n → Λ → ℝ) (p : (Λ → ℕ) → Prop) :
    |∑ f : Fin n → Λ with p (cnt f), word X f * sym Y f| ≤ (∑ f : Fin n → Λ, word X f * sym X f + ∑ f : Fin n → Λ, word Y f * sym Y f) / 2 := by
  have hn : (0 : ℝ) < n ! := by positivity
  have h1 := polar X Y p
  have h2 := polar X X fun _ => True
  have h3 := polar Y Y fun _ => True
  simp only [filter_true] at h2 h3
  have h4 : |∑ f : Fin n → Λ with p (cnt f), sym X f * sym Y f| ≤ (∑ f : Fin n → Λ, sym X f * sym X f + ∑ f : Fin n → Λ, sym Y f * sym Y f) / 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _).trans ?_
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun f _ => ?_
    rw [abs_mul]
    nlinarith [sq_nonneg (|sym X f| - |sym Y f|), sq_abs (sym X f), sq_abs (sym Y f)]
  rw [← h1, ← h2, ← h3, abs_mul, abs_of_pos hn] at h4
  have h5 : (n ! : ℝ) * |∑ f : Fin n → Λ with p (cnt f), word X f * sym Y f| ≤
      n ! * ((∑ f : Fin n → Λ, word X f * sym X f + ∑ f : Fin n → Λ, word Y f * sym Y f) / 2) := by linarith
  exact le_of_mul_le_mul_left h5 hn

end DiagonalExpansion
