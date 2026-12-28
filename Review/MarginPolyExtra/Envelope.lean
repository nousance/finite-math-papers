module

public import Review.MarginPolyExtra.Initial

@[expose] public section

/-! # Extraction of the exact column weight and the two starting moments -/

noncomputable section
namespace MarginPoly
open Finset MarginGood MarginCost MeasureTheory
open scoped Classical ComplexConjugate

variable {n d t : ℕ} {η p : ℝ}

def indicator (d : ℕ) (u : Point n t) (x : Fin n → Bool) : ℝ :=
  if ∑ i, (x i).toNat = d then (if admits u x then 1 else 0) else 0

def height (d : ℕ) (u : Point n t) (y : Fin n → T) : ℝ :=
  (2 : ℝ) ^ t * ‖transform (indicator d u) y‖ / n.choose d

def denom (n d : ℕ) : ℝ := total n d / (n.choose d : ℝ) ^ n

def envelope (p : ℝ) (d : ℕ) (y : Fin n → T) : ℝ :=
  (Psi p y + 2 * ((n : ℝ) ^ 10)⁻¹) / (n.choose d * MarginLower.rowWeight p n d)

lemma denom_nonneg (n d : ℕ) : 0 ≤ denom n d := div_nonneg (total_nonneg n d) (by positivity)

lemma height_nonneg (d : ℕ) (u : Point n t) (y : Fin n → T) : 0 ≤ height d u y := by
  unfold height; positivity

@[fun_prop] lemma continuous_height (d : ℕ) (u : Point n t) : Continuous (height d u) := by
  unfold height; fun_prop

@[fun_prop] lemma continuous_envelope (p : ℝ) (d : ℕ) :
    Continuous (envelope (n := n) p d) := by
  have := continuous_Psi (M := n) p
  unfold envelope; fun_prop

lemma small_of_height {u : Point n t} {C : ℝ} (dn : d ≤ n)
    (h : (∫ y, height d u y ^ n) ≤ C * (2 : ℝ) ^ t * denom n d) : Small C d u := by
  have b : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos dn
  simp only [height, div_pow, mul_pow, integral_div, integral_const_mul, denom,
    ← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right (pow_pos b n)).1 h

namespace Start

abbrev Char (t : ℕ) := Grp (fun _ : Fin 1 => t)

def phase (w : Lift n) (z : Char t) : Fin n → T := fun i => pairing (array w t i) z

lemma col_exact {E : (Fin n → Bool) → Prop} (ev : ∀ x, (∑ i, (x i).toNat) = d → E x)
    (w : Lift n) (t : ℕ) (y : Fin n → T) :
    (MarginLower.rowWeight p n d : ℂ) * transform (indicator d (reduce t w)) y =
      ∫ u : T, transform (law p E (array w t) (fun _ => red t (w none))) (fun i => y i + u) *
        conj (e u) ^ d := by
  rw [column_select]
  unfold transform
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  have eq : pick (array w t) x = (fun _ => red t (w none)) ↔ admits (reduce t w) x := by
    have a (k : Fin 1) : pick (array w t) x k =
        ∑ i, (if x i then red t (w (some i)) else 0) := by
      unfold pick
      rw [Finset.sum_apply]
      apply sum_congr rfl
      intro i _
      split_ifs <;> rfl
    constructor
    · intro h
      exact (a 0).symm.trans (congrFun h 0)
    · intro h
      exact funext fun k => (a k).trans h
  by_cases h : ∑ i, (x i).toNat = d
  · by_cases ok : admits (reduce t w) x <;> simp [indicator, law, h, ev x h, eq, ok, row_bits]
  · simp [indicator, h]

lemma unique_phase {w : Lift n} {I : Finset (Fin n)}
    (hn : 2 ≤ n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (sep : Separated I (11 / η * Real.log n) (array w t)) (y : Fin n → T) :
    ∃ z₀ : Char t, ∀ u : T, ∀ z : Char t, z ≠ z₀ →
      ∏ i, K p (y i + u + phase w z i) ≤ ((n : ℝ) ^ 10)⁻¹ := by
  by_cases h : ∃ z : Char t, ∃ u : T,
      ((n : ℝ) ^ 10)⁻¹ < ∏ i, K p (y i + u + phase w z i)
  · obtain ⟨z₀, u₀, h0⟩ := h
    have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have lg : 0 < Real.log n := Real.log_pos (by linarith)
    refine ⟨z₀, fun u z hz => not_lt.1 fun h => ?_⟩
    refine one_large (S := 11 / η * Real.log n) (by linarith : 0 < p) (by linarith)
      (by positivity) (phase w z) (phase w z₀) ?_ ?_ y u u₀ h h0
    · intro a
      refine (sep (z - z₀) (sub_ne_zero.2 hz) a).trans ?_
      simp only [phase, pairing_sub]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    · rw [Real.log_inv, Real.log_pow, neg_neg]
      have b : 8 * (η * (1 / 2)) * (11 / η * Real.log n) ≤
          8 * (p * (1 - p)) * (11 / η * Real.log n) := by
        have := variance_lower hη p1 p2
        gcongr
      have e : 8 * (η * (1 / 2)) * (11 / η * Real.log n) = 44 * Real.log n := by field_simp; ring
      push_cast
      linarith
  · push Not at h
    exact ⟨0, fun u z _ => h z u⟩

theorem envelope_at {w : Lift n} (hn : 2 ≤ n) (hη : 0 < η) (p1 : η ≤ p)
    (p2 : p ≤ 1 - η) (hd : (d : ℝ) = p * n) (seed : Seed η p d t w) (y : Fin n → T) :
    ∃ z : Char t, height d (reduce t w) y ≤ envelope p d (y + phase w z) := by
  obtain ⟨I, E, ev, sep, good⟩ := seed
  obtain ⟨z₀, hz⟩ := unique_phase hn hη p1 p2 sep y
  let f := law p E (array w t) (fun _ => red t (w none))
  let β := ((n : ℝ) ^ 10)⁻¹
  have col : (2 : ℝ) ^ t * ∫ u : T, ‖transform f (fun i => y i + u)‖ ≤
      Psi p (y + phase w z₀) + 2 * β := by
    rw [← integral_const_mul]
    calc _ ≤ ∫ u : T, (∏ i, K p (y i + phase w z₀ i + u) + 2 * β) := by
          apply integral_mono (integrable_of_continuous (by fun_prop))
            (integrable_of_continuous (by fun_prop))
          intro u
          obtain ⟨z, h⟩ := good (fun i => y i + u) (fun _ => red t (w none))
          have e : ∏ i, K p (y i + phase w z₀ i + u) = ∏ i, K p (y i + u + phase w z₀ i) :=
            prod_congr rfl fun i _ => by rw [add_right_comm]
          have P0 : 0 ≤ ∏ i, K p (y i + u + phase w z₀ i) := prod_nonneg fun _ _ => K_nonneg _ _
          change (2 : ℝ) ^ t * ‖transform f (fun i => y i + u)‖ ≤
            ∏ i, K p (y i + phase w z₀ i + u) + 2 * β
          rw [e, ← MarginSingle.gr_one (fun _ => t)]
          refine h.trans ?_
          change (∏ i, K p (y i + u + phase w z i)) + β ≤ _
          have b0 : 0 ≤ β := by unfold β; positivity
          by_cases e : z = z₀
          · subst e; linarith
          · have z' : ∏ i, K p (y i + u + phase w z i) ≤ β := hz u z e
            linarith
      _ = _ := by
          rw [integral_add (integrable_of_continuous (by fun_prop)) (integrable_const _)]
          simp [Psi]
  have b : 0 < MarginLower.rowWeight p n d := by
    rw [weight_exp (by linarith : 0 < p) (by linarith) hd]
    positivity
  have ext : MarginLower.rowWeight p n d * ‖transform (indicator d (reduce t w)) y‖ ≤
      ∫ u : T, ‖transform f (fun i => y i + u)‖ := by
    rw [← show ‖(MarginLower.rowWeight p n d : ℂ)‖ = MarginLower.rowWeight p n d by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos b], ← norm_mul, col_exact ev]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext u
    simp [f, e_norm]
  refine ⟨z₀, ?_⟩
  unfold height envelope
  rw [mul_comm (n.choose d : ℝ), ← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [le_div_iff₀ b, mul_assoc, mul_comm _ (MarginLower.rowWeight p n d)]
  exact (mul_le_mul_of_nonneg_left ext (by positivity)).trans col

end Start
end MarginPoly
