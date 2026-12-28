module

public import FiniteMath.FiniteLaw.JSSMultiplicityFinite
public import FiniteMath.FiniteLaw.JSSMultiplicityAssembly
public import FiniteMath.FiniteLaw.JSSMultiplicityLabels

@[expose] public section

/-!
# Exponential assembly for canonical finite event families

The finite indexed Bonferroni inequality combines two separately proved
probability inputs: distinct-label intersections and the off-union mass.
-/

noncomputable section
namespace JSS.Multiplicity
open Finset Filter
open scoped Classical

theorem label_card_polynomial {F : Type*} (G : Finset F) (n k : ℕ) :
    (Fintype.card (Label G n k) : ℝ) ≤
      (2 + 2 * (G.card : ℝ)^k) * ((n : ℝ) + 1)^(k+1) := by
  have hc (j : ℕ) : (n.choose j : ℝ) ≤ ((n : ℝ) + 1)^j :=
    (show (n.choose j : ℝ) ≤ (n : ℝ)^j by exact_mod_cast Nat.choose_le_pow n j).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) j)
  have hp : ((n : ℝ) + 1)^k ≤ ((n : ℝ) + 1)^(k+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [card_label]
  push_cast
  have h1 := mul_le_mul_of_nonneg_left ((hc k).trans hp) (show (0:ℝ) ≤ 2 by norm_num)
  have h2 := mul_le_mul_of_nonneg_left (hc (k+1))
    (show 0 ≤ 2 * (G.card : ℝ)^k by positivity)
  nlinarith only [h1, h2]

theorem finite_tail_expansion
    {Ω L : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Fintype (L n)]
    (w : ∀ n, Ω n → ℝ) (hw : ∀ n x, 0 ≤ w n x)
    (E : ∀ n, L n → Ω n → Prop) (tail : ∀ n, Ω n → Prop)
    {θ T M C A : ℝ} (hθ : 0 ≤ θ) (hθM : θ < M)
    (hT : 0 < T) (hTM : T < M) (hC : 0 ≤ C) (d : ℕ)
    (hcard : ∀ n, (Fintype.card (L n) : ℝ) ≤ A * ((n : ℝ) + 1)^d)
    (hc : ∀ n l x, E n l x → tail n x)
    (hp : ∀ᶠ n : ℕ in atTop, ∀ l m : L n, l ≠ m →
      eventMass (w n) (fun x => E n l x ∧ E n m x) ≤ C * θ^n)
    (hr : ∀ᶠ n : ℕ in atTop,
      eventMass (w n) (fun x => tail n x ∧ ¬∃ l, E n l x) ≤ T^n) :
    ∃ B : ℝ, 0 < B ∧ B < M ∧ ∀ᶠ n : ℕ in atTop,
      |eventMass (w n) (tail n) - ∑ l, eventMass (w n) (E n l)| ≤ B^n := by
  let ρ := max θ T
  have hρ : 0 < ρ := hT.trans_le (le_max_right _ _)
  have hρM : ρ < M := max_lt hθM hTM
  apply absorb_error hρ hρM (show 0 ≤ A^2*C+1 by positivity) (d*2)
  filter_upwards [hp, hr] with n hp' hr'
  have hf := finite_tail_error (w n) (hw n) (E n) (tail n)
    (mul_nonneg hC (pow_nonneg hθ n)) hp' (hc n)
  have hcard2 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (Fintype.card (L n))) (hcard n) 2
  rw [mul_pow, ← pow_mul] at hcard2
  have hθn : θ^n ≤ ρ^n := pow_le_pow_left₀ hθ (le_max_left _ _) n
  have hTn : T^n ≤ ρ^n := pow_le_pow_left₀ hT.le (le_max_right _ _) n
  have hP : (1 : ℝ) ≤ ((n : ℝ)+1)^(d*2) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hpair : (Fintype.card (L n) : ℝ)^2 * (C*θ^n) ≤
      (A^2 * ((n : ℝ)+1)^(d*2)) * (C*ρ^n) :=
    mul_le_mul hcard2 (mul_le_mul_of_nonneg_left hθn hC)
      (mul_nonneg hC (pow_nonneg hθ n)) (by positivity)
  have hrest : eventMass (w n) (fun x => tail n x ∧ ¬∃ l, E n l x) ≤
      ((n : ℝ)+1)^(d*2) * ρ^n :=
    (hr'.trans hTn).trans (le_mul_of_one_le_left (pow_nonneg hρ.le n) hP)
  calc
    _ ≤ (Fintype.card (L n) : ℝ)^2 * (C*θ^n) +
        eventMass (w n) (fun x => tail n x ∧ ¬∃ l, E n l x) := hf
    _ ≤ (A^2 * ((n : ℝ)+1)^(d*2)) * (C*ρ^n) +
        ((n : ℝ)+1)^(d*2) * ρ^n := add_le_add hpair hrest
    _ = (A^2*C+1) * ((n : ℝ)+1)^(d*2) * ρ^n := by ring

end JSS.Multiplicity
