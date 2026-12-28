module

public import Review.SymmFixedSpace.Solution
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Explicit exponents and budget for a fixed finite field -/

@[expose] public section

namespace FiniteMath.Verification.SymmFixedBudget

open Module

variable {q t k e h n : ℕ}

theorem exponent_saving (hk : k ≤ t) (he : 12 * e ≤ k)
    (hh : t ≤ 3 * h) (ht : h ≤ t) :
    e * (k + h) ≤ k * h ∧ t * k ≤ 6 * (k * h - e * (k + h)) := by
  have a := Nat.mul_le_mul_right k hh
  have b := Nat.mul_le_mul_right t he
  have c := Nat.mul_le_mul_left e (Nat.add_le_add hk ht)
  have d : t * k + 6 * (e * (k + h)) ≤ 6 * (k * h) := by
    linarith only [a, b, c]
  rw [Nat.mul_sub]
  omega

theorem card_bound (hq : 0 < q) (hp : 2 ^ t ≤ q ^ (4 * k))
    (hk : k ≤ t) (he : 12 * e ≤ k) (hh : t ≤ 3 * h) (ht : h ≤ t)
    (hc : q ^ (k * h) ≤ n * q ^ (e * (k + h))) :
    2 ^ (t * t) ≤ n ^ 24 := by
  obtain ⟨hl, hs⟩ := exponent_saving hk he hh ht
  have hn : q ^ (k * h - e * (k + h)) ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hq (e * (k + h)))
    rw [← pow_add, Nat.sub_add_cancel hl]
    exact hc
  calc
    _ = (2 ^ t) ^ t := pow_mul _ _ _
    _ ≤ (q ^ (4 * k)) ^ t := Nat.pow_le_pow_left hp _
    _ = q ^ (4 * (t * k)) := by rw [← pow_mul, mul_assoc, mul_comm k t]
    _ ≤ q ^ (4 * (6 * (k * h - e * (k + h)))) :=
      Nat.pow_le_pow_right hq (Nat.mul_le_mul_left 4 hs)
    _ = (q ^ (k * h - e * (k + h))) ^ 24 := by
      rw [← pow_mul, ← mul_assoc, mul_comm (4 * 6)]
      rfl
    _ ≤ _ := Nat.pow_le_pow_left hn _

variable {F : Type*} [Field F] [Fintype F] {ι : Type*} [Fintype ι]

theorem card_bound_of_cover (S : ι → Submodule F (Fin t → F))
    (hp : 2 ^ t ≤ Fintype.card F ^ (4 * k)) (hk : k ≤ t) (he : 12 * e ≤ k)
    (cover : ∀ A : (Fin t → F) →ₗ[F] (Fin k → F), ∃ i,
      t ≤ 3 * finrank F (S i) ∧ finrank F ((S i).map A) ≤ e) :
    2 ^ (t * t) ≤ Fintype.card ι ^ 24 := by
  obtain ⟨i, hi, hc⟩ := SymmFixedSpace.exists_pow_le_card_mul_of_cover S k e
    (fun i => t ≤ 3 * finrank F (S i)) cover
  exact card_bound Fintype.card_pos hp hk he hi
    (by simpa using (S i).finrank_le) hc

noncomputable def epsilon (q : ℕ) : ℝ := 1 / (48 * Real.logb 2 q)

theorem log_lower (hq : 1 < q) : 1 ≤ Real.logb 2 q := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  simpa [Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)] using
    Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by norm_num) h

theorem parameters (hq : 1 < q) (hk : k = ⌊24 * epsilon q * t⌋₊)
    (he : e = ⌊epsilon q * t⌋₊) (hl : 12 * epsilon q * t ≤ k) :
    q ^ (2 * k) ≤ 2 ^ t ∧ 2 ^ t ≤ q ^ (4 * k) ∧ k ≤ t ∧ 12 * e ≤ k := by
  have hlog := log_lower hq
  have hp : 0 < Real.logb 2 q := by linarith
  have heps : 0 < epsilon q := by unfold epsilon; positivity
  have hid : epsilon q * (48 * Real.logb 2 q) = 1 :=
    div_mul_cancel₀ _ (by positivity)
  have hu : (k : ℝ) ≤ 24 * epsilon q * t := hk ▸ Nat.floor_le (by positivity)
  have ha := mul_le_mul_of_nonneg_right hu hp.le
  have hb := mul_le_mul_of_nonneg_right hl hp.le
  have hc := congrArg (fun x : ℝ => x * t) hid
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · suffices (q : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ t by exact_mod_cast this
    apply (Real.logb_le_logb (show (1 : ℝ) < 2 by norm_num)
      (by positivity) (by positivity)).mp
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast
    linarith only [ha, hc]
  · suffices (2 : ℝ) ^ t ≤ (q : ℝ) ^ (4 * k) by exact_mod_cast this
    apply (Real.logb_le_logb (show (1 : ℝ) < 2 by norm_num)
      (by positivity) (by positivity)).mp
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast
    linarith only [hb, hc]
  · suffices (k : ℝ) ≤ t by exact_mod_cast this
    linarith only [ha, hc, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) k),
      Nat.cast_nonneg (α := ℝ) k]
  · have hu' : (e : ℝ) ≤ epsilon q * t := he ▸ Nat.floor_le (by positivity)
    suffices 12 * (e : ℝ) ≤ k by exact_mod_cast this
    linarith only [hu', hl]

theorem floor_lower (hq : 1 < q) (ht : 4 * Real.logb 2 q ≤ t) :
    12 * epsilon q * t ≤ (⌊24 * epsilon q * t⌋₊ : ℕ) := by
  have hp : 0 < Real.logb 2 q := by linarith [log_lower hq]
  have heps : 0 < epsilon q := by unfold epsilon; positivity
  have hid : epsilon q * (48 * Real.logb 2 q) = 1 :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [hid, mul_le_mul_of_nonneg_left ht heps.le,
    Nat.lt_floor_add_one (24 * epsilon q * t)]

theorem exceeds_budget (hq : 1 < q) (ht : 0 < t) (hn : 2 ^ (t * t) ≤ n ^ 24) :
    (2 : ℝ) ^ (epsilon q * (t : ℝ) ^ 2) < n := by
  by_contra! hb
  have ha : (2 : ℝ) ^ (t * t) ≤ (n : ℝ) ^ 24 := by exact_mod_cast hn
  have hc := ha.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hb 24)
  have hd := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by positivity) hc
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    Real.logb_rpow (by norm_num) (by norm_num)] at hd
  push_cast at hd
  have hp : 0 < Real.logb 2 q := by linarith [log_lower hq]
  have hu : epsilon q ≤ 1 / 48 := by
    unfold epsilon
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [log_lower hq]
  linarith only [hd, mul_le_mul_of_nonneg_right hu (sq_nonneg (t : ℝ)),
    show 0 < (t : ℝ) ^ 2 by positivity]

/-- The quantitative part of the fixed-prime obstruction, after geometry. -/
theorem fixed_prime (S : ι → Submodule F (Fin t → F))
    (hq : q = Fintype.card F) (ht : 4 * Real.logb 2 q ≤ t)
    (hk : k = ⌊24 * epsilon q * t⌋₊) (he : e = ⌊epsilon q * t⌋₊)
    (cover : ∀ A : (Fin t → F) →ₗ[F] (Fin k → F), ∃ i,
      t ≤ 3 * finrank F (S i) ∧ finrank F ((S i).map A) ≤ e) :
    q ^ (2 * k) ≤ 2 ^ t ∧ 2 ^ (t * t) ≤ Fintype.card ι ^ 24 ∧
      (2 : ℝ) ^ (epsilon q * (t : ℝ) ^ 2) < Fintype.card ι := by
  subst q
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨ha, hb, hc, hd⟩ := parameters hq hk he (by rw [hk]; exact floor_lower hq ht)
  have hn := card_bound_of_cover S hb hc hd cover
  have ht' : (0 : ℝ) < t := by linarith [log_lower hq]
  exact ⟨ha, hn, exceeds_budget hq (by exact_mod_cast ht') hn⟩

end FiniteMath.Verification.SymmFixedBudget
