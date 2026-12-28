module

public import Review.MarginPolyExtra.Envelope

@[expose] public section

/-! # Exact lifting by one bit and a bound from the largest lower-precision translate -/

noncomputable section
namespace MarginPoly
open Finset MarginGood MarginCost MeasureTheory
open scoped Classical ComplexConjugate

variable {n d s t : ℕ}

def direction (u : Point n s) : Fin n → T := fun i => ZMod.toAddCircle (u (some i))

def freq (u : Point n s) (x : Fin n → Bool) : ZMod (2 ^ s) :=
  ∑ i, (if x i then u (some i) else 0)

def atom (x : Fin n → Bool) (y : Fin n → T) : ℂ :=
  ∏ i, (if x i then e (y i) else 1)

lemma atom_norm (x : Fin n → Bool) (y : Fin n → T) : ‖atom x y‖ = 1 := by
  unfold atom
  rw [norm_prod]
  apply prod_eq_one
  intro i _
  split_ifs <;> simp [e_norm]

lemma atom_add (x : Fin n → Bool) (y : Fin n → T) (u : Point n s) :
    atom x (y + direction u) = atom x y * e (ZMod.toAddCircle (freq u x)) := by
  unfold atom freq direction
  rw [map_sum, e_sum, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases h : x i <;> simp [e_zero, e_add]

/-- Doubling the step reduces its precision. -/
lemma double_circle (a : ZMod (2 ^ (s + 1))) :
    (2 : ℕ) • ZMod.toAddCircle a =
      ZMod.toAddCircle (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ s)) (ZMod (2 ^ s)) a) := by
  obtain ⟨m, hm⟩ := ZMod.natCast_zmod_surjective a
  subst a
  rw [ZMod.toAddCircle_natCast, map_natCast (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ s)) (ZMod (2 ^ s))), ZMod.toAddCircle_natCast, ← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  push_cast
  rw [pow_succ]
  field_simp

lemma double_direction (u : Point n (s + 1)) : (2 : ℕ) • direction u = direction (prev u) := by
  funext i
  exact double_circle (u (some i))

lemma freq_prev (u : Point n (s + 1)) (x : Fin n → Bool) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ s)) (ZMod (2 ^ s)) (freq u x) = freq (prev u) x := by
  unfold freq
  rw [map_sum]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp [prev]

lemma translate_transform (u : Point n s) (d : ℕ) (y : Fin n → T) :
    transform (indicator d u) (y + direction u) =
    transform (indicator d u) y * e (ZMod.toAddCircle (u none)) := by
  unfold transform
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  change (indicator d u x : ℂ) * atom x (y + direction u) =
    (indicator d u x : ℂ) * atom x y * e _
  rw [atom_add]
  by_cases a : admits u x
  · rw [show freq u x = _ from a, mul_assoc]
  · simp [indicator, a]

lemma height_period (u : Point n s) (d : ℕ) (y : Fin n → T) (m : ℕ) :
    height d u (y + m • direction u) = height d u y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_nsmul, one_smul, ← add_assoc]
    unfold height at ih ⊢
    rw [translate_transform, norm_mul, e_norm, mul_one]
    exact ih

lemma second_sign (u : Point n (s + 1)) (x : Fin n → Bool) (a : admits (prev u) x)
    (b : ¬ admits u x) :
    e (ZMod.toAddCircle (freq u x - u none)) = -1 := by
  let v := freq u x - u none
  have dbl : (2 : ℕ) • ZMod.toAddCircle v = 0 := by
    rw [double_circle, show v = _ from rfl, map_sub, freq_prev, ZMod.toAddCircle_eq_zero, sub_eq_zero]
    exact a
  have z : e (ZMod.toAddCircle v) ≠ 1 := fun h => b (sub_eq_zero.mp
    (ZMod.toAddCircle_eq_zero.mp (e_eq_one h)))
  have z' : (e (ZMod.toAddCircle v) + 1) * (e (ZMod.toAddCircle v) - 1) = 0 := by
    rw [two_smul] at dbl
    have h := congrArg e dbl
    rw [e_add, e_zero] at h
    linear_combination h
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 z').resolve_right (sub_ne_zero.2 z))

/-- The new transform is the sum of two translates of the old one, up to phase. -/
theorem two_translates (u : Point n (s + 1)) (d : ℕ) (y : Fin n → T) :
    2 * transform (indicator d u) y = transform (indicator d (prev u)) y +
      e (-ZMod.toAddCircle (u none)) * transform (indicator d (prev u)) (y + direction u) := by
  unfold transform
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  change 2 * ((indicator d u x : ℂ) * atom x y) =
    (indicator d (prev u) x : ℂ) * atom x y +
      e _ * ((indicator d (prev u) x : ℂ) * atom x (y + direction u))
  rw [atom_add]
  by_cases w : ∑ i, (x i).toNat = d
  swap
  · simp [indicator, w]
  by_cases a : admits u x
  · have b : admits (prev u) x := by
      change freq (prev u) x = _
      rw [← freq_prev, show freq u x = _ from a]
      rfl
    have c : e (-ZMod.toAddCircle (u none)) * e (ZMod.toAddCircle (freq u x)) = 1 := by
      rw [← e_add, show freq u x = _ from a, neg_add_cancel, e_zero]
    simp [indicator, w, a, b]
    linear_combination -atom x y * c
  by_cases b : admits (prev u) x
  · have c : e (-ZMod.toAddCircle (u none)) * e (ZMod.toAddCircle (freq u x)) = -1 := by
      rw [← e_add, add_comm, ← sub_eq_add_neg, ← map_sub]
      exact second_sign u x b a
    simp [indicator, w, a, b]
    linear_combination -atom x y * c
  · simp [indicator, w, a, b]

lemma height_add (u : Point n (s + 1)) (d : ℕ) (y : Fin n → T) :
    height d u y ≤ height d (prev u) y + height d (prev u) (y + direction u) := by
  have a := norm_add_le (transform (indicator d (prev u)) y)
    (e (-ZMod.toAddCircle (u none)) * transform (indicator d (prev u)) (y + direction u))
  rw [← two_translates, norm_mul, norm_mul, e_norm, one_mul, Complex.norm_ofNat] at a
  unfold height
  rw [← add_div, ← mul_add, pow_succ, mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a (by positivity)) (Nat.cast_nonneg _)

lemma height_max (u : Point n s) (d : ℕ) (y : Fin n → T) : height d u y ≤ height d u 0 := by
  have eq : transform (indicator d u) 0 = ((∑ x, indicator d u x : ℝ) : ℂ) := by
    simp [transform, e_zero]
  have pos (x : Fin n → Bool) : 0 ≤ indicator d u x := by
    unfold indicator; split_ifs <;> norm_num
  unfold height
  rw [eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun x _ => pos x)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold transform
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => le_of_eq ?_)
  change ‖(indicator d u x : ℂ) * atom x y‖ = _
  rw [norm_mul, atom_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pos _)]

/-- For Q = 2^k the full transform is bounded by Q times one of Q translates. -/
theorem max_translate (w : Lift n) (d s k : ℕ) (y : Fin n → T) :
    ∃ z : ℕ, z < 2 ^ k ∧ height d (reduce (s + k) w) y ≤
      2 ^ k * height d (reduce s w) (y + z • direction (reduce (s + k) w)) := by
  induction k generalizing y with
  | zero => exact ⟨0, by norm_num, by simp⟩
  | succ k ih =>
    let u := reduce (s + k + 1) w
    let v := reduce (s + k) w
    have pr : prev u = v := prev_reduce w _
    have dr : (2 : ℕ) • direction u = direction v := by rw [double_direction, pr]
    have b := height_add u d y
    rw [pr] at b
    obtain ⟨i, hi, bd⟩ : ∃ i : ℕ, i ≤ 1 ∧ height d u y ≤
        2 * height d v (y + i • direction u) := by
      rcases le_total (height d v y) (height d v (y + direction u)) with h | h
      · exact ⟨1, le_rfl, by rw [one_smul]; linarith⟩
      · exact ⟨0, by decide, by simp only [zero_smul, add_zero]; linarith⟩
    obtain ⟨z, hz, h⟩ := ih (y + i • direction u)
    refine ⟨i + z * 2, by rw [pow_succ]; omega, ?_⟩
    change height d u y ≤ _ * height d _ (y + (i + z * 2) • direction u)
    rw [add_nsmul, ← smul_smul, dr, ← add_assoc, pow_succ, mul_comm _ (2 : ℝ), mul_assoc]
    exact bd.trans (mul_le_mul_of_nonneg_left h (by norm_num))

end MarginPoly
