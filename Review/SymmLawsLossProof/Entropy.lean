module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Binary entropy and binomial coefficients -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset

def lg (x : ℝ) : ℝ := Real.logb 2 x

/-- Binary entropy in bits. -/
def H2 (p : ℝ) : ℝ := -(p * Real.logb 2 p) - (1-p) * Real.logb 2 (1-p)

/-- `(u+v) H₂(u/(u+v))`. -/
def gain (u v : ℝ) : ℝ := (u+v) * lg (u+v) - u * lg u - v * lg v

theorem gain_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : 0 < u+v) : (u+v) * H2 (u/(u+v)) = gain u v := by
  have e1 : 1 - u/(u+v) = v/(u+v) := by field_simp; ring
  have k : ∀ w : ℝ, 0 ≤ w → (u+v) * (w/(u+v) * Real.logb 2 (w/(u+v))) = w * lg w - w * lg (u+v) := by
    intro w hw
    rcases hw.eq_or_lt with rfl | hw
    · simp
    · rw [Real.logb_div hw.ne' h.ne']; unfold lg; field_simp
  unfold H2 gain
  rw [e1, mul_sub, mul_neg, k u hu, k v hv]; ring

theorem term_le {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) (h : r = 0 → u = 0) :
    u * (Real.log r - Real.log u) ≤ r - u := by
  rcases hu.eq_or_lt with rfl | hu
  · simpa using hr
  · have r0 : 0 < r := lt_of_le_of_ne hr fun h' => hu.ne' (h h'.symm)
    have := Real.log_le_sub_one_of_pos (div_pos r0 hu)
    rw [Real.log_div r0.ne' hu.ne'] at this
    calc u * (Real.log r - Real.log u) ≤ u * (r/u - 1) := mul_le_mul_of_nonneg_left this hu.le
      _ = _ := by field_simp

theorem log2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem gibbs {u v u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : 0 < u') (hv' : 0 < v') :
    gain u v ≤ u * lg ((u'+v')/u') + v * lg ((u'+v')/v') := by
  have s' : 0 < u'+v' := by linarith
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · have h1 : u = 0 := by linarith
    have h2 : v = 0 := by linarith
    subst h1 h2; simp [gain]
  have t1 := term_le hu (r := (u+v)*u'/(u'+v')) (by positivity) fun h0 => absurd h0 (by positivity)
  have t2 := term_le hv (r := (u+v)*v'/(u'+v')) (by positivity) fun h0 => absurd h0 (by positivity)
  have e : (u+v)*u'/(u'+v') + (u+v)*v'/(u'+v') = u+v := by field_simp
  rw [Real.log_div (by positivity) s'.ne', Real.log_mul h.ne' hu'.ne'] at t1
  rw [Real.log_div (by positivity) s'.ne', Real.log_mul h.ne' hv'.ne'] at t2
  unfold gain lg Real.logb
  rw [Real.log_div s'.ne' hu'.ne', Real.log_div s'.ne' hv'.ne']
  have : ((u+v) * Real.log (u+v) - u * Real.log u - v * Real.log v) / Real.log 2 ≤
      (u*(Real.log (u'+v') - Real.log u') + v*(Real.log (u'+v') - Real.log v'))/Real.log 2 := by
    refine div_le_div_of_nonneg_right ?_ log2_pos.le
    linarith
  calc _ = ((u+v) * Real.log (u+v) - u * Real.log u - v * Real.log v) / Real.log 2 := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- Near one half the entropy loss is quadratic. -/
theorem half {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : 0 < u+v) :
    u+v - (u-v)^2/((u+v)*Real.log 2) ≤ gain u v := by
  have k : ∀ w : ℝ, 0 ≤ w → w * (Real.log w - Real.log ((u+v)/2)) ≤ w*(2*w/(u+v) - 1) := by
    intro w hw
    rcases hw.eq_or_lt with rfl | hw
    · simp
    · refine mul_le_mul_of_nonneg_left ?_ hw.le
      rw [← Real.log_div hw.ne' (by positivity)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      field_simp
  have k1 := k u hu
  have k2 := k v hv
  rw [Real.log_div h.ne' two_ne_zero] at k1 k2
  have e : u*(2*u/(u+v) - 1) + v*(2*v/(u+v) - 1) = (u-v)^2/(u+v) := by field_simp; ring
  have l := log2_pos
  have : (u+v)*Real.log 2 - (u-v)^2/(u+v) ≤ (u+v)*Real.log (u+v) - u*Real.log u - v*Real.log v := by
    rw [← e]; linarith
  unfold gain lg Real.logb
  calc u+v - (u-v)^2/((u+v)*Real.log 2) = ((u+v)*Real.log 2 - (u-v)^2/(u+v))/Real.log 2 := by field_simp
    _ ≤ ((u+v)*Real.log (u+v) - u*Real.log u - v*Real.log v)/Real.log 2 := div_le_div_of_nonneg_right this l.le
    _ = _ := by ring

def term (y q j : ℕ) : ℕ := (y+q).choose j * (y^j * q^(y+q-j))

theorem term_step (y q j : ℕ) (hj : j < y+q) : term y q (j+1) * ((j+1)*q) = term y q j * ((y+q-j)*y) := by
  unfold term
  have h1 := Nat.choose_succ_right_eq (y+q) j
  obtain ⟨k, hk⟩ : ∃ k, y+q-j = k+1 := ⟨y+q-j-1, by omega⟩
  have h2 : y+q-(j+1) = k := by omega
  rw [hk] at h1 ⊢
  rw [h2]
  calc (y+q).choose (j+1) * (y^(j+1) * q^k) * ((j+1)*q) = ((y+q).choose (j+1) * (j+1)) * (y^(j+1) * q^k * q) := by ring
    _ = _ := by rw [h1]; ring

theorem term_mode (y q j : ℕ) (hj : j ≤ y+q) : term y q j ≤ term y q y := by
  rcases le_total j y with h | h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih =>
      refine le_trans ?_ (ih (by omega))
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · have : term y 0 k = 0 := by unfold term; rw [zero_pow (by omega)]; simp
        omega
      · have h1 := term_step y q k (by omega)
        have h2 : (k+1)*q ≤ (y+q-k)*y := by
          rw [mul_comm]; exact Nat.mul_le_mul (by omega) (by omega)
        have h3 : term y q k * ((k+1)*q) ≤ term y q (k+1) * ((k+1)*q) := by
          rw [h1]; exact Nat.mul_le_mul_left _ h2
        exact Nat.le_of_mul_le_mul_right h3 (by positivity)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      refine le_trans ?_ (ih (by omega))
      have hq : 0 < q := by omega
      have h1 := term_step y q (y+d) (by omega)
      have h2 : (y+q-(y+d))*y ≤ ((y+d)+1)*q := by
        rw [mul_comm ((y+d)+1)]; exact Nat.mul_le_mul (by omega) (by omega)
      have h3 : term y q ((y+d)+1) * (((y+d)+1)*q) ≤ term y q (y+d) * (((y+d)+1)*q) := by
        rw [h1]; exact Nat.mul_le_mul_left _ h2
      exact Nat.le_of_mul_le_mul_right h3 (by positivity)

theorem lg_term (y q : ℕ) (h : 0 < (y+q).choose y) :
    lg (term y q y : ℕ) = lg ((y+q).choose y : ℕ) + (y * lg y + q * lg q) := by
  have pp : ∀ k : ℕ, ((k:ℝ)^k) ≠ 0 := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · positivity
  unfold term lg
  rw [Nat.add_sub_cancel_left]
  push_cast
  rw [Real.logb_mul (by exact_mod_cast h.ne') (mul_ne_zero (pp y) (pp q)), Real.logb_mul (pp y) (pp q),
    Real.logb_pow, Real.logb_pow]

theorem total (y q : ℕ) : (y+q)^(y+q) = ∑ j ∈ range (y+q+1), term y q j := by
  rw [add_pow]; exact sum_congr rfl fun j _ => by unfold term; push_cast; ring

/-- The mass of a binomial mode. -/
theorem binom_lower (y q : ℕ) : gain y q - lg (y+q+1) ≤ lg ((y+q).choose y : ℕ) := by
  have c0 : 0 < (y+q).choose y := Nat.choose_pos (by omega)
  have h1 : (y+q)^(y+q) ≤ (y+q+1) * term y q y := by
    rw [total]
    refine (sum_le_card_nsmul _ _ _ fun j hj => term_mode y q j (by have := mem_range.1 hj; omega)).trans ?_
    simp
  have p0 : 0 < (y+q)^(y+q) := by
    rcases Nat.eq_zero_or_pos (y+q) with h | h
    · rw [h]; simp
    · positivity
  have t0 : 0 < term y q y := Nat.pos_of_mul_pos_left (lt_of_lt_of_le p0 h1)
  have h2 : lg (((y+q)^(y+q) : ℕ)) ≤ lg (((y+q+1) * term y q y : ℕ)) :=
    Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast p0) (by exact_mod_cast h1)
  have h3 : lg (((y+q+1) * term y q y : ℕ)) = lg (y+q+1) + lg (term y q y : ℕ) := by
    unfold lg; push_cast; rw [Real.logb_mul (by positivity) (by exact_mod_cast t0.ne')]
  have h4 : lg (((y+q)^(y+q) : ℕ)) = (y+q) * lg (y+q) := by unfold lg; push_cast; rw [Real.logb_pow]; push_cast; ring
  rw [h3, h4, lg_term y q c0] at h2
  unfold gain; linarith

theorem binom_upper (y q : ℕ) : lg ((y+q).choose y : ℕ) ≤ gain y q := by
  have c0 : 0 < (y+q).choose y := Nat.choose_pos (by omega)
  have h1 : term y q y ≤ (y+q)^(y+q) := by
    rw [total]; exact single_le_sum (f := term y q) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
  have pp : ∀ k : ℕ, 0 < k^k := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · positivity
  have t0 : 0 < term y q y := by
    unfold term; rw [Nat.add_sub_cancel_left]; exact Nat.mul_pos c0 (Nat.mul_pos (pp y) (pp q))
  have h2 : lg (term y q y : ℕ) ≤ lg (((y+q)^(y+q) : ℕ)) :=
    Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast t0) (by exact_mod_cast h1)
  have h4 : lg (((y+q)^(y+q) : ℕ)) = (y+q) * lg (y+q) := by unfold lg; push_cast; rw [Real.logb_pow]; push_cast; ring
  rw [h4, lg_term y q c0] at h2
  unfold gain; linarith

end FiniteMath.SymmLaws
