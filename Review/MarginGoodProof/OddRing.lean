module

public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Rational numbers with odd denominators

They reduce modulo every power of two. -/

noncomputable section
namespace MarginGood

/-- The ring of rational numbers with odd denominators. -/
def OddQ : Subring ℚ where
  carrier := {q | Odd q.den}
  mul_mem' := fun {a b} ha hb => (ha.mul hb).of_dvd_nat (Rat.mul_den_dvd a b)
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (ha.mul hb).of_dvd_nat (Rat.add_den_dvd a b)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

lemma den_unit (t : ℕ) (q : OddQ) : IsUnit ((q : ℚ).den : ZMod (2 ^ t)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact (Nat.coprime_two_right.2 q.2).pow_right t

/-- Reduction modulo a power of two. -/
def red (t : ℕ) : OddQ →+* ZMod (2 ^ t) where
  toFun q := ((q : ℚ).num : ZMod (2 ^ t)) * ((q : ℚ).den : ZMod (2 ^ t))⁻¹
  map_one' := by simp
  map_zero' := by simp
  map_mul' a b := by
    have ha := ZMod.mul_inv_of_unit _ (den_unit t a)
    have hb := ZMod.mul_inv_of_unit _ (den_unit t b)
    have hc := ZMod.mul_inv_of_unit _ (den_unit t (a * b))
    have h := congrArg (Int.cast : ℤ → ZMod (2 ^ t)) (Rat.mul_num_den' (a : ℚ) b)
    push_cast at h hc ⊢
    apply (den_unit t a).mul_left_cancel
    apply (den_unit t b).mul_left_cancel
    linear_combination (((a : ℚ) * b).den : ZMod (2 ^ t))⁻¹ * h +
      ((a : ℚ).num * (b : ℚ).num : ZMod (2 ^ t)) * hc -
      ((a : ℚ).num * (b : ℚ).num : ZMod (2 ^ t)) * (ha * ((b : ℚ).den * ((b : ℚ).den : ZMod (2 ^ t))⁻¹) + hb)
  map_add' a b := by
    have ha := ZMod.mul_inv_of_unit _ (den_unit t a)
    have hb := ZMod.mul_inv_of_unit _ (den_unit t b)
    have hc := ZMod.mul_inv_of_unit _ (den_unit t (a + b))
    have h := congrArg (Int.cast : ℤ → ZMod (2 ^ t)) (Rat.add_num_den' (a : ℚ) b)
    push_cast at h hc ⊢
    apply (den_unit t a).mul_left_cancel
    apply (den_unit t b).mul_left_cancel
    linear_combination (((a : ℚ) + b).den : ZMod (2 ^ t))⁻¹ * h +
      ((a : ℚ).num * (b : ℚ).den + (a : ℚ).den * (b : ℚ).num : ZMod (2 ^ t)) * hc -
      ((b : ℚ).den * (a : ℚ).num : ZMod (2 ^ t)) * ha - ((a : ℚ).den * (b : ℚ).num : ZMod (2 ^ t)) * hb

/-- Reduction modulo two reads the parity of the numerator. -/
def par : OddQ →+* ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 2 ^ 1) (ZMod 2)).comp (red 1)

lemma par_eq (q : OddQ) : par q = ((q : ℚ).num : ZMod 2) := by
  have h1 : (((q : ℚ).den : ZMod 2)) = 1 := by
    obtain ⟨d, hd⟩ := q.2
    rw [hd]; push_cast
    have : (2 : ZMod 2) = 0 := rfl
    rw [this]; simp
  have h2 : par (((q : ℚ).den : OddQ)) * par q = par (((q : ℚ).num : OddQ)) := by
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    push_cast
    rw [mul_comm]; exact Rat.mul_den_eq_num _
  rw [map_natCast, map_intCast, h1, one_mul] at h2
  exact h2

/-- The reductions at different precisions are compatible. -/
lemma red_cast {s t : ℕ} (h : s ≤ t) (q : OddQ) :
    ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ s)) (red t q) = red s q := by
  have e : ∀ t, ((q : ℚ).den : ZMod (2 ^ t)) * red t q = ((q : ℚ).num : ZMod (2 ^ t)) := by
    intro t
    change _ * (((q : ℚ).num : ZMod (2 ^ t)) * ((q : ℚ).den : ZMod (2 ^ t))⁻¹) = _
    rw [mul_left_comm, ZMod.mul_inv_of_unit _ (den_unit t q), mul_one]
  apply (den_unit s q).mul_left_cancel
  rw [e s]
  have := congrArg (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ s))) (e t)
  rw [map_mul, map_natCast, map_intCast] at this
  exact this

lemma unit_of_par {q : OddQ} (h : par q ≠ 0) : IsUnit q := by
  rw [par_eq] at h
  have odd : Odd (q : ℚ).num.natAbs := by
    rw [Int.natAbs_odd, ← Int.not_even_iff_odd]
    intro he
    apply h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact he.two_dvd
  have q0 : (q : ℚ) ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  have n0 : (q : ℚ).num ≠ 0 := Rat.num_ne_zero.2 q0
  have mem : (q : ℚ)⁻¹ ∈ OddQ := by
    change Odd ((q : ℚ)⁻¹).den
    rw [Rat.den_inv_of_ne_zero q0]; exact odd
  exact IsUnit.of_mul_eq_one ⟨_, mem⟩ (Subtype.ext (mul_inv_cancel₀ q0))

lemma odd_int_unit (a : ℤ) (h : ¬(2 : ℤ) ∣ a) : IsUnit (a : OddQ) := by
  apply unit_of_par
  rw [map_intCast]
  intro h0
  exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd a 2).1 h0)

end MarginGood
