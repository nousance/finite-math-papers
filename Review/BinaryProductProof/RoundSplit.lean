module

public import Review.BinaryProductProof.RoundTerms
public import Review.BinaryProductProof.SpanningSignsFive
public import Review.BinaryProductProof.SpanningSignsSix

@[expose] public section

/-! # The leading terms of the two margins -/

namespace SignProjection.Spanning.Tables

/-! ## Rank six: every other product is at most 162 -/

theorem upper5 : upperTerms 163 (terms 0 matrix5) =
    [(20, 168, 24), (-6, 170, 17), (-6, 170, 10), (20, 168, 7)] := by decide +kernel

theorem lower5 : dominated 162 24 (lowerTerms 163 (terms 0 matrix5)) = true ∧
    absSum (lowerTerms 163 (terms 0 matrix5)) ≤ 2 * 10^11 := by decide +kernel

theorem split5 (m g : ℕ) : ∃ R : ℤ, |R| ≤ 2 * 10^11 * ((162^m * 24^g : ℕ) : ℤ) ∧
    D matrix5 m g = 20 * ((168^m * 24^g : ℕ) : ℤ) - 6 * ((170^m * 17^g : ℕ) : ℤ) -
      6 * ((170^m * 10^g : ℕ) : ℤ) + 20 * ((168^m * 7^g : ℕ) : ℤ) + R := by
  refine ⟨value m g (lowerTerms 163 (terms 0 matrix5)), ?_, ?_⟩
  · refine (abs_value_le _ _ _).trans ((absValue_le lower5.1 m g).trans ?_)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast lower5.2) (Int.natCast_nonneg _)
  · rw [← value_D, value_split 163, upper5]
    simp only [value]
    ring

/-- Near the crossing the rest is below one millionth of the term `6·170^m·17^g`. -/
theorem lower5n : check (170^29*17) 170 9 100
    ((((6 * 17 : ℕ) : ℤ), 170^29*17, 170) :: tilt (10^6) 29 (lowerTerms 163 (terms 0 matrix5))) = true := by
  decide +kernel

theorem near5 (m g : ℕ) : ∃ R : ℤ,
    (10 ≤ g → 29 * (g-1) + 100 ≤ m → 10^6 * |R| < 6 * ((170^m * 17^g : ℕ) : ℤ)) ∧
    D matrix5 m g = 20 * ((168^m * 24^g : ℕ) : ℤ) - 6 * ((170^m * 17^g : ℕ) : ℤ) -
      6 * ((170^m * 10^g : ℕ) : ℤ) + 20 * ((168^m * 7^g : ℕ) : ℤ) + R := by
  refine ⟨value m g (lowerTerms 163 (terms 0 matrix5)), fun hg hm => ?_, ?_⟩
  · have a := abs_value_le m g (lowerTerms 163 (terms 0 matrix5))
    have b := tilt_sound lower5n (show 9+1 ≤ g from hg) hm
    rw [Nat.cast_mul] at b
    push_cast at b ⊢
    linarith
  · rw [← value_D, value_split 163, upper5]
    simp only [value]
    ring

/-- The leading terms outweigh the rest: the margin is positive. -/
def up5 (m g : ℕ) : Bool :=
  Nat.ble 10 g && Nat.ble (29 * (g-1) + 100) m &&
    Nat.blt (10^6 * (6*(170^m*17^g) + 6*(170^m*10^g)) + 6*(170^m*17^g))
      (10^6 * (20*(168^m*24^g) + 20*(168^m*7^g)))

/-- The same for a negative margin. -/
def down5 (m g : ℕ) : Bool :=
  Nat.ble 10 g && Nat.ble (29 * (g-1) + 100) m &&
    Nat.blt (10^6 * (20*(168^m*24^g) + 20*(168^m*7^g)) + 6*(170^m*17^g))
      (10^6 * (6*(170^m*17^g) + 6*(170^m*10^g)))

theorem up5_sound {m g : ℕ} (h : up5 m g = true) : 0 < D matrix5 m g := by
  rw [up5, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨R, hR, hD⟩ := near5 m g
  have r := hR h.1.1 h.1.2
  have h' := Int.ofNat_lt.mpr h.2
  push_cast at h' r
  rw [hD]
  push_cast
  linarith [neg_abs_le R]

theorem down5_sound {m g : ℕ} (h : down5 m g = true) : D matrix5 m g < 0 := by
  rw [down5, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨R, hR, hD⟩ := near5 m g
  have r := hR h.1.1 h.1.2
  have h' := Int.ofNat_lt.mpr h.2
  push_cast at h' r
  rw [hD]
  push_cast
  linarith [le_abs_self R]

/-! ## Rank seven: the rest is below half of the term `63·384^m·32^g` -/

theorem upper6 : upperTerms 375 (terms 0 matrix6) =
    [(315, 384, 48), (63, 384, 32), (-63, 396, 33), (63, 384, 12), (-63, 396, 12), (315, 384, 8)] := by
  decide +kernel

theorem lower6 : check (384^12*32) 384 11 0
    ((((126 * 32 : ℕ) : ℤ), 384^12*32, 384) :: tilt 4 12 (lowerTerms 375 (terms 0 matrix6))) = true := by
  decide +kernel

theorem split6 (m g : ℕ) : ∃ R : ℤ,
    (12 ≤ g → 12 * (g-1) ≤ m → 2 * |R| < 63 * ((384^m * 32^g : ℕ) : ℤ)) ∧
    D matrix6 m g = 315 * ((384^m * 48^g : ℕ) : ℤ) + 63 * ((384^m * 32^g : ℕ) : ℤ) -
      63 * ((396^m * 33^g : ℕ) : ℤ) + 63 * ((384^m * 12^g : ℕ) : ℤ) -
      63 * ((396^m * 12^g : ℕ) : ℤ) + 315 * ((384^m * 8^g : ℕ) : ℤ) + R := by
  refine ⟨value m g (lowerTerms 375 (terms 0 matrix6)), fun hg hm => ?_, ?_⟩
  · have a := abs_value_le m g (lowerTerms 375 (terms 0 matrix6))
    have b := tilt_sound lower6 (show 11+1 ≤ g from hg) (show 12*(g-1) + 0 ≤ m from hm)
    rw [Nat.cast_mul] at b
    push_cast at b ⊢
    linarith
  · rw [← value_D, value_split 375, upper6]
    simp only [value]
    ring

theorem pow_32_8 {g : ℕ} (hg : 3 ≤ g) : 20 * 8^g ≤ 32^g := by
  calc 20 * 8^g ≤ 4^3 * 8^g := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ 4^g * 8^g := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hg)
    _ = 32^g := by rw [← Nat.mul_pow]

theorem pow_32_12 {g : ℕ} (hg : 2 ≤ g) : 4 * 12^g ≤ 32^g := by
  calc 4 * 12^g = 2^2 * 12^g := by norm_num
    _ ≤ 2^g * 12^g := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (show 0 < 2 by norm_num) hg)
    _ = 24^g := by rw [← Nat.mul_pow]
    _ ≤ 32^g := Nat.pow_le_pow_left (by norm_num) g

theorem pow_576 {g : ℕ} (hg : 4 ≤ g) : 10 * 576^g ≤ 1056^g := by
  induction g, hg using Nat.le_induction with
  | base => norm_num
  | succ g _ ih =>
    calc 10 * 576^(g+1) = 576 * (10 * 576^g) := by ring
      _ ≤ 576 * 1056^g := Nat.mul_le_mul_left _ ih
      _ ≤ 1056 * 1056^g := Nat.mul_le_mul_right _ (by norm_num)
      _ = 1056^(g+1) := by ring

/-- Above the crossing the margin is positive: the term `63·384^m·32^g` covers the rest. -/
theorem seven_up {m g : ℕ} (hg : 12 ≤ g) (hm : 12 * (g-1) ≤ m)
    (h : before 33 32 5 1 16 11 m g = true) : 0 < D matrix6 m g := by
  obtain ⟨R, hR, hD⟩ := split6 m g
  have r := hR hg hm
  rw [before, Nat.blt_eq] at h
  have hb : 396^m * 33^g < 5 * (384^m * 48^g) := by
    calc 396^m * 33^g = (12^m * 3^g) * (33^m * (1 * 11^g)) := by
          rw [show 396 = 12 * 33 from rfl, show 33^g = (3 * 11)^g from rfl, Nat.mul_pow, Nat.mul_pow]; ring
      _ < (12^m * 3^g) * (32^m * (5 * 16^g)) := Nat.mul_lt_mul_of_pos_left h (by positivity)
      _ = 5 * (384^m * 48^g) := by
          rw [show 384 = 12 * 32 from rfl, show 48 = 3 * 16 from rfl, Nat.mul_pow, Nat.mul_pow]; ring
  have key : 2 * (396^m * 12^g) * 33^g < (384^m * 32^g) * 33^g := by
    calc 2 * (396^m * 12^g) * 33^g = 2 * 12^g * (396^m * 33^g) := by ring
      _ < 2 * 12^g * (5 * (384^m * 48^g)) := Nat.mul_lt_mul_of_pos_left hb (by positivity)
      _ = 384^m * (10 * 576^g) := by rw [show 576 = 12 * 48 from rfl, Nat.mul_pow]; ring
      _ ≤ 384^m * 1056^g := Nat.mul_le_mul_left _ (pow_576 (by omega))
      _ = (384^m * 32^g) * 33^g := by rw [show 1056 = 32 * 33 from rfl, Nat.mul_pow]; ring
  have d := Int.ofNat_lt.mpr (Nat.lt_of_mul_lt_mul_right key)
  have b := Int.ofNat_lt.mpr hb
  push_cast at d b r
  have c : (0 : ℤ) ≤ 63 * (384^m * 12^g) := by positivity
  have e : (0 : ℤ) ≤ 315 * (384^m * 8^g) := by positivity
  rw [hD]
  push_cast
  linarith [neg_abs_le R]

/-- Below the crossing the margin is negative once the leading terms differ by twice that term. -/
theorem seven_down {m g : ℕ} (hg : 12 ≤ g) (hm : 12 * (g-1) ≤ m)
    (h : 315 * (384^m * 48^g) + 2 * (63 * (384^m * 32^g)) ≤ 63 * (396^m * 33^g)) :
    D matrix6 m g < 0 := by
  obtain ⟨R, hR, hD⟩ := split6 m g
  have r := hR hg hm
  have c := Int.ofNat_le.mpr (Nat.mul_le_mul_left (384^m) (pow_32_12 (show 2 ≤ g by omega)))
  have e := Int.ofNat_le.mpr (Nat.mul_le_mul_left (384^m) (pow_32_8 (show 3 ≤ g by omega)))
  have h' := Int.ofNat_le.mpr h
  push_cast at c e h' r
  have d : (0 : ℤ) ≤ 63 * (396^m * 12^g) := by positivity
  rw [hD]
  push_cast
  linarith [le_abs_self R]

def up6 (m g : ℕ) : Bool := Nat.ble 12 g && Nat.ble (12 * (g-1)) m && before 33 32 5 1 16 11 m g

def down6 (m g : ℕ) : Bool := Nat.ble 12 g && Nat.ble (12 * (g-1)) m &&
  Nat.ble (315 * (384^m * 48^g) + 2 * (63 * (384^m * 32^g))) (63 * (396^m * 33^g))

theorem up6_sound {m g : ℕ} (h : up6 m g = true) : 0 < D matrix6 m g := by
  rw [up6, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  exact seven_up h.1.1 h.1.2 h.2

theorem down6_sound {m g : ℕ} (h : down6 m g = true) : D matrix6 m g < 0 := by
  rw [down6, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at h
  exact seven_down h.1.1 h.1.2 h.2

end SignProjection.Spanning.Tables
