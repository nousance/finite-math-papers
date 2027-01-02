module

public import Review.BinaryProductProof.RoundSix

@[expose] public section

/-! # Rank seven: the sign next to the crossing

Above the crossing the margin is positive without any separation. Below it the leading terms
must differ by twice the term `63·384^m·32^g`. -/

namespace SignProjection.Round

open Spanning Spanning.Tables

theorem before7_iff (m g : ℕ) : before 33 32 5 1 16 11 m g = true ↔ Q7 m g < P7 m g := by
  have e1 : 63 * 396^m * 33^g = (63 * 12^m * 3^g) * (33^m * (1 * 11^g)) := by
    rw [show 396 = 12 * 33 from rfl, show 33^g = (3 * 11)^g from rfl, Nat.mul_pow, Nat.mul_pow]; ring
  have e2 : 315 * 384^m * 48^g = (63 * 12^m * 3^g) * (32^m * (5 * 16^g)) := by
    rw [show 384 = 12 * 32 from rfl, show 48 = 3 * 16 from rfl, Nat.mul_pow, Nat.mul_pow]; ring
  have c : Q7 m g < P7 m g ↔ 63 * 396^m * 33^g < 315 * 384^m * 48^g := by
    rw [P7, Q7, ← Nat.cast_lt (α := ℝ)]; push_cast; rfl
  rw [c, e1, e2, Nat.mul_lt_mul_left (by positivity), before, Nat.blt_eq]

theorem before7_self (m : ℕ) : before 33 32 5 1 16 11 m m = true := by
  rw [before, Nat.blt_eq]
  calc 33^m * (1 * 11^m) = 363^m := by rw [show 363 = 33 * 11 from rfl, Nat.mul_pow]; ring
    _ ≤ 512^m := Nat.pow_le_pow_left (by norm_num) m
    _ < 5 * 512^m := by have : 0 < 512^m := by positivity
                        omega
    _ = 32^m * (5 * 16^m) := by rw [show 512 = 32 * 16 from rfl, Nat.mul_pow]; ring

/-- Far below the crossing. -/
theorem nb7 {m g : ℕ} (h : 13 * g + 60 ≤ m) : before 33 32 5 1 16 11 m g = false := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have tail : ∀ k, 5 * 32^(60+k) ≤ 1 * 33^(60+k) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [← add_assoc, pow_succ, pow_succ]
      calc 5 * (32^(60+k) * 32) = 32 * (5 * 32^(60+k)) := by ring
        _ ≤ 32 * (1 * 33^(60+k)) := Nat.mul_le_mul_left _ ih
        _ ≤ 33 * (1 * 33^(60+k)) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 1 * (33^(60+k) * 33) := by ring
  have e1 : 32^(13*g+60+k) * (5 * 16^g) = (32^13*16)^g * (5 * 32^(60+k)) := by
    rw [mul_pow, ← pow_mul, add_assoc, pow_add]; ring
  have e2 : 33^(13*g+60+k) * (1 * 11^g) = (33^13*11)^g * (1 * 33^(60+k)) := by
    rw [mul_pow, ← pow_mul, add_assoc, pow_add]; ring
  rw [Bool.eq_false_iff, ne_eq, before, Nat.blt_eq, not_lt, e1, e2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) g) (tail k)

/-- Far above the crossing. -/
theorem yb7 {m g : ℕ} (h : m < 12 * g) : before 33 32 5 1 16 11 m g = true := by
  obtain ⟨d, hd⟩ : ∃ d, 12 * g = m + d := ⟨12 * g - m, by omega⟩
  have key : 33^m * 11^g * 32^d ≤ 32^m * 16^g * 32^d := by
    calc 33^m * 11^g * 32^d ≤ 33^m * 11^g * 33^d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) d)
      _ = (33^12*11)^g := by rw [mul_pow, ← pow_mul, hd, pow_add]; ring
      _ ≤ (32^12*16)^g := Nat.pow_le_pow_left (by norm_num) g
      _ = 32^m * 16^g * 32^d := by rw [mul_pow, ← pow_mul, hd, pow_add]; ring
  have le := Nat.le_of_mul_le_mul_right key (by positivity)
  have pos : 0 < 32^m * 16^g := by positivity
  rw [before, Nat.blt_eq]
  calc 33^m * (1 * 11^g) = 33^m * 11^g := by ring
    _ ≤ 32^m * 16^g := le
    _ < 5 * (32^m * 16^g) := by omega
    _ = 32^m * (5 * 16^g) := by ring

theorem marginSeven {m g : ℕ} (hg : 12 ≤ g) (hm : 12 * (g-1) ≤ m) {δ : ℝ}
    (hs : 2/5 * (2/3 : ℝ)^g < δ) :
    (Q7 m g < P7 m g → 0 < D matrix6 m g) ∧ ((1+δ) * P7 m g ≤ Q7 m g → D matrix6 m g < 0) := by
  refine ⟨fun h => seven_up hg hm ((before7_iff m g).mpr h), fun h => seven_down hg hm ?_⟩
  have hP := P7_pos m g
  have e : (63 * (384^m * 32^g) : ℝ) = 1/5 * (2/3)^g * P7 m g := by
    have : (32 : ℝ)^g = (2/3)^g * 48^g := by rw [← mul_pow]; norm_num
    rw [P7, this]; ring
  have eP : (315 * (384^m * 48^g) : ℝ) = P7 m g := by rw [P7]; ring
  have eQ : (63 * (396^m * 33^g) : ℝ) = Q7 m g := by rw [Q7]; ring
  have key : (315 * (384^m * 48^g) + 2 * (63 * (384^m * 32^g)) : ℝ) ≤ 63 * (396^m * 33^g) := by
    rw [e, eP, eQ]
    have := mul_pos (sub_pos.mpr hs) hP
    linarith
  exact_mod_cast key

theorem signs7 {m : ℕ} (hm : 1800 ≤ m) {δ : ℝ}
    (hsep : ∀ g, g ≤ m → Sep (P7 m g) (Q7 m g) δ)
    (hs : ∀ g, 133 ≤ g → m < 13 * (g+1) + 60 → 2/5 * (2/3 : ℝ)^g < δ) :
    Decided matrix6 (before 33 32 5 1 16 11) m := by
  obtain ⟨G, hG, hG', hmin⟩ := find_gap ⟨m, before7_self m⟩
  have Gm : G ≤ m := hmin m (before7_self m)
  have big : m < 13 * G + 60 := by
    by_contra no
    rw [nb7 (not_lt.mp no)] at hG
    exact Bool.false_ne_true hG
  have pre : ¬ before 33 32 5 1 16 11 m (G-1) = true := hG'.resolve_left (by omega)
  have slope : 12 * (G-1) ≤ m := by
    by_contra no
    exact pre (yb7 (not_le.mp no))
  refine ⟨G, hG, hG', ?_, Or.inr ?_⟩
  · exact (marginSeven (by omega) slope (hs G (by omega) (by omega))).1 ((before7_iff m G).mp hG)
  · have lt : P7 m (G-1) < Q7 m (G-1) :=
      lt_of_le_of_ne (not_lt.mp fun h => pre ((before7_iff m (G-1)).mpr h)) (hsep (G-1) (by omega)).1
    exact (marginSeven (by omega) (by omega) (hs (G-1) (by omega) (by omega))).2
      ((hsep (G-1) (by omega)).2.2 lt)

theorem exact_of_signs7 (h6 : ∀ i j, basics 6 i j = entry table6 i j) {m : ℕ} (h1 : 8 ≤ m)
    (w : Decided matrix6 (before 33 32 5 1 16 11) m) (g : ℕ) :
    (1/2 < share 7 m g ↔ rounded (crossing 33 32 5 1 16 11 m) ≤ g) ∧ share 7 m g ≠ 1/2 := by
  obtain ⟨G, t, t', s, s'⟩ := w
  have lt := fun g => crossing_lt (a := 33) (b := 32) (p := 5) (q := 1) (c := 16) (d := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m g
  rw [rounded_eq ((lt G).mpr t) (t'.imp id fun n h => n ((lt _).mp h))]
  obtain ⟨p, n⟩ := rising6.exact h1 s s' g
  exact ⟨(sign6 h6 h1 g).1.trans p, (sign6 h6 h1 g).2.1 n⟩

theorem small7 {g : ℕ} (hg : 133 ≤ g) : 2/5 * (2/3 : ℝ)^g < 2/10^22 := by
  have b : (2/3 : ℝ)^g ≤ (2/3)^133 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hg
  have b' := pow_small (a := 2) (b := 3) (c := 10^23) (n := 133) (by norm_num) (by norm_num)
    (by decide +kernel)
  push_cast at b'
  generalize (2/3 : ℝ)^133 = y at b b'
  have c : 2/5 * (1/10^23 : ℝ) < 2/10^22 := by norm_num
  linarith

end SignProjection.Round
